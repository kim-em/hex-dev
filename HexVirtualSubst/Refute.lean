/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Certificate
public import HexVirtualSubst.Seq

@[expose] public section

/-!
Refutation certificates. `Kernel.checkRefute n φ r` accepts when `r` refutes
`φ` at every point of arity `n + 1`, so that no value of the last coordinate
satisfies `φ` at any parameter valuation.

The checker works on a list of conjuncts in negation normal form (negations
absorbed into comparisons, a biconditional kept with its operands in negation
normal form and a negation moved into its left operand). A refutation either

- eliminates the last coordinate exactly and refutes the output (`elim`),
- exchanges a coordinate with the last one in every conjunct (`swap`),
- splits a disjunctive conjunct, a biconditional `p ↔ q` into `¬p ∧ ¬q` and `q ∧ p`, or a
  comparison, and refutes both cases (`branch`), or
- closes the branch with a leaf rule on a chosen subset of the conjuncts:
  a `false` conjunct, a failing constant comparison, two comparisons of the same normalized polynomial that
  no sign satisfies, or a linear combination
  `Σ λᵢ*pᵢ + Σ μⱼ*eⱼ + Σ sₖ²` that is a constant contradicting the premises
  `pᵢ ≥ 0` or `pᵢ > 0` (`λᵢ ≥ 0` constants, strictness needing a strict premise
  with a positive multiplier) and `eⱼ = 0` (`μⱼ` arbitrary polynomials).

Using only some conjuncts is the projection weakening; a `≠` premise is not
usable by the linear rule. Each branch must close: an unfinished branch
rejects the certificate.

The Positivstellensatz leaf `psatz` generalizes the linear rule to products:
`Σ wₜ * Πᵢ fᵢ * Πₖ sₖ² + Σ μⱼ*eⱼ` is a contradictory constant, where each
factor `fᵢ` is an inequality conjunct read as `p ≥ 0` or `p > 0`, or a `≠`
conjunct `p ≠ 0` read as `p*p > 0`. A product is strict when its weight is
positive, every factor is strict, and it has no squares.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly

/-- Negation normal form; `pos = false` negates, a biconditional by negating its left
operand. -/
def nnf : Bool → Formula → Formula
  | true, .atom p c => .atom p c
  | false, .atom p c => .atom p c.complement
  | true, .tt | false, .ff => .tt
  | true, .ff | false, .tt => .ff
  | pos, .not p => nnf (!pos) p
  | true, .and p q => .and (nnf true p) (nnf true q)
  | false, .and p q => .or (nnf false p) (nnf false q)
  | true, .or p q => .or (nnf true p) (nnf true q)
  | false, .or p q => .and (nnf false p) (nnf false q)
  | true, .iff p q => .iff (nnf true p) (nnf true q)
  | false, .iff p q => .iff (nnf false p) (nnf true q)

/-- Pending work of `nnfGo`: a subformula to put in negation normal form under a polarity, or
a connective to apply to the two results on top of the result list. -/
inductive NnfTask where
  | visit (pos : Bool) (φ : Formula)
  | and
  | or
  | iff

/-- A bound on the nodes of `nnf pos φ`. -/
def nnfSize : Formula → Nat
  | .not p => 1 + nnfSize p
  | .and p q | .or p q | .iff p q => 1 + nnfSize p + nnfSize q
  | _ => 1

/-- A bound on the steps `nnfGo` takes for one pending item. -/
def NnfTask.cost : NnfTask → Nat
  | .visit _ φ => 2 * nnfSize φ
  | _ => 1

/-- `nnf` run over the pending work `todo` onto the results `rs`, at constant native stack
(`nnfGo_visit`). -/
def nnfGo : List NnfTask → List Formula → Formula
  | [], [] => .tt
  | [], r :: _ => r
  | .visit true (.atom p c) :: todo, rs => nnfGo todo (.atom p c :: rs)
  | .visit false (.atom p c) :: todo, rs => nnfGo todo (.atom p c.complement :: rs)
  | .visit true .tt :: todo, rs => nnfGo todo (.tt :: rs)
  | .visit false .ff :: todo, rs => nnfGo todo (.tt :: rs)
  | .visit true .ff :: todo, rs => nnfGo todo (.ff :: rs)
  | .visit false .tt :: todo, rs => nnfGo todo (.ff :: rs)
  | .visit pos (.not p) :: todo, rs => nnfGo (.visit (!pos) p :: todo) rs
  | .visit true (.and p q) :: todo, rs => nnfGo (.visit true p :: .visit true q :: .and :: todo) rs
  | .visit false (.and p q) :: todo, rs =>
    nnfGo (.visit false p :: .visit false q :: .or :: todo) rs
  | .visit true (.or p q) :: todo, rs => nnfGo (.visit true p :: .visit true q :: .or :: todo) rs
  | .visit false (.or p q) :: todo, rs =>
    nnfGo (.visit false p :: .visit false q :: .and :: todo) rs
  | .visit pos (.iff p q) :: todo, rs => nnfGo (.visit pos p :: .visit true q :: .iff :: todo) rs
  | .and :: todo, [] => nnfGo todo []
  | .and :: todo, [r] => nnfGo todo [r]
  | .and :: todo, r :: s :: rs => nnfGo todo (.and s r :: rs)
  | .or :: todo, [] => nnfGo todo []
  | .or :: todo, [r] => nnfGo todo [r]
  | .or :: todo, r :: s :: rs => nnfGo todo (.or s r :: rs)
  | .iff :: todo, [] => nnfGo todo []
  | .iff :: todo, [r] => nnfGo todo [r]
  | .iff :: todo, r :: s :: rs => nnfGo todo (.iff s r :: rs)
termination_by todo => (todo.map NnfTask.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [NnfTask.cost, nnfSize]
  all_goals omega

/-- Running `nnfGo` on a visit of `φ` under `pos` is running it on the remaining work with
`nnf pos φ` pushed onto the results. -/
theorem nnfGo_visit : ∀ (φ : Formula) (pos : Bool) (todo : List NnfTask) (rs : List Formula),
    nnfGo (.visit pos φ :: todo) rs = nnfGo todo (nnf pos φ :: rs)
  | .atom _ _, true, _, _ | .atom _ _, false, _, _ | .tt, true, _, _ | .tt, false, _, _
  | .ff, true, _, _ | .ff, false, _, _ => by rw [nnfGo]; rfl
  | .not p, pos, todo, rs => by rw [nnfGo, nnfGo_visit p]; cases pos <;> rfl
  | .and p q, true, todo, rs | .or p q, true, todo, rs | .and p q, false, todo, rs
  | .or p q, false, todo, rs | .iff p q, true, todo, rs | .iff p q, false, todo, rs => by
    rw [nnfGo, nnfGo_visit p, nnfGo_visit q, nnfGo]; rfl

/-- `nnf`, recursing natively with at most `k` calls pending, tail calls not counted, and
handing the subformulas beyond that to `nnfGo` (`nnfCut_eq`). -/
def nnfCut : Nat → Bool → @& Formula → Formula
  | 0, pos, φ => nnfGo [.visit pos φ] []
  | _ + 1, true, .atom p c => .atom p c
  | _ + 1, false, .atom p c => .atom p c.complement
  | _ + 1, true, .tt | _ + 1, false, .ff => .tt
  | _ + 1, true, .ff | _ + 1, false, .tt => .ff
  | k + 1, pos, .not p => nnfCut (k + 1) (!pos) p
  | k + 1, true, .and p q => .and (nnfCut k true p) (nnfCut k true q)
  | k + 1, false, .and p q => .or (nnfCut k false p) (nnfCut k false q)
  | k + 1, true, .or p q => .or (nnfCut k true p) (nnfCut k true q)
  | k + 1, false, .or p q => .and (nnfCut k false p) (nnfCut k false q)
  | k + 1, true, .iff p q => .iff (nnfCut k true p) (nnfCut k true q)
  | k + 1, false, .iff p q => .iff (nnfCut k false p) (nnfCut k true q)

/-- For every cutoff and polarity, `nnfCut` gives the same formula as `nnf`: both push negation
through conjunctions and disjunctions, complement negated atom comparisons, and retain
biconditionals, putting a biconditional's negation on its left operand. Negative polarity starts by
negating the input. -/
theorem nnfCut_eq : ∀ (k : Nat) (pos : Bool) (φ : Formula), nnfCut k pos φ = nnf pos φ
  | 0, pos, φ => by rw [nnfCut, nnfGo_visit, nnfGo]
  | _ + 1, true, .atom _ _ | _ + 1, false, .atom _ _ | _ + 1, true, .tt | _ + 1, false, .tt
  | _ + 1, true, .ff | _ + 1, false, .ff => by simp only [nnfCut, nnf]
  | k + 1, pos, .not p => by rw [nnfCut, nnfCut_eq (k + 1) (!pos) p, nnf]
  | k + 1, true, .and p q | k + 1, false, .and p q | k + 1, true, .or p q
  | k + 1, false, .or p q | k + 1, true, .iff p q | k + 1, false, .iff p q => by
    simp only [nnfCut, nnf, nnfCut_eq k _ p, nnfCut_eq k _ q]

/-- `nnf` at bounded native stack (`nnf_eq_nnfImpl`). -/
@[inline] def nnfImpl (pos : Bool) (φ : Formula) : Formula := nnfCut 64 pos φ

/-- For every polarity, `nnfImpl`, with cutoff `64`, gives the same formula as `nnf`: both push
negation through conjunctions and disjunctions, complement negated atom comparisons, and retain
biconditionals, putting a biconditional's negation on its left operand. Negative polarity starts by
negating the input. -/
@[csimp] theorem nnf_eq_nnfImpl : @nnf = @nnfImpl := by
  funext pos φ; exact (nnfCut_eq 64 pos φ).symm

/-- Flatten conjunctions in a list of conjuncts. -/
def expand (cs : List Formula) : List Formula := cs.flatMap conjuncts

/-- The conjunction of a list. -/
def conj : List Formula → Formula
  | [] => .tt
  | c :: cs => .and c (conj cs)

/-- `conj` as a right fold, which compiled code runs at bounded native stack
(`conj_eq_conjImpl`). -/
def conjImpl (cs : List Formula) : Formula := foldrCut .and .tt 64 cs

/-- `conjImpl` gives the same right-associated conjunction as `conj`, ending in `.tt`. -/
@[csimp] theorem conj_eq_conjImpl : @conj = @conjImpl := by
  funext cs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [conj, conjImpl, foldrCut_eq, List.foldr_cons] at ih ⊢; rw [ih]

/-- A product `weight * Πᵢ cs[i] * Πₖ sₖ²` of the Positivstellensatz rule: `factors`
indexes the conjuncts and `squares` lists the `sₖ`. -/
structure Product where
  /-- The indices of the conjuncts from which the polynomial factors are obtained. -/
  factors : List Nat
  /-- The polynomials `sₖ` whose squares are multiplied. -/
  squares : List ListPoly
  /-- The nonnegative integer multiplying the product of the premise factors and squared
  polynomials. -/
  weight : Nat
  deriving DecidableEq, Repr

/-- A leaf rule. Indices address the current conjunct list. -/
inductive Leaf where
  /-- Conjunct `i` is `false`. -/
  | absurd (i : Nat)
  /-- Conjunct `i` compares a constant polynomial, and the comparison fails. -/
  | constant (i : Nat)
  /-- Conjuncts `i` and `j` compare the same normalized polynomial, and no
  sign satisfies both comparisons. -/
  | clash (i j : Nat)
  /-- `Σ λᵢ*pᵢ + Σ μⱼ*eⱼ + Σ sₖ²` is a contradictory constant. `ineqs` pairs
  inequality conjuncts with multipliers `λᵢ`, `eqs` pairs equality conjuncts
  with polynomial multipliers `μⱼ`, and `squares` lists the `sₖ`. -/
  | combine (ineqs : List (Nat × Nat)) (eqs : List (Nat × ListPoly)) (squares : List ListPoly)
  /-- `Σ wₜ * Πᵢ fᵢ * Πₖ sₖ² + Σ μⱼ*eⱼ` is a contradictory constant: `terms` lists
  the products and `eqs` pairs equality conjuncts with polynomial multipliers. -/
  | psatz (terms : List Product) (eqs : List (Nat × ListPoly))
  deriving DecidableEq, Repr

/-- A refutation of a conjunct list. -/
inductive Refutation where
  /-- Close the current conjunct list by the leaf rule `rule`. -/
  | leaf (rule : Leaf)
  /-- Conjunct `i` is a disjunction, a biconditional `p ↔ q` read as `(¬p ∧ ¬q) ∨ (q ∧ p)`,
  `p ≠ 0` read as `p < 0 ∨ p > 0`, `p ≥ 0` read as `p > 0 ∨ p = 0`, or `p ≤ 0` read as
  `p < 0 ∨ p = 0`; refute each case. -/
  | branch (i : Nat) (left right : Refutation)
  /-- Eliminate the last coordinate from the conjunction and refute the output. -/
  | elim (rest : Refutation)
  /-- Exchange coordinate `j` with the last coordinate in every conjunct, which must be valid at
  the current arity, and refute the result. -/
  | swap (j : Nat) (rest : Refutation)
  deriving Repr

/-- An inequality premise `p ≥ 0` (`strict = false`) or `p > 0`. -/
def inequality : Formula → Option (ListPoly × Bool)
  | .atom p .ge => some (p, false)
  | .atom p .gt => some (p, true)
  | .atom p .le => some (ListPoly.neg p, false)
  | .atom p .lt => some (ListPoly.neg p, true)
  | _ => none

/-- An equality premise `p = 0`. -/
def equality : Formula → Option ListPoly
  | .atom p .eq => some p
  | _ => none

/-- One more than the largest index of `is`, or `0`. -/
def indexBound (is : List Nat) : Nat := is.foldr (fun i m => max (i + 1) m) 0

/-- Every element of `is` is less than `indexBound is`. -/
theorem lt_indexBound {i : Nat} : ∀ {is : List Nat}, i ∈ is → i < indexBound is
  | j :: js, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_indexBound h) (Nat.le_max_right _ _)

/-- The first `k` premises, for constant-time lookup. A certificate reading premises
below `k` pays `O(k)` for the array, no more than its list lookups would cost. -/
def premises (cs : List Formula) (k : Nat) : Array Formula := (cs.take k).toArray

/-- For `i < k`, entry `i` of `premises cs k` is `cs[i]?`. -/
theorem getElem?_premises {cs : List Formula} {k i : Nat} (h : i < k) :
    (premises cs k)[i]? = cs[i]? := by
  simp [premises, h]

/-- The rows `kᵢ*pᵢ` of the inequality part of a combination, and whether some
strict premise has a positive multiplier. Compiled code reads the premises from an
array (`inequalityRows_eq_inequalityRowsImpl`). -/
noncomputable def inequalityRows (cs : List Formula) :
    List (Nat × Nat) → Option (List ListPoly × Bool)
  | [] => some ([], false)
  | (i, k) :: rest =>
    match cs[i]?.bind inequality, inequalityRows cs rest with
    | some (p, strict), some (rs, st) =>
      some (ListPoly.smul k p :: rs, st || (strict && decide (0 < k)))
    | _, _ => none

/-- The row `k*p`. -/
def smulRow (r : Nat × ListPoly) : ListPoly := ListPoly.smul r.1 r.2

/-- `inequalityRows` reading premise `i` as `g i`, after the multipliers and premises `acc`
(last first) and the strictness `st`, in constant stack space. The rows are multiplied once
every reference is read. -/
@[specialize] def inequalityRowsBy (g : Nat → Option Formula) :
    List (Nat × Nat) → List (Nat × ListPoly) → Bool → Option (List ListPoly × Bool)
  | [], acc, st => some (acc.reverse.map smulRow, st)
  | (i, k) :: rest, acc, st =>
    match (g i).bind inequality with
    | some (p, strict) =>
      inequalityRowsBy g rest ((k, p) :: acc) (st || (strict && decide (0 < k)))
    | none => none

/-- If `g` agrees with `cs` at the referenced indices, the result preserves failure of
`inequalityRows cs refs` and otherwise prepends the products of the multiplier–polynomial pairs
in `acc.reverse` to the rows and ORs `st` with the returned strictness flag. -/
theorem inequalityRowsBy_eq {g : Nat → Option Formula} {cs : List Formula} :
    ∀ (refs : List (Nat × Nat)) (acc : List (Nat × ListPoly)) (st : Bool),
      (∀ x ∈ refs, g x.1 = cs[x.1]?) →
      inequalityRowsBy g refs acc st =
        (inequalityRows cs refs).map fun r => (acc.reverse.map smulRow ++ r.1, st || r.2)
  | [], acc, st, _ => by simp [inequalityRowsBy, inequalityRows]
  | (i, k) :: rest, acc, st, h => by
    rw [inequalityRowsBy, inequalityRows, h (i, k) (List.mem_cons_self ..)]
    cases cs[i]?.bind inequality with
    | none => rfl
    | some v =>
      obtain ⟨p, strict⟩ := v
      simp only
      rw [inequalityRowsBy_eq rest _ _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
      cases inequalityRows cs rest with
      | none => rfl
      | some r => simp [smulRow, Bool.or_comm, Bool.or_left_comm]

/-- `inequalityRows` reading the premise list, for at most eight references. -/
def inequalityRowsShort (cs : List Formula) : List (Nat × Nat) → Option (List ListPoly × Bool)
  | [] => some ([], false)
  | (i, k) :: rest =>
    match cs[i]?.bind inequality, inequalityRowsShort cs rest with
    | some (p, strict), some (rs, st) =>
      some (ListPoly.smul k p :: rs, st || (strict && decide (0 < k)))
    | _, _ => none

/-- `inequalityRowsShort` and `inequalityRows` give the same weighted premise rows `kᵢ*pᵢ` and
strictness flag, or both reject a reference that is missing or not an inequality premise. -/
theorem inequalityRowsShort_eq (cs : List Formula) :
    ∀ refs, inequalityRowsShort cs refs = inequalityRows cs refs
  | [] => rfl
  | (i, k) :: rest => by
    simp only [inequalityRowsShort, inequalityRows, inequalityRowsShort_eq cs rest]

/-- `inequalityRows`: on the list for at most eight references, otherwise with `O(1)` premise
lookups in an array. -/
def inequalityRowsImpl (cs : List Formula) (refs : List (Nat × Nat)) :
    Option (List ListPoly × Bool) :=
  if (refs.drop 8).isEmpty then inequalityRowsShort cs refs
  else
    let a := premises cs (indexBound (refs.map (·.1)))
    inequalityRowsBy (a[·]?) refs [] false

/-- `inequalityRowsImpl`, reading the premises from an array beyond eight references, gives the
same weighted premise rows and strictness flag as `inequalityRows`, or rejects the same
reference. -/
@[csimp] theorem inequalityRows_eq_inequalityRowsImpl :
    @inequalityRows = @inequalityRowsImpl := by
  funext cs refs
  unfold inequalityRowsImpl
  split
  · exact (inequalityRowsShort_eq cs refs).symm
  · rw [inequalityRowsBy_eq refs [] false fun x hx =>
      getElem?_premises (lt_indexBound (List.mem_map_of_mem hx))]
    cases inequalityRows cs refs <;> simp

/-- The inequality part of a combination: its rows summed by balanced merging, and
whether some strict premise has a positive multiplier. -/
def inequalitySum (cs : List Formula) (ineqs : List (Nat × Nat)) : Option (ListPoly × Bool) :=
  (inequalityRows cs ineqs).map fun r => (MvPoly.Kernel.mergeRows r.1.length r.1, r.2)

/-- The rows `μⱼ*eⱼ` of the equality part of a combination. Compiled code reads the
premises from an array (`equalityRows_eq_equalityRowsImpl`). -/
noncomputable def equalityRows (cs : List Formula) :
    List (Nat × ListPoly) → Option (List ListPoly)
  | [] => some []
  | (j, μ) :: rest =>
    match cs[j]?.bind equality, equalityRows cs rest with
    | some e, some rs => some (ListPoly.mul μ e :: rs)
    | _, _ => none

/-- The row `μ*e`. -/
def mulRow (r : ListPoly × ListPoly) : ListPoly := ListPoly.mul r.1 r.2

/-- `equalityRows` reading premise `j` as `g j`, after the multipliers and premises `acc`
(last first), in constant stack space. The rows are multiplied once every reference is
read. -/
@[specialize] def equalityRowsBy (g : Nat → Option Formula) :
    List (Nat × ListPoly) → List (ListPoly × ListPoly) → Option (List ListPoly)
  | [], acc => some (acc.reverse.map mulRow)
  | (j, μ) :: rest, acc =>
    match (g j).bind equality with
    | some e => equalityRowsBy g rest ((μ, e) :: acc)
    | none => none

/-- If `g` agrees with `cs` at the referenced indices, the result preserves failure of
`equalityRows cs refs` and otherwise prepends the products of the multiplier–polynomial pairs in
`acc.reverse` to the rows. -/
theorem equalityRowsBy_eq {g : Nat → Option Formula} {cs : List Formula} :
    ∀ (refs : List (Nat × ListPoly)) (acc : List (ListPoly × ListPoly)),
      (∀ x ∈ refs, g x.1 = cs[x.1]?) →
      equalityRowsBy g refs acc = (equalityRows cs refs).map (acc.reverse.map mulRow ++ ·)
  | [], acc, _ => by simp [equalityRowsBy, equalityRows]
  | (j, μ) :: rest, acc, h => by
    rw [equalityRowsBy, equalityRows, h (j, μ) (List.mem_cons_self ..)]
    cases cs[j]?.bind equality with
    | none => rfl
    | some e =>
      simp only
      rw [equalityRowsBy_eq rest _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
      cases equalityRows cs rest with
      | none => rfl
      | some r => simp [mulRow]

/-- `equalityRows` reading the premise list, for at most eight references. -/
def equalityRowsShort (cs : List Formula) : List (Nat × ListPoly) → Option (List ListPoly)
  | [] => some []
  | (j, μ) :: rest =>
    match cs[j]?.bind equality, equalityRowsShort cs rest with
    | some e, some rs => some (ListPoly.mul μ e :: rs)
    | _, _ => none

/-- `equalityRowsShort` and `equalityRows` give the same weighted premise rows `μⱼ*eⱼ`, or both
reject a reference that is missing or not an equality premise. -/
theorem equalityRowsShort_eq (cs : List Formula) :
    ∀ refs, equalityRowsShort cs refs = equalityRows cs refs
  | [] => rfl
  | (j, μ) :: rest => by
    simp only [equalityRowsShort, equalityRows, equalityRowsShort_eq cs rest]

/-- `equalityRows`: on the list for at most eight references, otherwise with `O(1)` premise
lookups in an array. -/
def equalityRowsImpl (cs : List Formula) (refs : List (Nat × ListPoly)) :
    Option (List ListPoly) :=
  if (refs.drop 8).isEmpty then equalityRowsShort cs refs
  else
    let a := premises cs (indexBound (refs.map (·.1)))
    equalityRowsBy (a[·]?) refs []

/-- `equalityRowsImpl`, reading the premises from an array beyond eight references, gives the
same weighted premise rows as `equalityRows`, or rejects the same reference. -/
@[csimp] theorem equalityRows_eq_equalityRowsImpl : @equalityRows = @equalityRowsImpl := by
  funext cs refs
  unfold equalityRowsImpl
  split
  · exact (equalityRowsShort_eq cs refs).symm
  · rw [equalityRowsBy_eq refs [] fun x hx =>
      getElem?_premises (lt_indexBound (List.mem_map_of_mem hx))]
    cases equalityRows cs refs <;> simp

/-- The equality part of a combination, its rows summed by balanced merging. -/
def equalitySum (cs : List Formula) (eqs : List (Nat × ListPoly)) : Option ListPoly :=
  (equalityRows cs eqs).map fun rs => MvPoly.Kernel.mergeRows rs.length rs

/-- `Σ sₖ²`, summed by balanced merging. -/
def squareSum (ss : List ListPoly) : ListPoly :=
  MvPoly.Kernel.mergeRows ss.length (ss.map fun s => ListPoly.mul s s)

/-- A factor of a product: an inequality premise, or `p ≠ 0` read as `p*p > 0`. -/
def factor : Formula → Option (ListPoly × Bool)
  | .atom p .ne => some (ListPoly.mul p p, true)
  | c => inequality c

/-- The product of a list of polynomials; the empty product is the constant `1`. Compiled
code multiplies from the right in constant stack space, and returns `0` without multiplying
when a factor is `0` (`prodList_eq_prodListImpl`). -/
noncomputable def prodList : List ListPoly → ListPoly
  | [] => [([], 1)]
  | [p] => p
  | p :: ps => ListPoly.mul p (prodList ps)

/-- A merging round of zero polynomials gives zero polynomials. -/
theorem mergeRound_zero {ps : List ListPoly} (h : ∀ p ∈ ps, p = []) :
    ∀ q ∈ MvPoly.Kernel.mergeRound ps, q = [] := by
  induction ps using MvPoly.Kernel.mergeRound.induct with
  | case1 => simp [MvPoly.Kernel.mergeRound]
  | case2 p => simpa [MvPoly.Kernel.mergeRound] using h
  | case3 p q ps ih =>
    simp only [MvPoly.Kernel.mergeRound, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, ih fun r hr => h r (by simp [hr])⟩
    rw [h p (by simp), h q (by simp)]
    rfl

/-- The sum of a list of zero polynomials is zero. -/
theorem sumRows_zero : ∀ {ps : List ListPoly}, (∀ p ∈ ps, p = []) →
    MvPoly.Kernel.sumRows ps = []
  | [], _ => rfl
  | p :: ps, h => by
    rw [MvPoly.Kernel.sumRows, h p (by simp), sumRows_zero fun q hq => h q (by simp [hq])]
    rfl

/-- Balanced merging of a list of zero polynomials gives zero, for any fuel. -/
theorem mergeRows_zero : ∀ (fuel : Nat) {ps : List ListPoly}, (∀ p ∈ ps, p = []) →
    MvPoly.Kernel.mergeRows fuel ps = []
  | _, [], _ => by simp [MvPoly.Kernel.mergeRows]
  | _, [p], h => by simpa [MvPoly.Kernel.mergeRows] using h
  | 0, p :: q :: ps, h => by
    show MvPoly.Kernel.sumRows (p :: q :: ps) = []
    exact sumRows_zero h
  | fuel + 1, p :: q :: ps, h => by
    show MvPoly.Kernel.mergeRows fuel (MvPoly.Kernel.mergeRound (p :: q :: ps)) = []
    exact mergeRows_zero fuel (mergeRound_zero h)

/-- The product of `p` and the zero polynomial is zero. -/
theorem mul_nil (p : ListPoly) : ListPoly.mul p [] = [] :=
  mergeRows_zero _ (by simp [MvPoly.Kernel.mulTerm_nil])

/-- A product with a zero factor is zero. -/
theorem prodList_zero : ∀ {ps : List ListPoly}, [] ∈ ps → prodList ps = []
  | [p], h => by simpa [prodList] using h
  | p :: q :: ps, h => by
    rw [show prodList (p :: q :: ps) = ListPoly.mul p (prodList (q :: ps)) from rfl]
    rcases List.mem_cons.mp h with h | h
    · subst h; rfl
    · rw [prodList_zero h, mul_nil]

/-- `prodList (ps ++ [q])` is the right fold of multiplication over `ps` starting from `q`. -/
theorem prodList_append_singleton (q : ListPoly) :
    ∀ ps : List ListPoly, prodList (ps ++ [q]) = ps.foldr ListPoly.mul q
  | [] => rfl
  | p :: ps => by
    rw [List.foldr_cons, ← prodList_append_singleton q ps]
    cases ps <;> rfl

/-- `prodList`, `0` when a factor is `0`, otherwise multiplying from the right. -/
def prodListImpl (ps : List ListPoly) : ListPoly :=
  if ps.any List.isEmpty then []
  else
    match ps.reverse with
    | [] => [([], 1)]
    | q :: qs => qs.foldl (fun acc p => ListPoly.mul p acc) q

/-- `prodListImpl` gives the same polynomial product as `prodList`, with the empty product
`1`. -/
@[csimp] theorem prodList_eq_prodListImpl : @prodList = @prodListImpl := by
  funext ps
  unfold prodListImpl
  split
  · rename_i h
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
    exact prodList_zero (List.isEmpty_iff.mp he ▸ hp)
  · split
    · rename_i h
      rw [List.reverse_eq_nil_iff.mp h]; rfl
    · rename_i q qs h
      have : ps = qs.reverse ++ [q] := by
        rw [← List.reverse_reverse ps, h]; simp
      rw [this, prodList_append_singleton, List.foldr_reverse]

/-- The factors `cs[i]` of a product, and whether all of them are strict. -/
def factorList (cs : List Formula) : List Nat → Option (List ListPoly × Bool)
  | [] => some ([], true)
  | i :: rest =>
    match cs[i]?.bind factor, factorList cs rest with
    | some (p, s), some (ps, st) => some (p :: ps, s && st)
    | _, _ => none

/-- The value of a product, and whether it is strict. -/
def Product.value (cs : List Formula) (t : Product) : Option (ListPoly × Bool) :=
  match factorList cs t.factors with
  | some (ps, st) =>
    some (ListPoly.smul t.weight (prodList (ps ++ t.squares.map fun s => ListPoly.mul s s)),
      st && t.squares.isEmpty && decide (0 < t.weight))
  | none => none

/-- The values of the products. Compiled code reads the premises from one array and squares
each `≠` premise once (`productValues_eq_productValuesImpl`). -/
noncomputable def productValues (cs : List Formula) :
    List Product → Option (List (ListPoly × Bool))
  | [] => some []
  | t :: ts =>
    match t.value cs, productValues cs ts with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The squares `p*p` of `≠` premises `cs[i] = (p ≠ 0)` already computed, by index. -/
abbrev SquareCache := Std.HashMap Nat ListPoly

/-- Every square in `m` is the factor of its premise. -/
def SquareCache.Good (cs : List Formula) (m : SquareCache) : Prop :=
  ∀ (i : Nat) (sq : ListPoly), m[i]? = some sq → cs[i]?.bind factor = some (sq, true)

/-- The empty square cache is good. -/
theorem SquareCache.good_empty (cs : List Formula) : SquareCache.Good cs {} :=
  fun i sq h => by simp at h

/-- The factor of premise `i`, read as `g i`, taking the square of a `≠` premise from `m` or
computing it and adding it to `m`. -/
@[specialize] def factorBy (g : Nat → Option Formula) (m : SquareCache) (i : Nat) :
    Option (ListPoly × Bool) × SquareCache :=
  match g i with
  | some (.atom p .ne) =>
    match m[i]? with
    | some sq => (some (sq, true), m)
    | none =>
      let sq := ListPoly.mul p p
      (some (sq, true), m.insert i sq)
  | some c => (inequality c, m)
  | none => (none, m)

/-- If `g` agrees with `cs` at `i` and the input cache is good, `factorBy` returns
`cs[i]?.bind factor` and a good cache. -/
theorem factorBy_spec {g : Nat → Option Formula} {cs : List Formula} {m : SquareCache} {i : Nat}
    (hg : g i = cs[i]?) (hm : SquareCache.Good cs m) :
    (factorBy g m i).1 = cs[i]?.bind factor ∧ SquareCache.Good cs (factorBy g m i).2 := by
  unfold factorBy
  split
  · rename_i p h
    have hc : cs[i]? = some (.atom p .ne) := hg ▸ h
    split
    · rename_i sq hs
      exact ⟨(hm i sq hs).symm, hm⟩
    · refine ⟨by simp [hc, factor], ?_⟩
      show SquareCache.Good cs (m.insert i (ListPoly.mul p p))
      intro j sq hj
      rw [Std.HashMap.getElem?_insert] at hj
      split at hj
      · rename_i hij
        have := beq_iff_eq.mp hij; subst this
        simp only [Option.some.injEq] at hj
        subst hj
        rw [hc]; rfl
      · exact hm j sq hj
  · rename_i c hne h
    refine ⟨?_, hm⟩
    show inequality c = _
    rw [← hg, h]
    simp only [Option.bind_some]
    cases c with
    | atom p cmp => cases cmp <;> first | rfl | exact (hne p rfl).elim
    | _ => rfl
  · rename_i h
    exact ⟨by rw [← hg, h]; rfl, hm⟩

/-- `factorList` reading premise `i` as `g i` and the squares of `≠` premises through `m`,
after the factors `acc` (last first) and the strictness `st`, in constant stack space. -/
@[specialize] def factorsBy (g : Nat → Option Formula) :
    SquareCache → List Nat → List ListPoly → Bool → Option (List ListPoly × Bool × SquareCache)
  | m, [], acc, st => some (acc.reverse, st, m)
  | m, i :: is, acc, st =>
    match factorBy g m i with
    | (some (p, s), m) => factorsBy g m is (p :: acc) (st && s)
    | (none, _) => none

/-- With a valid square cache and matching premise lookups, `factorsBy` propagates failure from
`factorList`; on success it prepends `acc.reverse` to the factors, conjoins the strictness flag
with `st`, and returns a valid square cache. -/
theorem factorsBy_spec {g : Nat → Option Formula} {cs : List Formula} :
    ∀ (m : SquareCache) (is : List Nat) (acc : List ListPoly) (st : Bool),
      SquareCache.Good cs m → (∀ i ∈ is, g i = cs[i]?) →
      (factorsBy g m is acc st).map (fun r => (r.1, r.2.1)) =
          (factorList cs is).map (fun r => (acc.reverse ++ r.1, st && r.2)) ∧
        ∀ r ∈ factorsBy g m is acc st, SquareCache.Good cs r.2.2
  | m, [], acc, st, hm, _ => by simp [factorsBy, factorList, hm]
  | m, i :: is, acc, st, hm, hg => by
    obtain ⟨h1, h2⟩ := factorBy_spec (hg i (List.mem_cons_self ..)) hm
    rw [factorsBy, factorList]
    revert h1 h2
    rcases factorBy g m i with ⟨_ | ⟨p, s⟩, m'⟩ <;> intro h1 h2 <;> simp only at h1 h2 ⊢
    · rw [← h1]; simp
    · rw [← h1]
      obtain ⟨ih1, ih2⟩ := factorsBy_spec m' is (p :: acc) (st && s) h2
        fun j hj => hg j (List.mem_cons_of_mem _ hj)
      refine ⟨?_, ih2⟩
      rw [ih1]
      cases factorList cs is with
      | none => rfl
      | some r => simp [Bool.and_assoc]

/-- `productValues` reading premise `i` as `g i` and squaring each `≠` premise once, after
the values `acc` (last first), in constant stack space. -/
@[specialize] def productValuesBy (g : Nat → Option Formula) :
    SquareCache → List Product → List (ListPoly × Bool) → Option (List (ListPoly × Bool))
  | _, [], acc => some acc.reverse
  | m, t :: ts, acc =>
    match factorsBy g m t.factors [] true with
    | some (ps, st, m) =>
      productValuesBy g m ts
        ((ListPoly.smul t.weight (prodList (ps ++ t.squares.map fun s => ListPoly.mul s s)),
          st && t.squares.isEmpty && decide (0 < t.weight)) :: acc)
    | none => none

/-- With a valid square cache and matching factor lookups, `productValuesBy` propagates failure
from `productValues`, or prepends `acc.reverse` to its successful list of product values and
flags. -/
theorem productValuesBy_eq {g : Nat → Option Formula} {cs : List Formula} :
    ∀ (m : SquareCache) (ts : List Product) (acc : List (ListPoly × Bool)),
      SquareCache.Good cs m → (∀ t ∈ ts, ∀ i ∈ t.factors, g i = cs[i]?) →
      productValuesBy g m ts acc = (productValues cs ts).map (acc.reverse ++ ·)
  | _, [], acc, _, _ => by simp [productValuesBy, productValues]
  | m, t :: ts, acc, hm, hg => by
    obtain ⟨h1, h2⟩ := factorsBy_spec m t.factors [] true hm (hg t (List.mem_cons_self ..))
    rw [productValuesBy, productValues, Product.value]
    revert h1 h2
    rcases factorsBy g m t.factors [] true with _ | ⟨ps, st, m'⟩ <;> intro h1 h2
    · cases h : factorList cs t.factors <;> simp_all
    · cases h : factorList cs t.factors with
      | none => simp_all
      | some r =>
        simp only [h, Option.map_some, List.reverse_nil, List.nil_append, Bool.true_and,
          Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only
        rw [productValuesBy_eq m' ts _ (h2 _ rfl) fun u hu => hg u (List.mem_cons_of_mem _ hu)]
        cases productValues cs ts <;> simp

/-- Whether the products `ts` reference at most `b` premises in all. -/
def refsWithin (b : Nat) : List Product → Bool
  | [] => true
  | t :: ts => (t.factors.drop b).isEmpty && refsWithin (b - t.factors.length) ts

/-- `productValues` reading the premise list, for at most four products with at most
eight premise references. -/
def productValuesShort (cs : List Formula) : List Product → Option (List (ListPoly × Bool))
  | [] => some []
  | t :: ts =>
    match t.value cs, productValuesShort cs ts with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- `productValuesShort` and `productValues` give the same product values and strictness flags,
or both reject a product with a factor reference that is missing or neither an inequality nor a
`≠` premise. -/
theorem productValuesShort_eq (cs : List Formula) :
    ∀ ts, productValuesShort cs ts = productValues cs ts
  | [] => rfl
  | t :: ts => by simp only [productValuesShort, productValues, productValuesShort_eq cs ts]

/-- `productValues`: on the list for at most four products with at most eight references,
otherwise with `O(1)` premise lookups in an array, squaring each `≠` premise once. -/
def productValuesImpl (cs : List Formula) (ts : List Product) :
    Option (List (ListPoly × Bool)) :=
  if (ts.drop 4).isEmpty && refsWithin 8 ts then productValuesShort cs ts
  else
    let a := premises cs (indexBound (ts.flatMap (·.factors)))
    productValuesBy (a[·]?) {} ts []

/-- `productValuesImpl`, reading the premises from an array beyond four products or eight
references, gives the same product values and strictness flags as `productValues`, or rejects
the same products. -/
@[csimp] theorem productValues_eq_productValuesImpl :
    @productValues = @productValuesImpl := by
  funext cs ts
  unfold productValuesImpl
  split
  · exact (productValuesShort_eq cs ts).symm
  · rw [productValuesBy_eq {} ts [] (SquareCache.good_empty cs) fun t ht i hi =>
      getElem?_premises (lt_indexBound (List.mem_flatMap.mpr ⟨t, ht, hi⟩))]
    cases productValues cs ts <;> simp

/-- The values of the products, summed by balanced merging, and whether one is strict. -/
def productSum (cs : List Formula) (terms : List Product) : Option (ListPoly × Bool) :=
  match productValues cs terms with
  | some vs =>
    some (MvPoly.Kernel.mergeRows vs.length (vs.map (·.1)), vs.any (·.2))
  | none => none

/-- Whether `c` compares a constant polynomial and the comparison fails, the
condition `Leaf.constant` checks and the producer searches for. -/
def failsConstant : Formula → Bool
  | .atom p c =>
    match constVal? (MvPoly.Kernel.normalize p) with
    | some v => !evalCmp c v
    | none => false
  | _ => false

/-- Check a leaf rule against a conjunct list. -/
def Leaf.check (cs : List Formula) : Leaf → Bool
  | .absurd i =>
    match cs[i]? with
    | some .ff => true
    | _ => false
  | .constant i =>
    match cs[i]? with
    | some c => failsConstant c
    | none => false
  | .clash i j =>
    match cs[i]?, cs[j]? with
    | some (.atom p c), some (.atom q d) =>
      decide (MvPoly.Kernel.normalize p = MvPoly.Kernel.normalize q) &&
        [-1, 0, 1].all fun s => !(evalCmp c s && evalCmp d s)
    | _, _ => false
  | .combine ineqs eqs squares =>
    match inequalitySum cs ineqs, equalitySum cs eqs with
    | some (s, strict), some e =>
      match constVal? (MvPoly.Kernel.normalize (ListPoly.add s (ListPoly.add e
        (squareSum squares)))) with
      | some v => decide (v < 0) || (strict && decide (v ≤ 0))
      | none => false
    | _, _ => false
  | .psatz terms eqs =>
    match productSum cs terms, equalitySum cs eqs with
    | some (s, strict), some e =>
      match constVal? (MvPoly.Kernel.normalize (ListPoly.add s e)) with
      | some v => decide (v < 0) || (strict && decide (v ≤ 0))
      | none => false
    | _, _ => false

namespace Kernel

/-- Check a refutation of the conjunct list `cs` of arity `n`. Compiled code runs
`refuteM` (`refute_eq_refuteImpl`). -/
noncomputable def refute (budget : Budget) : (n : Nat) → List Formula → Refutation → Bool
  | _, cs, .leaf rule => rule.check cs
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) =>
      refute budget n (expand (cs.set i p)) left && refute budget n (expand (cs.set i q)) right
    | some (.iff p q) =>
      refute budget n (expand (cs.set i (.and (nnf false p) (nnf false q)))) left &&
        refute budget n (expand (cs.set i (.and q p))) right
    | some (.atom p .ne) =>
      refute budget n (cs.set i (.atom p .lt)) left &&
        refute budget n (cs.set i (.atom p .gt)) right
    | some (.atom p .ge) =>
      refute budget n (cs.set i (.atom p .gt)) left &&
        refute budget n (cs.set i (.atom p .eq)) right
    | some (.atom p .le) =>
      refute budget n (cs.set i (.atom p .lt)) left &&
        refute budget n (cs.set i (.atom p .eq)) right
    | _ => false
  | 0, _, .elim _ => false
  | n + 1, cs, .elim rest =>
    match elim n (conj cs) budget with
    | .success χ => refute budget n (expand [nnf true χ]) rest
    | .declined _ => false
  | 0, _, .swap _ _ => false
  | n + 1, cs, .swap j rest =>
    decide (j < n + 1) && cs.all (fun c => decide (c.Valid (n + 1))) &&
      refute budget (n + 1) (cs.map (Formula.swapTo j n)) rest

end Kernel

/-- `inequalitySum` reading premise `i` as `g i`. -/
def inequalitySumBy (g : Nat → Option Formula) (ineqs : List (Nat × Nat)) :
    Option (ListPoly × Bool) :=
  (inequalityRowsBy g ineqs [] false).map fun r => (MvPoly.Kernel.mergeRows r.1.length r.1, r.2)

/-- Reading the premises through a lookup that matches `cs` gives the same sum of weighted
inequality rows and the same flag for a strict premise with a positive multiplier as reading them
from `cs`, and the same rejection of invalid references. -/
theorem inequalitySumBy_eq {g : Nat → Option Formula} {cs : List Formula}
    (hg : ∀ i, g i = cs[i]?) (ineqs : List (Nat × Nat)) :
    inequalitySumBy g ineqs = inequalitySum cs ineqs := by
  unfold inequalitySumBy inequalitySum
  rw [inequalityRowsBy_eq ineqs [] false fun x _ => hg x.1]
  cases inequalityRows cs ineqs <;> simp

/-- `equalitySum` reading premise `j` as `g j`. -/
def equalitySumBy (g : Nat → Option Formula) (eqs : List (Nat × ListPoly)) : Option ListPoly :=
  (equalityRowsBy g eqs []).map fun rs => MvPoly.Kernel.mergeRows rs.length rs

/-- Reading the premises through a lookup that matches `cs` gives the same sum of polynomial
multiples of equality premises as reading them from `cs`, and the same rejection of invalid
references. -/
theorem equalitySumBy_eq {g : Nat → Option Formula} {cs : List Formula}
    (hg : ∀ i, g i = cs[i]?) (eqs : List (Nat × ListPoly)) :
    equalitySumBy g eqs = equalitySum cs eqs := by
  unfold equalitySumBy equalitySum
  rw [equalityRowsBy_eq eqs [] fun x _ => hg x.1]
  cases equalityRows cs eqs <;> simp

/-- `productSum` reading premise `i` as `g i`. -/
def productSumBy (g : Nat → Option Formula) (terms : List Product) : Option (ListPoly × Bool) :=
  match productValuesBy g {} terms [] with
  | some vs =>
    some (MvPoly.Kernel.mergeRows vs.length (vs.map (·.1)), vs.any (·.2))
  | none => none

/-- Matching premise lookups give the same sum of weighted products and the same rejection of
invalid references. On success, the flag holds exactly when some product has positive weight, no
explicit square factors, and every referenced factor is marked strict. -/
theorem productSumBy_eq {g : Nat → Option Formula} {cs : List Formula}
    (hg : ∀ i, g i = cs[i]?) (terms : List Product) :
    productSumBy g terms = productSum cs terms := by
  unfold productSumBy productSum
  rw [productValuesBy_eq {} terms [] (SquareCache.good_empty cs) fun _ _ i _ => hg i]
  cases productValues cs terms <;> simp

/-- `Leaf.check` reading premise `i` as `g i`. -/
def Leaf.checkBy (g : Nat → Option Formula) : Leaf → Bool
  | .absurd i =>
    match g i with
    | some .ff => true
    | _ => false
  | .constant i =>
    match g i with
    | some c => failsConstant c
    | none => false
  | .clash i j =>
    match g i, g j with
    | some (.atom p c), some (.atom q d) =>
      decide (MvPoly.Kernel.normalize p = MvPoly.Kernel.normalize q) &&
        [-1, 0, 1].all fun s => !(evalCmp c s && evalCmp d s)
    | _, _ => false
  | .combine ineqs eqs squares =>
    match inequalitySumBy g ineqs, equalitySumBy g eqs with
    | some (s, strict), some e =>
      match constVal? (MvPoly.Kernel.normalize (ListPoly.add s (ListPoly.add e
        (squareSum squares)))) with
      | some v => decide (v < 0) || (strict && decide (v ≤ 0))
      | none => false
    | _, _ => false
  | .psatz terms eqs =>
    match productSumBy g terms, equalitySumBy g eqs with
    | some (s, strict), some e =>
      match constVal? (MvPoly.Kernel.normalize (ListPoly.add s e)) with
      | some v => decide (v < 0) || (strict && decide (v ≤ 0))
      | none => false
    | _, _ => false

/-- Reading the premises through a lookup that matches `cs` gives the same acceptance decision
for the leaf's contradiction rule as reading them from `cs`. -/
theorem Leaf.checkBy_eq {g : Nat → Option Formula} {cs : List Formula} (hg : ∀ i, g i = cs[i]?)
    (r : Leaf) : r.checkBy g = r.check cs := by
  cases r <;> simp only [Leaf.checkBy, Leaf.check, hg, inequalitySumBy_eq hg, equalitySumBy_eq hg,
    productSumBy_eq hg]

/-- Whether a formula is a conjunction, which `expand` splits. -/
def Formula.isAnd : Formula → Bool
  | .and .. => true
  | _ => false

/-- A formula that is not a conjunction is its own only conjunct. -/
theorem conjuncts_of_isAnd {c : Formula} (h : c.isAnd = false) : conjuncts c = [c] := by
  cases c <;> simp_all [Formula.isAnd, conjuncts]

/-- No conjunct of a formula is a conjunction. -/
theorem conjuncts_not_and : ∀ {φ c : Formula}, c ∈ conjuncts φ → c.isAnd = false
  | .and p q, c, h => by
    simp only [conjuncts, List.mem_append] at h
    exact h.elim conjuncts_not_and conjuncts_not_and
  | .atom .., c, h | .tt, c, h | .ff, c, h | .not _, c, h | .or .., c, h | .iff .., c, h => by
    simp only [conjuncts, List.mem_singleton] at h
    subst h; rfl

/-- No element of `expand l` is a conjunction. -/
theorem expand_not_and {l : List Formula} {c : Formula} (h : c ∈ expand l) :
    c.isAnd = false := by
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
  exact conjuncts_not_and hd

/-- `expand` fixes a list none of whose elements is a conjunction. -/
theorem expand_of_flat : ∀ {l : List Formula}, (∀ c ∈ l, c.isAnd = false) → expand l = l
  | [], _ => rfl
  | c :: l, h => by
    rw [expand, List.flatMap_cons, conjuncts_of_isAnd (h c (List.mem_cons_self ..))]
    exact congrArg (c :: ·) (expand_of_flat fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- Exchanging two coordinates does not change whether a formula is a conjunction. -/
theorem isAnd_swapTo (j m : Nat) (c : Formula) : (Formula.swapTo j m c).isAnd = c.isAnd := by
  unfold Formula.swapTo
  split
  · rfl
  · cases c <;> rfl

/-- The conjunct sequence of `refuteM`. -/
abbrev Conjuncts := Seq Formula Unit

/-- `expand (cs.set i p)` for `i` below the length of `cs`: when no conjunct of `cs` is a
conjunction (`flat`), conjunct `i` is replaced by the conjuncts of `p` and the rest shared. -/
def expandAt (cs : Conjuncts) (flat : Bool) (i : Nat) (p : Formula) : Conjuncts :=
  match flat, conjuncts p with
  | true, y :: ys => (cs.set i y).insertAll (i + 1) ys
  | _, _ => Seq.ofList (expand (cs.toList.set i p))

/-- For a sized sequence and an in-range index, if `flat = true` implies every entry is a
non-conjunction, `expandAt` returns a sized sequence whose list is `expand` after replacing entry
`i` by `p`. -/
theorem expandAt_spec {cs : Conjuncts} {flat : Bool} {i : Nat} (p : Formula) (hs : cs.Sized)
    (hf : flat = true → ∀ c ∈ cs.toList, c.isAnd = false) (hi : i < cs.toList.length) :
    (expandAt cs flat i p).Sized ∧ (expandAt cs flat i p).toList = expand (cs.toList.set i p) := by
  unfold expandAt
  split
  · rename_i y ys hp
    have hf := hf rfl
    have hsp : ∀ a : Formula, cs.toList.set i a = cs.toList.take i ++ a :: cs.toList.drop (i + 1) :=
      fun a => by simp only [List.set_eq_take_append_cons_drop, hi, ↓reduceIte]
    have hset : (cs.set i y).toList = cs.toList.take i ++ y :: cs.toList.drop (i + 1) := by
      rw [Seq.toList_set hs, hsp]
    have hA : (cs.toList.take i).length = i := by simp; omega
    refine ⟨Seq.sized_insertAll _ _ (Seq.sized_set _ _ hs), ?_⟩
    rw [Seq.toList_insertAll (Seq.sized_set _ _ hs) _ _ (by rw [hset]; simp; omega), hset,
      hsp, expand, List.flatMap_append,
      List.flatMap_cons, hp,
      ← expand, ← expand, expand_of_flat fun c hc => hf c (List.mem_of_mem_take hc),
      expand_of_flat fun c hc => hf c (List.mem_of_mem_drop hc),
      List.take_append, List.drop_append, hA,
      List.take_of_length_le (by omega : (cs.toList.take i).length ≤ i + 1),
      List.drop_eq_nil_of_le (by omega : (cs.toList.take i).length ≤ i + 1),
      show i + 1 - i = 1 by omega]
    simp
  · exact ⟨Seq.sized_ofList _, Seq.toList_ofList _⟩

/-- A pending check of `refuteM`: `r` should refute the conjuncts `cs` of arity `n`. With
`flat`, no conjunct is a conjunction. The conjuncts of a right branch are computed only if
the left branch is accepted. -/
structure Pending where
  /-- The ambient number of coordinates for the pending check. -/
  n : Nat
  /-- A thunk holding the conjunct sequence for this pending check. -/
  cs : Thunk Conjuncts
  /-- The flag asserting that no pending conjunct is a conjunction. -/
  flat : Bool
  /-- The refutation to check. -/
  r : Refutation

/-- The conjuncts are sized, and flat as claimed. -/
def Pending.Good (p : Pending) : Prop :=
  p.cs.get.Sized ∧ (p.flat = true → ∀ c ∈ p.cs.get.toList, c.isAnd = false)

/-- Run the pending checks `ps` in order, as `Kernel.refute` on each, with `tick` before each
split and elimination. The checks wait on a list, so the native stack does not grow with the
depth of the refutation. -/
def refuteLoop {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    List Pending → m Bool
  | [] => pure true
  | ⟨n, cs, flat, r⟩ :: rest =>
    match r with
    | .leaf rule => if rule.checkBy cs.get.get? then refuteLoop tick budget rest else pure false
    | .branch i left right =>
      match cs.get.get? i with
      | some (.or p q) => do
        tick
        refuteLoop tick budget (⟨n, .pure (expandAt cs.get flat i p), true, left⟩ ::
          ⟨n, .mk fun _ => expandAt cs.get flat i q, true, right⟩ :: rest)
      | some (.iff p q) => do
        tick
        refuteLoop tick budget
          (⟨n, .pure (expandAt cs.get flat i (.and (nnf false p) (nnf false q))), true, left⟩ ::
            ⟨n, .mk fun _ => expandAt cs.get flat i (.and q p), true, right⟩ :: rest)
      | some (.atom p .ne) => do
        tick
        refuteLoop tick budget (⟨n, .pure (cs.get.set i (.atom p .lt)), flat, left⟩ ::
          ⟨n, .mk fun _ => cs.get.set i (.atom p .gt), flat, right⟩ :: rest)
      | some (.atom p .ge) => do
        tick
        refuteLoop tick budget (⟨n, .pure (cs.get.set i (.atom p .gt)), flat, left⟩ ::
          ⟨n, .mk fun _ => cs.get.set i (.atom p .eq), flat, right⟩ :: rest)
      | some (.atom p .le) => do
        tick
        refuteLoop tick budget (⟨n, .pure (cs.get.set i (.atom p .lt)), flat, left⟩ ::
          ⟨n, .mk fun _ => cs.get.set i (.atom p .eq), flat, right⟩ :: rest)
      | _ => pure false
    | .elim r =>
      match n with
      | 0 => pure false
      | n + 1 => do
        tick
        match ← elimQuantM tick .existsReal n (conj cs.get.toList) budget with
        | .success χ =>
          refuteLoop tick budget (⟨n, .pure (Seq.ofList (expand [nnf true χ])), true, r⟩ :: rest)
        | .declined _ => pure false
    | .swap j r =>
      match n with
      | 0 => pure false
      | n + 1 =>
        let l := cs.get.toList
        if decide (j < n + 1) && l.all (fun c => decide (c.Valid (n + 1))) then
          refuteLoop tick budget
            (⟨n + 1, .pure (Seq.ofList (l.map (Formula.swapTo j n))), flat, r⟩ :: rest)
        else pure false
termination_by ps => (ps.map fun p => sizeOf p.r).sum

/-- If `cs` is sized and its entries are non-conjunctions whenever `flat` is true, a thunk
holding `cs.set i a` gives a good pending check for a non-conjunction `a`; an out-of-range index
leaves the entries unchanged. -/
theorem Pending.good_set {cs : Conjuncts} {flat : Bool} (hs : cs.Sized)
    (hf : flat = true → ∀ c ∈ cs.toList, c.isAnd = false) (n i : Nat) (a : Formula)
    (ha : a.isAnd = false) (r : Refutation) :
    ∀ t : Thunk Conjuncts, t.get = cs.set i a → Pending.Good ⟨n, t, flat, r⟩ := by
  intro t ht
  simp only [Pending.Good, ht]
  refine ⟨Seq.sized_set _ _ hs, fun h c hc => ?_⟩
  rw [Seq.toList_set hs] at hc
  rcases List.mem_or_eq_of_mem_set hc with hc | rfl
  · exact hf h c hc
  · exact ha

/-- Forcing `Thunk.mk f` runs `f`; `simp` uses it as a definitional step, which leaves no constant
in the proof term. -/
theorem get_thunk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-- Forcing `Thunk.pure a` gives `a`; `simp` uses it as a definitional step, which leaves no
constant in the proof term. -/
theorem get_thunk_pure {α : Type} (a : α) : (Thunk.pure a).get = a := rfl

/-- For good pending checks `ps`, `refuteLoop` in `Id` with the trivial `tick` accepts exactly when
`Kernel.refute` accepts every check of `ps`. -/
theorem refuteLoop_id (budget : Budget) (ps : List Pending) (hp : ∀ p ∈ ps, p.Good) :
    Id.run (refuteLoop (pure ()) budget ps) =
      ps.all fun p => Kernel.refute budget p.n p.cs.get.toList p.r := by
  induction ps using refuteLoop.induct with
  | case1 => simp [refuteLoop]
  | case2 n cs flat rest rule h ih =>
    obtain ⟨⟨hs, _⟩, hrest⟩ := List.forall_mem_cons.mp hp
    rw [refuteLoop]
    simp only [h, ↓reduceIte]
    rw [ih hrest]
    simp only [List.all_cons, Kernel.refute, ← Leaf.checkBy_eq (Seq.get?_eq hs), h, Bool.true_and]
  | case3 n cs flat rest rule h =>
    obtain ⟨⟨hs, _⟩, _⟩ := List.forall_mem_cons.mp hp
    rw [refuteLoop]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [List.all_cons, Kernel.refute, ← Leaf.checkBy_eq (Seq.get?_eq hs)]
    simp [h]
  | case4 n cs flat rest i left right p q h ih =>
    obtain ⟨⟨hs, hf⟩, hrest⟩ := List.forall_mem_cons.mp hp
    have hi : cs.get.toList[i]? = some (.or p q) := Seq.get?_eq hs i ▸ h
    have hlt : i < cs.get.toList.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨sp, ep⟩ := expandAt_spec (flat := flat) p hs hf hlt
    obtain ⟨sq, eq⟩ := expandAt_spec (flat := flat) q hs hf hlt
    rw [refuteLoop]
    simp only [h, pure_bind]
    rw [ih ?_]
    · simp only [List.all_cons, Kernel.refute, hi, ep, eq, Bool.and_assoc, get_thunk_pure, get_thunk]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨sp, fun _ c hc => expand_not_and (ep ▸ hc)⟩
      · exact ⟨sq, fun _ c hc => expand_not_and (eq ▸ hc)⟩
      · exact hrest x hx
  | case5 n cs flat rest i left right p q h ih =>
    obtain ⟨⟨hs, hf⟩, hrest⟩ := List.forall_mem_cons.mp hp
    have hi : cs.get.toList[i]? = some (.iff p q) := Seq.get?_eq hs i ▸ h
    have hlt : i < cs.get.toList.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨sp, ep⟩ := expandAt_spec (flat := flat) (.and (nnf false p) (nnf false q)) hs hf hlt
    obtain ⟨sq, eq⟩ := expandAt_spec (flat := flat) (.and q p) hs hf hlt
    rw [refuteLoop]
    simp only [h, pure_bind]
    rw [ih ?_]
    · simp only [List.all_cons, Kernel.refute, hi, ep, eq, Bool.and_assoc, get_thunk_pure, get_thunk]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨sp, fun _ c hc => expand_not_and (ep ▸ hc)⟩
      · exact ⟨sq, fun _ c hc => expand_not_and (eq ▸ hc)⟩
      · exact hrest x hx
  | case6 n cs flat rest i left right p h ih | case7 n cs flat rest i left right p h ih
  | case8 n cs flat rest i left right p h ih =>
    obtain ⟨⟨hs, hf⟩, hrest⟩ := List.forall_mem_cons.mp hp
    have hi := Seq.get?_eq hs i ▸ h
    rw [refuteLoop]
    simp only [h, pure_bind]
    rw [ih ?_]
    · simp only [List.all_cons, Kernel.refute, hi, Seq.toList_set hs, Bool.and_assoc,
        get_thunk_pure, get_thunk]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact Pending.good_set hs hf n i _ rfl _ _ rfl
      · exact Pending.good_set hs hf n i _ rfl _ _ rfl
      · exact hrest x hx
  | case9 n cs flat rest i left right h1 h2 h3 h4 h5 =>
    obtain ⟨⟨hs, _⟩, _⟩ := List.forall_mem_cons.mp hp
    rw [refuteLoop]
    simp only [List.all_cons, Kernel.refute, ← Seq.get?_eq hs i]
    simp
  | case10 => simp [refuteLoop, Kernel.refute]
  | case11 cs flat rest r n ih =>
    obtain ⟨_, hrest⟩ := List.forall_mem_cons.mp hp
    have h := elimQuantM_id .existsReal n (conj cs.get.toList) budget
    simp only [Kernel.elimQuant] at h
    rw [refuteLoop]
    simp only [List.all_cons, Kernel.refute, pure_bind, Id.run_bind, h]
    split
    · rename_i χ _
      rw [ih χ ?_]
      · simp [get_thunk_pure]
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨Seq.sized_ofList _, fun _ c hc => expand_not_and (by simpa [get_thunk_pure] using hc)⟩
        · exact hrest x hx
    · rfl
  | case12 => simp [refuteLoop, Kernel.refute]
  | case13 cs flat rest j r n l h ih =>
    obtain ⟨⟨hs, hf⟩, hrest⟩ := List.forall_mem_cons.mp hp
    rw [refuteLoop]
    simp only [l] at h ih
    simp only [h, ↓reduceIte]
    rw [ih ?_]
    · simp only [List.all_cons, Kernel.refute, Seq.toList_ofList, h, Bool.true_and,
        get_thunk_pure]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨Seq.sized_ofList _, fun hfl c hc => ?_⟩
        simp only [get_thunk_pure, Seq.toList_ofList, List.mem_map] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        rw [isAnd_swapTo]; exact hf hfl d hd
      · exact hrest x hx
  | case14 cs flat rest j r n l h =>
    rw [refuteLoop]
    simp only [l] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [List.all_cons, Kernel.refute]
    simp [h]

/-- `Kernel.refute` on the conjunct list, recursively, running `tick` before each split and
elimination: `refuteM` for small refutations. -/
def refuteListM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    (n : Nat) → List Formula → Refutation → m Bool
  | _, cs, .leaf rule => pure (rule.check cs)
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) => do
      tick
      if ← refuteListM tick budget n (expand (cs.set i p)) left then
        refuteListM tick budget n (expand (cs.set i q)) right
      else pure false
    | some (.iff p q) => do
      tick
      if ← refuteListM tick budget n (expand (cs.set i (.and (nnf false p) (nnf false q))))
          left then
        refuteListM tick budget n (expand (cs.set i (.and q p))) right
      else pure false
    | some (.atom p .ne) => do
      tick
      if ← refuteListM tick budget n (cs.set i (.atom p .lt)) left then
        refuteListM tick budget n (cs.set i (.atom p .gt)) right
      else pure false
    | some (.atom p .ge) => do
      tick
      if ← refuteListM tick budget n (cs.set i (.atom p .gt)) left then
        refuteListM tick budget n (cs.set i (.atom p .eq)) right
      else pure false
    | some (.atom p .le) => do
      tick
      if ← refuteListM tick budget n (cs.set i (.atom p .lt)) left then
        refuteListM tick budget n (cs.set i (.atom p .eq)) right
      else pure false
    | _ => pure false
  | 0, _, .elim _ => pure false
  | n + 1, cs, .elim rest => do
    tick
    match ← elimQuantM tick .existsReal n (conj cs) budget with
    | .success χ => refuteListM tick budget n (expand [nnf true χ]) rest
    | .declined _ => pure false
  | 0, _, .swap _ _ => pure false
  | n + 1, cs, .swap j rest =>
    if decide (j < n + 1) && cs.all (fun c => decide (c.Valid (n + 1))) then
      refuteListM tick budget (n + 1) (cs.map (Formula.swapTo j n)) rest
    else pure false

/-- In `Id` with the trivial `tick`, `refuteListM` and `Kernel.refute` make the same acceptance
decision on the refutation `r` of the conjuncts `cs` at arity `n`. -/
theorem refuteListM_id (budget : Budget) (n : Nat) (cs : List Formula) (r : Refutation) :
    Id.run (refuteListM (pure ()) budget n cs r) = Kernel.refute budget n cs r := by
  induction r generalizing n cs with
  | leaf rule => rfl
  | branch i left right ihl ihr =>
    simp only [refuteListM, Kernel.refute]
    split
    · simp only [Id.run_bind, pure_bind, ihl]
      cases Kernel.refute budget n _ left
      · rfl
      · exact ihr _ _
    · simp only [Id.run_bind, pure_bind, ihl]
      cases Kernel.refute budget n _ left
      · rfl
      · exact ihr _ _
    · simp only [Id.run_bind, pure_bind, ihl]
      cases Kernel.refute budget n _ left
      · rfl
      · exact ihr _ _
    · simp only [Id.run_bind, pure_bind, ihl]
      cases Kernel.refute budget n _ left
      · rfl
      · exact ihr _ _
    · simp only [Id.run_bind, pure_bind, ihl]
      cases Kernel.refute budget n _ left
      · rfl
      · exact ihr _ _
    · rfl
  | elim rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h := elimQuantM_id .existsReal n (conj cs) budget
      simp only [Kernel.elimQuant] at h
      simp only [refuteListM, Kernel.refute, pure_bind, Id.run_bind, h]
      split <;> simp [ih]
  | swap j rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [refuteListM, Kernel.refute]
      split <;> rename_i hb
      · simp only [hb, Bool.true_and, ih]
      · simp only [Bool.not_eq_true] at hb
        rw [hb]; rfl

/-- Whether `r` has at most `b` nodes, reading at most `b + 1` of them. -/
def Refutation.within (b : Nat) (r : Refutation) : Bool := go (b + 1) r != 0
where
  /-- One more than the budget left after the nodes of `r`, or `0` if they do not fit in
  `f - 1`. -/
  go (f : Nat) : Refutation → Nat
    | .leaf _ => f - 1
    | .branch _ l r => if f ≤ 1 then 0 else let g := go (f - 1) l; if g = 0 then 0 else go g r
    | .elim r | .swap _ r => if f ≤ 1 then 0 else go (f - 1) r

/-- `Kernel.refute`, running `tick` before each split and elimination. The pending branches
wait on a list (`refuteLoop`), so the traversal's native stack does not grow with the depth of
the refutation. The conjuncts are a persistent sequence: a split of a comparison replaces one
conjunct in logarithmic time, a split of a disjunction or a biconditional also flattens the
chosen case and inserts its conjuncts (or rebuilds the sequence when an input conjunct is a
conjunction), and a leaf reads its premises in logarithmic time each. A refutation of at most 32 nodes is
checked on the list (`refuteListM`), within a native stack bounded by its depth. -/
def refuteM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) (n : Nat)
    (cs : List Formula) (r : Refutation) : m Bool :=
  if r.within 32 then refuteListM tick budget n cs r
  else refuteLoop tick budget [⟨n, .pure (Seq.ofList cs), !cs.any Formula.isAnd, r⟩]

/-- In `Id` with the trivial `tick`, `refuteM` and `Kernel.refute` make the same acceptance
decision on the refutation `r` of the conjuncts `cs` at arity `n`. -/
theorem refuteM_id (budget : Budget) (n : Nat) (cs : List Formula) (r : Refutation) :
    Id.run (refuteM (pure ()) budget n cs r) = Kernel.refute budget n cs r := by
  unfold refuteM
  split
  · exact refuteListM_id budget n cs r
  rw [refuteLoop_id]
  · simp [get_thunk_pure]
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨Seq.sized_ofList _, fun h c hc => ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at h
    simp only [get_thunk_pure, Seq.toList_ofList] at hc
    simpa using h c hc

namespace Kernel

/-- `refute` on the conjunct list, recursively: `refuteImpl` for small refutations. -/
def refuteList (budget : Budget) : (n : Nat) → List Formula → Refutation → Bool
  | _, cs, .leaf rule => rule.check cs
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) =>
      refuteList budget n (expand (cs.set i p)) left && refuteList budget n (expand (cs.set i q)) right
    | some (.iff p q) =>
      refuteList budget n (expand (cs.set i (.and (nnf false p) (nnf false q)))) left &&
        refuteList budget n (expand (cs.set i (.and q p))) right
    | some (.atom p .ne) =>
      refuteList budget n (cs.set i (.atom p .lt)) left &&
        refuteList budget n (cs.set i (.atom p .gt)) right
    | some (.atom p .ge) =>
      refuteList budget n (cs.set i (.atom p .gt)) left &&
        refuteList budget n (cs.set i (.atom p .eq)) right
    | some (.atom p .le) =>
      refuteList budget n (cs.set i (.atom p .lt)) left &&
        refuteList budget n (cs.set i (.atom p .eq)) right
    | _ => false
  | 0, _, .elim _ => false
  | n + 1, cs, .elim rest =>
    match elim n (conj cs) budget with
    | .success χ => refuteList budget n (expand [nnf true χ]) rest
    | .declined _ => false
  | 0, _, .swap _ _ => false
  | n + 1, cs, .swap j rest =>
    decide (j < n + 1) && cs.all (fun c => decide (c.Valid (n + 1))) &&
      refuteList budget (n + 1) (cs.map (Formula.swapTo j n)) rest

/-- `refuteList` and `refute` make the same acceptance decision on the refutation `r` of the
conjuncts `cs` at arity `n`. -/
theorem refuteList_eq (budget : Budget) (n : Nat) (cs : List Formula) (r : Refutation) :
    refuteList budget n cs r = refute budget n cs r := by
  induction r generalizing n cs with
  | leaf rule => rfl
  | branch i left right ihl ihr =>
    simp only [refuteList, refute]
    split <;> simp only [ihl, ihr]
  | elim rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [refuteList, refute]
      split <;> simp only [ih]
  | swap j rest ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [refuteList, refute, ih]

/-- `refute`: on the list for at most 32 nodes, otherwise through the sequence loop of
`refuteM`. -/
def refuteImpl (budget : Budget) (n : Nat) (cs : List Formula) (r : Refutation) : Bool :=
  if r.within 32 then refuteList budget n cs r
  else Id.run (refuteM (pure ()) budget n cs r)

/-- `refuteImpl`, checking refutations of more than 32 nodes through the sequence loop, makes
the same acceptance decision as `refute` on every refutation. -/
@[csimp] theorem refute_eq_refuteImpl : @refute = @refuteImpl := by
  funext budget n cs r
  unfold refuteImpl
  split
  · exact (refuteList_eq budget n cs r).symm
  · exact (refuteM_id budget n cs r).symm

/-- Accept `r` as a refutation of `∃ x, φ` (arity `n + 1`, `x` the last
coordinate) at every valuation of the first `n` coordinates. -/
def checkRefute (n : Nat) (φ : Formula) (r : Refutation) (budget : Budget := {}) : Bool :=
  decide (φ.Valid (n + 1)) && refute budget (n + 1) (expand [nnf true φ]) r

/-- Accept `r` as a proof of the universal closure of the matrix `φ` of arity
`n`, by refuting its negation. -/
def proveForall (n : Nat) (φ : Formula) (r : Refutation) (budget : Budget := {}) : Bool :=
  decide (φ.Valid n) && refute budget n (expand [nnf false φ]) r

/-- Prove a universal sentence by refuting the negation of its matrix. -/
def refuteSentence (qs : List Quantifier) (φ : Formula) (r : Refutation) (budget : Budget := {}) :
    Bool :=
  qs.all (· == .forallReal) && proveForall qs.length φ r budget

end Kernel

/-- `Kernel.refuteSentence`, running `tick` before each elimination. -/
def refuteSentenceM {m : Type → Type} [Monad m] (tick : m Unit) (qs : List Quantifier)
    (φ : Formula) (r : Refutation) (budget : Budget := {}) : m Bool :=
  if qs.all (· == .forallReal) && decide (φ.Valid qs.length) then
    refuteM tick budget qs.length (expand [nnf false φ]) r
  else pure false

/-- In `Id` with `tick := pure ()`, `refuteSentenceM` and `Kernel.refuteSentence` both accept
exactly when the prefix is universal, the matrix is valid at arity `qs.length`, and `r` refutes
the flattened conjuncts of the negated matrix in negation normal form. -/
theorem refuteSentenceM_id (qs : List Quantifier) (φ : Formula) (r : Refutation)
    (budget : Budget) :
    Id.run (refuteSentenceM (pure ()) qs φ r budget) = Kernel.refuteSentence qs φ r budget := by
  unfold refuteSentenceM Kernel.refuteSentence Kernel.proveForall
  split <;> rename_i h
  · simp only [Bool.and_eq_true] at h
    simp [h.1, h.2, refuteM_id]
  · simp only [Bool.and_eq_true, not_and] at h
    cases hq : qs.all (· == .forallReal)
    · rfl
    · simp [hq] at h ⊢
      simp [h]

/-! # The reference producer -/

/-- The first conjunct that is `false` or a constant comparison that fails. -/
def closedLeaf (cs : List Formula) : Option Leaf :=
  let rec /-- Starting at index `i`, return an `.absurd` leaf for the first literal `false` or a
  `.constant` leaf for the first failed constant comparison, whichever comes first, or `none` if
  neither occurs. -/ go : Nat → List Formula → Option Leaf
    | _, [] => none
    | i, c :: rest =>
      if c matches .ff then some (.absurd i)
      else if failsConstant c then some (.constant i)
      else go (i + 1) rest
  go 0 cs

/-- Whether a conjunct is split into two cases: a disjunction or a biconditional. -/
def isSplit : Formula → Bool
  | .or .. | .iff .. => true
  | _ => false

/-- Whether a conjunct closes a branch: `false`, or a constant comparison that fails. -/
def closes (c : Formula) : Bool := c matches .ff || failsConstant c

/-- Whether `nnf pos φ`, its conjuncts flattened, has a conjunct that `closes`, read through
at most `d` nested conjunctions. -/
def closesAt : Nat → Bool → Formula → Bool
  | _, true, .atom p c => failsConstant (.atom p c)
  | _, false, .atom p c => failsConstant (.atom p c.complement)
  | _, true, .ff | _, false, .tt => true
  | d + 1, true, .and p q => closesAt d true p || closesAt d true q
  | d + 1, false, .or p q => closesAt d false p || closesAt d false q
  | d + 1, pos, .not p => closesAt d (!pos) p
  | _, _, _ => false

/-- Whether a split conjunct closes its branch in both cases at once, as far as `closesAt`
reads its cases: the disjuncts of `p ∨ q`, or `¬p ∧ ¬q` and `q ∧ p` for `p ↔ q`. -/
def closesSplit : Formula → Bool
  | .or p q => closesAt 3 true p && closesAt 3 true q
  | .iff p q =>
    (closesAt 3 true p || closesAt 3 true q) && (closesAt 3 false q || closesAt 3 false p)
  | _ => false

/-- The conjunct the producers split next: the first split conjunct that closes both of its
cases at once, otherwise the first disjunctive or biconditional conjunct. -/
def nextSplit (cs : List Formula) : Option Nat :=
  (cs.findIdx? closesSplit).or (cs.findIdx? isSplit)

/-- What the producers look for in a run of conjuncts: its length, whether none is a
conjunction, the first conjunct that closes a branch (`false`, or a constant comparison that
fails), the first split conjunct that closes both of its cases at once (`closesSplit`), the
first disjunction or biconditional, and the first conjunct that passes the caller's `≠` test,
with the number that do. -/
structure Tags where
  /-- The number of conjuncts. -/
  len : Nat
  /-- Whether no conjunct is a conjunction. -/
  flat : Bool
  /-- The first index containing literal `false` or a failed constant comparison. -/
  closed : Option Nat
  /-- The first index where the depth-three `closesAt` tests detect a closing conjunct on both
  sides of a disjunction split or in both cases of a biconditional split. -/
  close : Option Nat
  /-- The index of the first disjunction or biconditional. -/
  split : Option Nat
  /-- The first index whose conjunct satisfies the supplied predicate `ne`. -/
  ne : Option Nat
  /-- The number of conjuncts satisfying the supplied predicate `ne`. -/
  nes : Nat

/-- The tags of two adjacent runs. -/
def Tags.combine (a b : Tags) : Tags :=
  ⟨a.len + b.len, a.flat && b.flat, a.closed.or (b.closed.map (a.len + ·)),
    a.close.or (b.close.map (a.len + ·)), a.split.or (b.split.map (a.len + ·)),
    a.ne.or (b.ne.map (a.len + ·)), a.nes + b.nes⟩

/-- A conjunct with its tags, for the `≠` test `ne`. -/
def Tags.of (ne : Formula → Bool) (c : Formula) : Formula × Tags :=
  let at0 (b : Bool) : Option Nat := if b then some 0 else none
  (c, ⟨1, !c.isAnd, at0 (closes c), at0 (closesSplit c), at0 (isSplit c), at0 (ne c),
    if ne c then 1 else 0⟩)

/-- A tagged conjunct is summarized by its tags. -/
instance : Measure (Formula × Tags) Tags := ⟨Prod.snd, ⟨0, true, none, none, none, none, 0⟩, Tags.combine⟩

/-- The conjunct sequence of the producers, each conjunct with its tags. The tags at the root
locate the next closed conjunct and the next split in constant time, and a split replaces one
conjunct in logarithmic time. -/
abbrev Tagged := Seq (Formula × Tags) Tags

namespace Tagged

/-- The tagged conjuncts `cs`. -/
def ofList (ne : Formula → Bool) (cs : List Formula) : Tagged := Seq.ofList (cs.map (Tags.of ne))

/-- The conjuncts. -/
def list (cs : Tagged) : List Formula := cs.toList.map (·.1)

/-- Conjunct `i` replaced by `c`. -/
def set (ne : Formula → Bool) (cs : Tagged) (i : Nat) (c : Formula) : Tagged :=
  Seq.set cs i (Tags.of ne c)

/-- `expand (cs.set i p)` for `i` below the length of `cs`: when no conjunct of `cs` is a
conjunction, conjunct `i` is replaced by the conjuncts of `p` and the rest shared. -/
def expandAt (ne : Formula → Bool) (cs : Tagged) (i : Nat) (p : Formula) : Tagged :=
  match cs.sum.flat, conjuncts p with
  | true, y :: ys => (Seq.set cs i (Tags.of ne y)).insertAll (i + 1) (ys.map (Tags.of ne))
  | _, _ => ofList ne (expand (cs.list.set i p))

end Tagged

/-- The first conjunct that is `false` or a constant comparison that fails, from the tags. -/
def Tagged.closed (cs : Tagged) : Option Leaf :=
  match cs.sum.closed with
  | some i =>
    match cs.get? i with
    | some (.ff, _) => some (.absurd i)
    | _ => some (.constant i)
  | none => none

/-- The conjuncts of a producer's visit: a list while there are at most 16, else a tagged
sequence, so that short branches pay no sequence overhead. -/
inductive Pool where
  | list (cs : List Formula)
  | seq (cs : Tagged)

namespace Pool

/-- `cs`, tagged by `ne` if it has more than 16 conjuncts. -/
def of (ne : Formula → Bool) (cs : List Formula) : Pool :=
  if (cs.drop 16).isEmpty then .list cs else .seq (Tagged.ofList ne cs)

/-- The conjuncts. -/
def toList : Pool → List Formula
  | .list cs => cs
  | .seq cs => cs.list

/-- Conjunct `i`, if there is one. -/
def get? : Pool → Nat → Option Formula
  | .list cs, i => cs[i]?
  | .seq cs, i => (cs.get? i).map (·.1)

/-- `closedLeaf` of the conjuncts. -/
def closed : Pool → Option Leaf
  | .list cs => closedLeaf cs
  | .seq cs => cs.closed

/-- `nextSplit` of the conjuncts. -/
def nextSplit : Pool → Option Nat
  | .list cs => Hex.VirtualSubst.nextSplit cs
  | .seq cs => cs.sum.close.or cs.sum.split

/-- Conjunct `i` replaced by `c`. -/
def set (ne : Formula → Bool) : Pool → Nat → Formula → Pool
  | .list cs, i, c => .list (cs.set i c)
  | .seq cs, i, c => .seq (Tagged.set ne cs i c)

/-- `expand (cs.set i p)`, for `i` below the number of conjuncts. -/
def expandAt (ne : Formula → Bool) : Pool → Nat → Formula → Pool
  | .list cs, i, p => of ne (expand (cs.set i p))
  | .seq cs, i, p => .seq (Tagged.expandAt ne cs i p)

end Pool

/-- A step of the producers, which keep their steps on a list so that the native stack does
not grow with the depth of the refutation. The pool of the root and of an elimination's output
(whose conjunct list is computed with the task), and the conjuncts of a right case, are computed
only when their visit has work left. -/
inductive Task where
  /-- Produce a refutation of the conjuncts `cs` of arity `n`. -/
  | visit (n : Nat) (cs : Pool)
  /-- Visit `Pool.of ne cs`, for the producer's `≠` test `ne`. -/
  | start (n : Nat) (cs : List Formula)
  /-- Visit `cs.expandAt ne i p`: the right case of a disjunction or a biconditional. -/
  | expand (n : Nat) (cs : Pool) (i : Nat) (p : Formula)
  /-- Visit `cs.set ne i c`: the right case of a comparison split. -/
  | set (n : Nat) (cs : Pool) (i : Nat) (c : Formula)
  /-- Combine the last two refutations into a split of conjunct `i`. -/
  | branch (i : Nat)
  /-- Wrap the last refutation in an elimination, preceded by the exchange of coordinate `j`
  with the last for `some j`. -/
  | elim (j : Option Nat)

/-- The arity and the conjuncts of a visit, for the producer's `≠` test `ne`. -/
def Task.open (ne : Formula → Bool) : Task → Nat × Pool
  | .visit n cs => (n, cs)
  | .start n cs => (n, Pool.of ne cs)
  | .expand n cs i p => (n, cs.expandAt ne i p)
  | .set n cs i c => (n, cs.set ne i c)
  | .branch _ | .elim _ => (0, .list [])

/-- The steps of `produceRefuteAuxM`: run the tasks in order, with the refutations produced so
far on the second list, newest first, and end with exactly one. -/
partial def produceRefuteLoop {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    List Task → List Refutation → Nat → m (Option (Refutation × Nat))
  | [], [r], work => pure (some (r, work))
  | .branch i :: ts, r :: l :: rs, work =>
    produceRefuteLoop tick budget ts (.branch i l r :: rs) work
  | .elim j :: ts, r :: rs, work =>
    produceRefuteLoop tick budget ts
      ((match j with | some j => .swap j (.elim r) | none => .elim r) :: rs) work
  | .branch _ :: _, _, _ | .elim _ :: _, _, _ | [], _, _ => pure none
  | t :: ts, rs, work =>
    if work = 0 then pure none else do
    let work := work - 1
    let (n, cs) := t.open fun _ => false
    match cs.closed with
    | some r => produceRefuteLoop tick budget ts (.leaf r :: rs) work
    | none =>
      match n with
      | k + 1 =>
        let cs := cs.toList
        let (js, feasible) := Kernel.ranking .existsReal 0 k (List.range (k + 1)) (conj cs) budget
        -- the first ranked candidate whose elimination succeeds, each tested for feasibility only
        -- when the search reaches it, as `Kernel.elimFirstWhere` does; then the last coordinate if
        -- it was not among the feasible ones (`tried`). The attempts, and their binds, are those of
        -- `(Kernel.candidates …)` followed by the last coordinate when it is not a candidate.
        let rec /-- The first coordinate `j` of `js` that passes `feasible` and whose elimination
        succeeds, with the output; failing that, the last coordinate `k`, if its elimination
        succeeds and it was not `tried`. -/ first : Bool → List Nat → m (Option (Nat × Formula))
          | tried, [] =>
            if tried then pure none else do
            tick
            match ← elimQuantM tick .existsReal k (conj cs) budget with
            | .success χ => pure (some (k, χ))
            | .declined _ => pure none
          | tried, j :: js =>
            if feasible j then do
              tick
              let cs := if j = k then cs else cs.map (Formula.swapTo j k)
              match ← elimQuantM tick .existsReal k (conj cs) budget with
              | .success χ => pure (some (j, χ))
              | .declined _ => first (tried || j == k) js
            else first tried js
        match ← first false js with
        | some (j, χ) =>
          -- an exchange is a second node
          if j ≠ k && work = 0 then return none
          let work := if j = k then work else work - 1
          produceRefuteLoop tick budget
            (.start k (expand [nnf true χ]) :: .elim (if j = k then none else some j) :: ts) rs
            work
        | none => pure none
      | 0 =>
        match cs.nextSplit with
        | some i =>
          match cs.get? i with
          | some (.or p q) => do
            tick
            produceRefuteLoop tick budget
              (.visit 0 (cs.expandAt (fun _ => false) i p) :: .expand 0 cs i q :: .branch i :: ts)
              rs work
          | some (.iff p q) => do
            tick
            produceRefuteLoop tick budget
              (.visit 0 (cs.expandAt (fun _ => false) i (.and (nnf false p) (nnf false q))) ::
                .expand 0 cs i (.and q p) :: .branch i :: ts) rs work
          | _ => pure none
        | none => pure none

/-- Produce a refutation by eliminating every coordinate and then splitting
the conjunct `nextSplit` picks, until each closed branch is contradictory, with the
remaining work.
Each step ranks and tries the coordinates as `Kernel.qe` does for one block of
existential quantifiers (`Kernel.ranking`, ties broken by the innermost current
coordinate, each candidate's `feasible` test run only when the search reaches it), then the
last coordinate if it was not a feasible candidate, exchanging the first
one whose elimination succeeds with the last (`swap`). Every node, an exchange
included, costs one unit of `work`, shared between the two cases of a split. Runs `tick` before
each elimination and each split. Returns `none` when every candidate
declines, a closed branch is satisfiable, or the work runs out. The pending cases wait on a list
of tasks (`produceRefuteLoop`), and above 16 conjuncts on a tagged sequence (`Pool`). -/
def produceRefuteAuxM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget)
    (n : Nat) (cs : List Formula) (work : Nat) : m (Option (Refutation × Nat)) :=
  produceRefuteLoop tick budget [.start n cs] [] work

/-- `produceRefuteAuxM` without interruption points. -/
def produceRefuteAux (budget : Budget) (n : Nat) (cs : List Formula) (work : Nat) :
    Option (Refutation × Nat) :=
  Id.run (produceRefuteAuxM (pure ()) budget n cs work)

/-- `produceRefuteAuxM` without the remaining work. -/
def produceRefuteM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget := {}) (n : Nat)
    (cs : List Formula) (work : Nat := 100000) : m (Option Refutation) := do
  return (← produceRefuteAuxM tick budget n cs work).map (·.1)

/-- `produceRefuteAux` without the remaining work. -/
def produceRefute (budget : Budget := {}) (n : Nat) (cs : List Formula) (work : Nat := 100000) :
    Option Refutation :=
  (produceRefuteAux budget n cs work).map (·.1)

/-! ## Entry points in `EIO`

The monadic drivers at `EIO ε`, compiled in this library. A caller in a library that is not
precompiled, such as the `virtual_subst` tactic, calls these rather than the drivers at its own
monad: the compiler would specialize a driver to that monad in the caller's module, and the
elimination would then run in the interpreter. -/

/-- `qeM` in `EIO ε`. -/
@[noinline] def qeEIO {ε : Type} (tick : EIO ε Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget := {}) (plan : List (List Nat) := [])
    (note : Nat → Nat → Formula → EIO ε Unit := fun _ _ _ => pure ()) : EIO ε Kernel.Outcome :=
  qeM tick n qs φ budget plan note

/-- `nestedM` in `EIO ε`, run by `nestedLoop` (`nestedLoop_eq`). -/
@[noinline] def nestedEIO {ε : Type} (tick : EIO ε Unit) (n : Nat) (t : Kernel.Tree)
    (budget : Budget := {}) : EIO ε (ElimResult Formula) :=
  nestedLoop tick budget [.visit n t] []

/-- `nestedValM` in `EIO ε`, run by `nestedValLoop` (`nestedValLoop_eq`). -/
@[noinline] def nestedValEIO {ε : Type} (tick : EIO ε Unit) (n : Nat) (t : Kernel.Tree)
    (budget : Budget := {}) : EIO ε (ElimResult (Formula × Bool)) :=
  nestedValLoop tick budget [.visit n t] []

/-- `produceM` in `EIO ε`. -/
@[noinline] def produceEIO {ε : Type} (tick : EIO ε Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget := {}) (maxRows : Nat := 100000) :
    EIO ε (Option (List Proposal)) :=
  produceM tick n qs φ budget maxRows

/-- `decideCertM` in `EIO ε`. -/
@[noinline] def decideCertEIO {ε : Type} (tick : EIO ε Unit) (qs : List Quantifier)
    (φ : Formula) (cert : List Proposal) (budget : Budget := {}) (maxRows : Nat := 100000) :
    EIO ε (Option Bool) :=
  decideCertM tick qs φ cert budget maxRows

/-- `produceRefuteM` in `EIO ε`. -/
@[noinline] def produceRefuteEIO {ε : Type} (tick : EIO ε Unit) (budget : Budget := {})
    (n : Nat) (cs : List Formula) (work : Nat := 100000) : EIO ε (Option Refutation) :=
  produceRefuteM tick budget n cs work

/-- `refuteSentenceM` in `EIO ε`. -/
@[noinline] def refuteSentenceEIO {ε : Type} (tick : EIO ε Unit) (qs : List Quantifier)
    (φ : Formula) (r : Refutation) (budget : Budget := {}) : EIO ε Bool :=
  refuteSentenceM tick qs φ r budget

end Hex.VirtualSubst
