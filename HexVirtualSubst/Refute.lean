/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Certificate

@[expose] public section

/-!
Refutation certificates. `Kernel.checkRefute n φ r` accepts when `r` refutes
`φ` at every point of arity `n + 1`, so that no value of the last coordinate
satisfies `φ` at any parameter valuation.

The checker works on a list of conjuncts in negation normal form (negations
absorbed into comparisons). A refutation either

- eliminates the last coordinate exactly and refutes the output (`elim`),
- exchanges a coordinate with the last one in every conjunct (`swap`),
- splits a disjunctive conjunct and refutes both cases (`branch`), or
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

/-- Negation normal form; `pos = false` negates. -/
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

/-- Flatten conjunctions in a list of conjuncts. -/
def expand (cs : List Formula) : List Formula := cs.flatMap conjuncts

/-- The conjunction of a list. -/
def conj : List Formula → Formula
  | [] => .tt
  | c :: cs => .and c (conj cs)

/-- A product `weight * Πᵢ cs[i] * Πₖ sₖ²` of the Positivstellensatz rule: `factors`
indexes the conjuncts and `squares` lists the `sₖ`. -/
structure Product where
  factors : List Nat
  squares : List ListPoly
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
  | leaf (rule : Leaf)
  /-- Conjunct `i` is a disjunction, `p ≠ 0` read as `p < 0 ∨ p > 0`, `p ≥ 0` read as
  `p > 0 ∨ p = 0`, or `p ≤ 0` read as `p < 0 ∨ p = 0`; refute each case. -/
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

theorem lt_indexBound {i : Nat} : ∀ {is : List Nat}, i ∈ is → i < indexBound is
  | j :: js, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_indexBound h) (Nat.le_max_right _ _)

/-- The first `k` premises, for constant-time lookup. A certificate reading premises
below `k` pays `O(k)` for the array, no more than its list lookups would cost. -/
def premises (cs : List Formula) (k : Nat) : Array Formula := (cs.take k).toArray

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

/-- `inequalityRows` reading the premises from an array. -/
def inequalityRowsAt (a : Array Formula) : List (Nat × Nat) → Option (List ListPoly × Bool)
  | [] => some ([], false)
  | (i, k) :: rest =>
    match a[i]?.bind inequality, inequalityRowsAt a rest with
    | some (p, strict), some (rs, st) =>
      some (ListPoly.smul k p :: rs, st || (strict && decide (0 < k)))
    | _, _ => none

theorem inequalityRowsAt_eq (cs : List Formula) (b : Nat) :
    ∀ refs : List (Nat × Nat), (∀ x ∈ refs, x.1 < b) →
      inequalityRowsAt (premises cs b) refs = inequalityRows cs refs
  | [], _ => rfl
  | (i, k) :: rest, h => by
    simp only [inequalityRowsAt, inequalityRows,
      getElem?_premises (h (i, k) (List.mem_cons_self ..)),
      inequalityRowsAt_eq cs b rest fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `inequalityRows` reading the premise list, for at most eight references. -/
def inequalityRowsShort (cs : List Formula) : List (Nat × Nat) → Option (List ListPoly × Bool)
  | [] => some ([], false)
  | (i, k) :: rest =>
    match cs[i]?.bind inequality, inequalityRowsShort cs rest with
    | some (p, strict), some (rs, st) =>
      some (ListPoly.smul k p :: rs, st || (strict && decide (0 < k)))
    | _, _ => none

theorem inequalityRowsShort_eq (cs : List Formula) :
    ∀ refs, inequalityRowsShort cs refs = inequalityRows cs refs
  | [] => rfl
  | (i, k) :: rest => by
    simp only [inequalityRowsShort, inequalityRows, inequalityRowsShort_eq cs rest]

/-- `inequalityRows` with `O(1)` premise lookups. -/
def inequalityRowsImpl (cs : List Formula) (refs : List (Nat × Nat)) :
    Option (List ListPoly × Bool) :=
  if (refs.drop 8).isEmpty then inequalityRowsShort cs refs
  else inequalityRowsAt (premises cs (indexBound (refs.map (·.1)))) refs

@[csimp] theorem inequalityRows_eq_inequalityRowsImpl :
    @inequalityRows = @inequalityRowsImpl := by
  funext cs refs
  unfold inequalityRowsImpl
  split
  · exact (inequalityRowsShort_eq cs refs).symm
  · exact (inequalityRowsAt_eq cs _ refs fun x hx => lt_indexBound (List.mem_map_of_mem hx)).symm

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

/-- `equalityRows` reading the premises from an array. -/
def equalityRowsAt (a : Array Formula) : List (Nat × ListPoly) → Option (List ListPoly)
  | [] => some []
  | (j, μ) :: rest =>
    match a[j]?.bind equality, equalityRowsAt a rest with
    | some e, some rs => some (ListPoly.mul μ e :: rs)
    | _, _ => none

theorem equalityRowsAt_eq (cs : List Formula) (b : Nat) :
    ∀ refs : List (Nat × ListPoly), (∀ x ∈ refs, x.1 < b) →
      equalityRowsAt (premises cs b) refs = equalityRows cs refs
  | [], _ => rfl
  | (j, μ) :: rest, h => by
    simp only [equalityRowsAt, equalityRows,
      getElem?_premises (h (j, μ) (List.mem_cons_self ..)),
      equalityRowsAt_eq cs b rest fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `equalityRows` reading the premise list, for at most eight references. -/
def equalityRowsShort (cs : List Formula) : List (Nat × ListPoly) → Option (List ListPoly)
  | [] => some []
  | (j, μ) :: rest =>
    match cs[j]?.bind equality, equalityRowsShort cs rest with
    | some e, some rs => some (ListPoly.mul μ e :: rs)
    | _, _ => none

theorem equalityRowsShort_eq (cs : List Formula) :
    ∀ refs, equalityRowsShort cs refs = equalityRows cs refs
  | [] => rfl
  | (j, μ) :: rest => by
    simp only [equalityRowsShort, equalityRows, equalityRowsShort_eq cs rest]

/-- `equalityRows` with `O(1)` premise lookups. -/
def equalityRowsImpl (cs : List Formula) (refs : List (Nat × ListPoly)) :
    Option (List ListPoly) :=
  if (refs.drop 8).isEmpty then equalityRowsShort cs refs
  else equalityRowsAt (premises cs (indexBound (refs.map (·.1)))) refs

@[csimp] theorem equalityRows_eq_equalityRowsImpl : @equalityRows = @equalityRowsImpl := by
  funext cs refs
  unfold equalityRowsImpl
  split
  · exact (equalityRowsShort_eq cs refs).symm
  · exact (equalityRowsAt_eq cs _ refs fun x hx => lt_indexBound (List.mem_map_of_mem hx)).symm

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

/-- The product of a list of polynomials; the empty product is the constant `1`. -/
def prodList : List ListPoly → ListPoly
  | [] => [([], 1)]
  | [p] => p
  | p :: ps => ListPoly.mul p (prodList ps)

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

/-- The values of the products. Compiled code reads the premises from one array
(`productValues_eq_productValuesImpl`). -/
noncomputable def productValues (cs : List Formula) :
    List Product → Option (List (ListPoly × Bool))
  | [] => some []
  | t :: ts =>
    match t.value cs, productValues cs ts with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- `factorList` reading the premises from an array. -/
def factorListAt (a : Array Formula) : List Nat → Option (List ListPoly × Bool)
  | [] => some ([], true)
  | i :: rest =>
    match a[i]?.bind factor, factorListAt a rest with
    | some (p, s), some (ps, st) => some (p :: ps, s && st)
    | _, _ => none

theorem factorListAt_eq (cs : List Formula) (b : Nat) :
    ∀ is : List Nat, (∀ i ∈ is, i < b) → factorListAt (premises cs b) is = factorList cs is
  | [], _ => rfl
  | i :: rest, h => by
    simp only [factorListAt, factorList, getElem?_premises (h i (List.mem_cons_self ..)),
      factorListAt_eq cs b rest fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- `Product.value` reading the premises from an array. -/
def Product.valueAt (a : Array Formula) (t : Product) : Option (ListPoly × Bool) :=
  match factorListAt a t.factors with
  | some (ps, st) =>
    some (ListPoly.smul t.weight (prodList (ps ++ t.squares.map fun s => ListPoly.mul s s)),
      st && t.squares.isEmpty && decide (0 < t.weight))
  | none => none

/-- `productValues` reading the premises from an array. -/
def productValuesAt (a : Array Formula) : List Product → Option (List (ListPoly × Bool))
  | [] => some []
  | t :: ts =>
    match t.valueAt a, productValuesAt a ts with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem productValuesAt_eq (cs : List Formula) (b : Nat) :
    ∀ ts : List Product, (∀ t ∈ ts, ∀ i ∈ t.factors, i < b) →
      productValuesAt (premises cs b) ts = productValues cs ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [productValuesAt, productValues, Product.valueAt, Product.value,
      factorListAt_eq cs b t.factors (h t (List.mem_cons_self ..)),
      productValuesAt_eq cs b ts fun u hu => h u (List.mem_cons_of_mem _ hu)]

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

theorem productValuesShort_eq (cs : List Formula) :
    ∀ ts, productValuesShort cs ts = productValues cs ts
  | [] => rfl
  | t :: ts => by simp only [productValuesShort, productValues, productValuesShort_eq cs ts]

/-- `productValues` with `O(1)` premise lookups. -/
def productValuesImpl (cs : List Formula) (ts : List Product) :
    Option (List (ListPoly × Bool)) :=
  if (ts.drop 4).isEmpty && refsWithin 8 ts then productValuesShort cs ts
  else productValuesAt (premises cs (indexBound (ts.flatMap (·.factors)))) ts

@[csimp] theorem productValues_eq_productValuesImpl :
    @productValues = @productValuesImpl := by
  funext cs ts
  unfold productValuesImpl
  split
  · exact (productValuesShort_eq cs ts).symm
  · exact (productValuesAt_eq cs _ ts fun t ht i hi =>
      lt_indexBound (List.mem_flatMap.mpr ⟨t, ht, hi⟩)).symm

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

/-- Check a refutation of the conjunct list `cs` of arity `n`. -/
def refute (budget : Budget) : (n : Nat) → List Formula → Refutation → Bool
  | _, cs, .leaf rule => rule.check cs
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) =>
      refute budget n (expand (cs.set i p)) left && refute budget n (expand (cs.set i q)) right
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

/-- `Kernel.refute`, running `tick` before each elimination. -/
def refuteM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    (n : Nat) → List Formula → Refutation → m Bool
  | _, cs, .leaf rule => pure (rule.check cs)
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) => do
      tick
      if ← refuteM tick budget n (expand (cs.set i p)) left then
        refuteM tick budget n (expand (cs.set i q)) right
      else pure false
    | some (.atom p .ne) => do
      tick
      if ← refuteM tick budget n (cs.set i (.atom p .lt)) left then
        refuteM tick budget n (cs.set i (.atom p .gt)) right
      else pure false
    | some (.atom p .ge) => do
      tick
      if ← refuteM tick budget n (cs.set i (.atom p .gt)) left then
        refuteM tick budget n (cs.set i (.atom p .eq)) right
      else pure false
    | some (.atom p .le) => do
      tick
      if ← refuteM tick budget n (cs.set i (.atom p .lt)) left then
        refuteM tick budget n (cs.set i (.atom p .eq)) right
      else pure false
    | _ => pure false
  | 0, _, .elim _ => pure false
  | n + 1, cs, .elim rest => do
    tick
    match ← elimQuantM tick .existsReal n (conj cs) budget with
    | .success χ => refuteM tick budget n (expand [nnf true χ]) rest
    | .declined _ => pure false
  | 0, _, .swap _ _ => pure false
  | n + 1, cs, .swap j rest =>
    if decide (j < n + 1) && cs.all (fun c => decide (c.Valid (n + 1))) then
      refuteM tick budget (n + 1) (cs.map (Formula.swapTo j n)) rest
    else pure false

theorem refuteM_id (budget : Budget) (n : Nat) (cs : List Formula) (r : Refutation) :
    Id.run (refuteM (pure ()) budget n cs r) = Kernel.refute budget n cs r := by
  induction r generalizing n cs with
  | leaf rule => rfl
  | branch i left right ihl ihr =>
    simp only [refuteM, Kernel.refute]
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
    · rfl
  | elim rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h := elimQuantM_id .existsReal n (conj cs) budget
      simp only [Kernel.elimQuant] at h
      simp only [refuteM, Kernel.refute, pure_bind, Id.run_bind, h]
      split <;> simp [ih]
  | swap j rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [refuteM, Kernel.refute]
      split <;> rename_i hb
      · simp only [hb, Bool.true_and, ih]
      · simp only [Bool.not_eq_true] at hb
        rw [hb]; rfl

/-- `Kernel.refuteSentence`, running `tick` before each elimination. -/
def refuteSentenceM {m : Type → Type} [Monad m] (tick : m Unit) (qs : List Quantifier)
    (φ : Formula) (r : Refutation) (budget : Budget := {}) : m Bool :=
  if qs.all (· == .forallReal) && decide (φ.Valid qs.length) then
    refuteM tick budget qs.length (expand [nnf false φ]) r
  else pure false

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
  let rec go : Nat → List Formula → Option Leaf
    | _, [] => none
    | i, c :: rest =>
      if c matches .ff then some (.absurd i)
      else if failsConstant c then some (.constant i)
      else go (i + 1) rest
  go 0 cs

/-- The first disjunctive conjunct. -/
def firstOr (cs : List Formula) : Option Nat :=
  cs.findIdx? fun | .or .. => true | _ => false

/-- Produce a refutation by eliminating every coordinate and then splitting
disjunctions until each closed branch is contradictory, with the remaining work.
Each step ranks and tries the coordinates as `Kernel.qe` does for one block of
existential quantifiers (`Kernel.candidates`, ties broken by the innermost current
coordinate), then the last coordinate if it was not ranked, exchanging the first
one whose elimination succeeds with the last (`swap`). Every node, an exchange
included, costs one unit of `work`, shared between the two cases of a split. Runs `tick` before each elimination. Returns `none` when every candidate
declines, a closed branch is satisfiable, or the work runs out. -/
partial def produceRefuteAuxM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget)
    (n : Nat) (cs : List Formula) (work : Nat) : m (Option (Refutation × Nat)) :=
  if work = 0 then pure none else do
  let work := work - 1
  match closedLeaf cs with
  | some r => pure (some (.leaf r, work))
  | none =>
    match n with
    | k + 1 =>
      let cands := Kernel.candidates .existsReal 0 k (List.range (k + 1)) (conj cs) budget
      -- the first candidate whose elimination succeeds, and the output
      let rec first : List Nat → m (Option (Nat × Formula))
        | [] => pure none
        | j :: js => do
          tick
          let cs := if j = k then cs else cs.map (Formula.swapTo j k)
          match ← elimQuantM tick .existsReal k (conj cs) budget with
          | .success χ => pure (some (j, χ))
          | .declined _ => first js
      match ← first (if cands.contains k then cands else cands ++ [k]) with
      | some (j, χ) =>
        -- an exchange is a second node
        if j ≠ k && work = 0 then return none
        let work := if j = k then work else work - 1
        return (← produceRefuteAuxM tick budget k (expand [nnf true χ]) work).map
          fun (r, w) => (if j = k then .elim r else .swap j (.elim r), w)
      | none => pure none
    | 0 =>
      match firstOr cs with
      | some i =>
        match cs[i]? with
        | some (.or p q) =>
          tick
          let some (l, work) ← produceRefuteAuxM tick budget 0 (expand (cs.set i p)) work
            | pure none
          let some (r, work) ← produceRefuteAuxM tick budget 0 (expand (cs.set i q)) work
            | pure none
          return some (.branch i l r, work)
        | _ => pure none
      | none => pure none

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

/-- `nestedM` in `EIO ε`. -/
@[noinline] def nestedEIO {ε : Type} (tick : EIO ε Unit) (n : Nat) (t : Kernel.Tree)
    (budget : Budget := {}) : EIO ε (ElimResult Formula) :=
  nestedM tick n t budget

/-- `nestedValM` in `EIO ε`. -/
@[noinline] def nestedValEIO {ε : Type} (tick : EIO ε Unit) (n : Nat) (t : Kernel.Tree)
    (budget : Budget := {}) : EIO ε (ElimResult (Formula × Bool)) :=
  nestedValM tick n t budget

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
