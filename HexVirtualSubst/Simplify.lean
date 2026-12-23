/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Basic
public import HexVirtualSubst.KeySeq
public import Std.Data.TreeMap.Lemmas
public import Std.Data.HashSet.Lemmas

@[expose] public section

/-!
Simplification of eliminated formulas.

Each elimination step substitutes test points into every atom, so its output
repeats the same polynomials, up to a constant factor, across many branches.
`Formula.simplify` rewrites a formula into an equivalent one in negation normal form,
apart from its biconditionals:

* every atom polynomial is normalized, divided by the gcd of its
  coefficients and given a positive leading coefficient, with the comparison
  adjusted to match;
* each comparison becomes its sign condition, the set of signs (`<0`, `=0`,
  `>0`) it allows;
* within a flattened conjunction (disjunction), atoms over the same
  polynomial merge by intersecting (uniting) their sign conditions, constants
  fold, and repeated children are dropped.

A biconditional `p ↔ q` stays one node over its simplified operands, a negation moving into
the right one (`joinIff`); an operand that is constant, as given or once simplified, folds
it. When neither operand has a biconditional and the two share an atom polynomial
(`expandable`), its conjunctive and disjunctive expansions are simplified too. So is a chain
that had a biconditional among its children before simplification, has such an `expandable`
child after it, and has no simplified child that is a chain of its own connective: each
such child is expanded the same way. The result with the fewest nodes is kept, an expansion
on a tie, since its sign conditions are visible to the enclosing chain and to equation
pivots. An
expansion copies only biconditional-free operands, so it at most doubles their size, and it
is kept only when it is no larger: sign conditions then merge across the two sides and with
the enclosing chain. A chain of biconditionals keeps every level above its lowest one, and
on the next simplification that one level is kept too, so repeated eliminations do not
expand the chain.

The recursion is structural on a fuel argument, the node count plus the two levels an
expansion adds, so the kernel reduces it directly; exhausted fuel returns the formula
unchanged.

The compiled implementation is in `HexVirtualSubst.SimplifyCompiled`. `Formula.simplify`
(`HexVirtualSubst.SimplifyTree`) reduces in the kernel through `Simplify.Tree.goImpl`, which
computes `go` and keeps a chain that may still grow as a collect state.-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- A sign condition: the signs `<0`, `=0`, `>0` a value may take. -/
structure SignSet where
  /-- Whether a negative value is allowed. -/
  neg : Bool
  /-- Whether the value zero is allowed. -/
  zero : Bool
  /-- Whether a positive value is allowed. -/
  pos : Bool
  deriving DecidableEq, Repr

namespace SignSet

/-- Both conditions. -/
def inter (s t : SignSet) : SignSet := ⟨s.neg && t.neg, s.zero && t.zero, s.pos && t.pos⟩

/-- Either condition. -/
def union (s t : SignSet) : SignSet := ⟨s.neg || t.neg, s.zero || t.zero, s.pos || t.pos⟩

/-- The complementary condition. -/
def compl (s : SignSet) : SignSet := ⟨!s.neg, !s.zero, !s.pos⟩

/-- The condition on `-x` equivalent to `s` on `x`. -/
def flip (s : SignSet) : SignSet := ⟨s.pos, s.zero, s.neg⟩

/-- The sign condition of a comparison with zero. -/
def ofCmp : Cmp → SignSet
  | .eq => ⟨false, true, false⟩
  | .ne => ⟨true, false, true⟩
  | .lt => ⟨true, false, false⟩
  | .le => ⟨true, true, false⟩
  | .gt => ⟨false, false, true⟩
  | .ge => ⟨false, true, true⟩

/-- Whether an integer satisfies the condition. -/
def test (s : SignSet) (v : Int) : Bool :=
  if v < 0 then s.neg else if v = 0 then s.zero else s.pos

/-- The atom expressing the condition on `p`; the empty and the full
condition are `false` and `true`. -/
def atom (s : SignSet) (p : ListPoly) : Formula :=
  match s.neg, s.zero, s.pos with
  | false, false, false => .ff
  | true, true, true => .tt
  | false, true, false => .atom p .eq
  | true, false, true => .atom p .ne
  | true, false, false => .atom p .lt
  | true, true, false => .atom p .le
  | false, false, true => .atom p .gt
  | false, true, true => .atom p .ge

end SignSet

namespace Simplify

/-- The gcd of the absolute values of the coefficients. -/
def content (p : ListPoly) : Nat := p.foldr (fun t g => Nat.gcd t.2.natAbs g) 0

/-- `q` with a positive leading coefficient, and whether it was negated. -/
def orient (q : ListPoly) : ListPoly × Bool :=
  match q with
  | t :: _ => if t.2 < 0 then (ListPoly.neg q, true) else (q, false)
  | [] => (q, false)

/-- The primitive representative of a normalized nonconstant polynomial and
whether it was negated: divided by its content, with a positive leading
coefficient. -/
def primitive (p : ListPoly) : ListPoly × Bool :=
  let g := content p
  orient (if g ≤ 1 then p else MvPoly.Kernel.mapCoeffs (fun c => c / (g : Int)) p)

/-- The literal for the condition `s` on the value of `p`, folded when `p`
is constant. -/
def literal (p : ListPoly) (s : SignSet) : Formula :=
  let p := MvPoly.Kernel.normalize p
  match ListPoly.constVal? p with
  | some v => if s.test v then .tt else .ff
  | none =>
    let (q, negated) := primitive p
    (if negated then s.flip else s).atom q

/-- The children of a maximal chain of one connective, read with polarity:
under `pos = false` the formula is negated, so `and` becomes `or`. `conj`
selects the connective being flattened. -/
def chain (conj : Bool) : Bool → Formula → List (Bool × Formula) → List (Bool × Formula)
  | pos, .and p q, acc =>
    if pos == conj then chain conj pos p (chain conj pos q acc) else (pos, .and p q) :: acc
  | pos, .or p q, acc =>
    if pos != conj then chain conj pos p (chain conj pos q acc) else (pos, .or p q) :: acc
  | pos, .not p, acc => chain conj (!pos) p acc
  | pos, φ, acc => (pos, φ) :: acc

/-- The total size of the children `chain` returns is at most the size of `φ` plus that of the
children in `acc`. -/
theorem chain_size (conj : Bool) : ∀ (pos : Bool) (φ : Formula) (acc : List (Bool × Formula)),
    ((chain conj pos φ acc).map fun c => sizeOf c.2).sum ≤
      sizeOf φ + (acc.map fun c => sizeOf c.2).sum
  | pos, .and p q, acc => by
    rw [chain]; split
    · have h₁ := chain_size conj pos q acc
      have h₂ := chain_size conj pos p (chain conj pos q acc)
      simp only [Kernel.Body.and.sizeOf_spec]; omega
    · simp
  | pos, .or p q, acc => by
    rw [chain]; split
    · have h₁ := chain_size conj pos q acc
      have h₂ := chain_size conj pos p (chain conj pos q acc)
      simp only [Kernel.Body.or.sizeOf_spec]; omega
    · simp
  | pos, .not p, acc => by
    have := chain_size conj (!pos) p acc
    rw [chain]; simp only [Kernel.Body.not.sizeOf_spec]; omega
  | _, .atom _ _, _ | _, .tt, _ | _, .ff, _ | _, .iff _ _, _ => by simp [chain]


/-- The children of the chains of the formulas `todo`, read with polarity, right to left,
prepended to `acc`: the pending formulas are held on a list, so compiled code runs at constant
native stack (`chainGo_cons`). -/
def chainGo (conj : Bool) : List (Bool × Formula) → List (Bool × Formula) → List (Bool × Formula)
  | [], acc => acc
  | (pos, φ@(.and p q)) :: todo, acc =>
    if pos == conj then chainGo conj ((pos, q) :: (pos, p) :: todo) acc
    else chainGo conj todo ((pos, φ) :: acc)
  | (pos, φ@(.or p q)) :: todo, acc =>
    if pos != conj then chainGo conj ((pos, q) :: (pos, p) :: todo) acc
    else chainGo conj todo ((pos, φ) :: acc)
  | (pos, .not p) :: todo, acc => chainGo conj ((!pos, p) :: todo) acc
  | x :: todo, acc => chainGo conj todo (x :: acc)
termination_by todo => (todo.map fun x => sizeOf x.2).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp
  all_goals first | omega | exact Formula.sizeOf_pos _

/-- With `(pos, φ)` pending first, `chainGo` processes the rest of `todo` with the signed children
of `φ` prepended to `acc`, flattening the connective selected by `conj` under polarity `pos`. -/
theorem chainGo_cons (conj : Bool) :
    ∀ (φ : Formula) (pos : Bool) (todo acc : List (Bool × Formula)),
      chainGo conj ((pos, φ) :: todo) acc = chainGo conj todo (chain conj pos φ acc)
  | .and p q, pos, todo, acc => by
    rw [chainGo, chain]; split
    · rw [chainGo_cons conj q, chainGo_cons conj p]
    · rfl
  | .or p q, pos, todo, acc => by
    rw [chainGo, chain]; split
    · rw [chainGo_cons conj q, chainGo_cons conj p]
    · rfl
  | .not p, pos, todo, acc => by rw [chainGo, chainGo_cons conj p, chain]
  | .atom _ _, _, _, _ | .tt, _, _, _ | .ff, _, _, _ | .iff _ _, _, _, _ => by
    simp [chainGo, chain]

/-- `chain`, recursing natively with at most `k` calls pending, tail calls not counted, and
handing the subformulas beyond that to `chainGo` (`chainCut_eq`). -/
def chainCut (conj : Bool) : Nat → Bool → @& Formula → List (Bool × Formula) → List (Bool × Formula)
  | 0, pos, φ, acc => chainGo conj [(pos, φ)] acc
  | k + 1, pos, φ@(.and p q), acc =>
    if pos == conj then chainCut conj (k + 1) pos p (chainCut conj k pos q acc)
    else (pos, φ) :: acc
  | k + 1, pos, φ@(.or p q), acc =>
    if pos != conj then chainCut conj (k + 1) pos p (chainCut conj k pos q acc)
    else (pos, φ) :: acc
  | k + 1, pos, .not p, acc => chainCut conj (k + 1) (!pos) p acc
  | _ + 1, pos, φ, acc => (pos, φ) :: acc

/-- For every cutoff `k`, `chainCut` and `chain` both traverse negations by flipping polarity and
flatten the outer conjunctions or disjunctions that match `conj` at the current polarity. They
return the remaining subformulas with their polarities in left-to-right order, followed by
`acc`. -/
theorem chainCut_eq (conj : Bool) :
    ∀ (k : Nat) (pos : Bool) (φ : Formula) (acc : List (Bool × Formula)),
      chainCut conj k pos φ acc = chain conj pos φ acc
  | 0, pos, φ, acc => by rw [chainCut, chainGo_cons, chainGo]
  | _ + 1, _, .atom _ _, _ | _ + 1, _, .tt, _ | _ + 1, _, .ff, _ | _ + 1, _, .iff _ _, _ => by
    simp [chainCut, chain]
  | k + 1, pos, .not p, acc => by rw [chainCut, chainCut_eq conj (k + 1) (!pos) p, chain]
  | k + 1, pos, .and p q, acc | k + 1, pos, .or p q, acc => by
    simp only [chainCut, chain, chainCut_eq conj k pos q, chainCut_eq conj (k + 1) pos p]

/-- `chain` at bounded native stack (`chain_eq_chainRun`). -/
@[inline] def chainRun (conj pos : Bool) (φ : Formula) (acc : List (Bool × Formula)) :
    List (Bool × Formula) :=
  chainCut conj 64 pos φ acc

/-- Both traverse negations by flipping polarity and flatten the outer conjunctions or
disjunctions that match `conj` at the current polarity. They return the remaining subformulas with
their polarities in left-to-right order, followed by `acc`. -/
@[csimp] theorem chain_eq_chainRun : @chain = @chainRun := by
  funext conj pos φ acc; exact (chainCut_eq conj 64 pos φ acc).symm

/-- The children of an already simplified formula's top chain. -/
def parts (conj : Bool) : Formula → List Formula → List Formula
  | .and p q, acc => if conj then parts conj p (parts conj q acc) else .and p q :: acc
  | .or p q, acc => if !conj then parts conj p (parts conj q acc) else .or p q :: acc
  | φ, acc => φ :: acc

/-- The children of the top chains of the formulas `todo`, right to left, prepended to `acc`,
at constant native stack (`partsGo_cons`). -/
def partsGo (conj : Bool) : List Formula → List Formula → List Formula
  | [], acc => acc
  | φ@(.and p q) :: todo, acc =>
    if conj then partsGo conj (q :: p :: todo) acc else partsGo conj todo (φ :: acc)
  | φ@(.or p q) :: todo, acc =>
    if !conj then partsGo conj (q :: p :: todo) acc else partsGo conj todo (φ :: acc)
  | φ :: todo, acc => partsGo conj todo (φ :: acc)
termination_by todo => (todo.map sizeOf).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp
  all_goals first | omega | exact Formula.sizeOf_pos _

/-- With `φ` pending first, `partsGo` processes the rest of `todo` with the flattened parts of `φ`
prepended to `acc`, flattening only the connective selected by `conj`. -/
theorem partsGo_cons (conj : Bool) : ∀ (φ : Formula) (todo acc : List Formula),
    partsGo conj (φ :: todo) acc = partsGo conj todo (parts conj φ acc)
  | .and p q, todo, acc => by
    rw [partsGo, parts]; split
    · rw [partsGo_cons conj q, partsGo_cons conj p]
    · rfl
  | .or p q, todo, acc => by
    rw [partsGo, parts]; split
    · rw [partsGo_cons conj q, partsGo_cons conj p]
    · rfl
  | .atom _ _, _, _ | .tt, _, _ | .ff, _, _ | .not _, _, _ | .iff _ _, _, _ => by
    simp [partsGo, parts]

/-- `parts`, recursing natively with at most `k` calls pending, tail calls not counted, and
handing the subformulas beyond that to `partsGo` (`partsCut_eq`). -/
def partsCut (conj : Bool) : Nat → @& Formula → List Formula → List Formula
  | 0, φ, acc => partsGo conj [φ] acc
  | k + 1, φ@(.and p q), acc =>
    if conj then partsCut conj (k + 1) p (partsCut conj k q acc) else φ :: acc
  | k + 1, φ@(.or p q), acc =>
    if !conj then partsCut conj (k + 1) p (partsCut conj k q acc) else φ :: acc
  | _ + 1, φ, acc => φ :: acc

/-- For every cutoff `k`, `partsCut` and `parts` both flatten the outermost occurrences in `φ` of
the connective selected by `conj` from left to right, taking a formula with any other root
constructor as one part. They return these parts followed by `acc`. -/
theorem partsCut_eq (conj : Bool) :
    ∀ (k : Nat) (φ : Formula) (acc : List Formula), partsCut conj k φ acc = parts conj φ acc
  | 0, φ, acc => by rw [partsCut, partsGo_cons, partsGo]
  | _ + 1, .atom _ _, _ | _ + 1, .tt, _ | _ + 1, .ff, _ | _ + 1, .not _, _
  | _ + 1, .iff _ _, _ => by
    simp [partsCut, parts]
  | k + 1, .and p q, acc | k + 1, .or p q, acc => by
    simp only [partsCut, parts, partsCut_eq conj k q, partsCut_eq conj (k + 1) p]

/-- `parts` at bounded native stack (`parts_eq_partsImpl`). -/
@[inline] def partsImpl (conj : Bool) (φ : Formula) (acc : List Formula) : List Formula :=
  partsCut conj 64 φ acc

/-- Both flatten the outermost occurrences of the connective selected by `conj` from left to
right, taking a formula with any other root constructor as one part. They return these parts
followed by `acc`. -/
@[csimp] theorem parts_eq_partsImpl : @parts = @partsImpl := by
  funext conj φ acc; exact (partsCut_eq conj 64 φ acc).symm

/-- The literal table of a chain: a binary tree of entries, each a polynomial
with its combined sign condition and the position of its first occurrence.
Built from `.leaf` by `Lits.add`, it is a search tree ordered by
`ListPoly.cmp`. -/
inductive Lits where
  | leaf
  | node (l : Lits) (i : Nat) (p : ListPoly) (s : SignSet) (r : Lits)

/-- Add the condition `s` on `p`, first seen at position `i`, combining with an
existing entry for `p`. A lookup compares `p` with the entries along one path,
so its cost is the height of the tree; the tree is not rebalanced, and in the
worst case (polynomials added in sorted order) that height is the number of
entries, as for the association list it replaces. -/
def Lits.add (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) : Lits → Lits
  | .leaf => .node .leaf i p s .leaf
  | .node l j q t r =>
    match ListPoly.cmp p q with
    | .lt => .node (l.add conj i p s) j q t r
    | .gt => .node l j q t (r.add conj i p s)
    | .eq => .node l j q (if conj then t.inter s else t.union s) r

/-- The entries, prepended to `acc`. -/
def Lits.toList : Lits → List (Nat × ListPoly × SignSet) → List (Nat × ListPoly × SignSet)
  | .leaf, acc => acc
  | .node l i p s r, acc => l.toList ((i, p, s) :: r.toList acc)

/-- Insert an entry before the first of no smaller position. -/
def insertAt (e : Nat × ListPoly × SignSet) :
    List (Nat × ListPoly × SignSet) → List (Nat × ListPoly × SignSet)
  | [] => [e]
  | f :: fs => if e.1 ≤ f.1 then e :: f :: fs else f :: insertAt e fs

/-- The entries in order of first occurrence. -/
noncomputable def byPosition : List (Nat × ListPoly × SignSet) → List (Nat × ListPoly × SignSet)
  | [] => []
  | e :: es => insertAt e (byPosition es)

/-- `insertAt e` is `insertLE` ordered by position. -/
theorem insertAt_eq_insertLE (e : Nat × ListPoly × SignSet) :
    ∀ fs, insertAt e fs = insertLE (fun a b => decide (a.1 ≤ b.1)) e fs
  | [] => rfl
  | f :: fs => by
    simp only [insertAt, insertLE, decide_eq_true_eq]
    split
    · rfl
    · rw [insertAt_eq_insertLE e fs]

/-- `byPosition` is the right fold of `insertLE` ordered by position. -/
theorem byPosition_eq_foldr :
    ∀ es : List (Nat × ListPoly × SignSet),
      byPosition es = es.foldr (insertLE fun a b => decide (a.1 ≤ b.1)) []
  | [] => rfl
  | e :: es => by rw [byPosition, insertAt_eq_insertLE, byPosition_eq_foldr es, List.foldr_cons]

/-- `byPosition` by the `O(m log m)` stable merge sort (`byPosition_eq_byPositionImpl`). -/
def byPositionImpl (es : List (Nat × ListPoly × SignSet)) : List (Nat × ListPoly × SignSet) :=
  es.mergeSort fun a b => decide (a.1 ≤ b.1)

/-- Sorting literal-table entries into position order by insertion (`byPosition`) and by stable
merge sort (`byPositionImpl`) give the same list. -/
@[csimp] theorem byPosition_eq_byPositionImpl : @byPosition = @byPositionImpl := by
  funext es
  rw [byPosition_eq_foldr, byPositionImpl, foldr_insertLE]
  · intro a b c h₁ h₂; simp only [decide_eq_true_eq] at *; omega
  · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

/-- Sort simplified children into the literal table and the other children,
dropping repeated ones. `i` is the position of the next child. -/
def collect (conj : Bool) : Nat → List Formula → Lits → List Formula → Lits × List Formula
  | _, [], lits, others => (lits, others)
  | i, .atom p c :: cs, lits, others =>
    collect conj (i + 1) cs (lits.add conj i p (SignSet.ofCmp c)) others
  | i, φ :: cs, lits, others =>
    collect conj (i + 1) cs lits (if others.any (· == φ) then others else φ :: others)

/-- `collect`, comparing children by `Formula.eqv` at bounded native stack
(`collect_eq_collectC`). -/
def collectC (conj : Bool) : Nat → List Formula → Lits → List Formula → Lits × List Formula
  | _, [], lits, others => (lits, others)
  | i, .atom p c :: cs, lits, others =>
    collectC conj (i + 1) cs (lits.add conj i p (SignSet.ofCmp c)) others
  | i, φ :: cs, lits, others =>
    collectC conj (i + 1) cs lits (if others.any (Formula.eqv · φ) then others else φ :: others)

/-- Both produce the same literal table and other-child list, prepending each non-atom child only
if it is absent from the current list. -/
@[csimp] theorem collect_eq_collectC : @collect = @collectC := by
  funext conj i cs lits others
  induction cs generalizing i lits others with
  | nil => rfl
  | cons φ cs ih => cases φ <;> simp only [collect, collectC, Formula.eqv_eq_beq, ih]

/-- Conjunction or disjunction of a list, with constant folding. -/
def join (conj : Bool) : List Formula → Formula
  | [] => if conj then .tt else .ff
  | [φ] => φ
  | φ :: φs => if conj then mkAnd φ (join conj φs) else mkOr φ (join conj φs)

/-- `join conj` is the right fold of `mkAnd` (`mkOr`) from `true` (`false`). -/
theorem join_eq_foldr (conj : Bool) (φs : List Formula) :
    join conj φs =
      φs.foldr (fun φ ψ => if conj then mkAnd φ ψ else mkOr φ ψ) (if conj then .tt else .ff) := by
  induction φs with
  | nil => rfl
  | cons φ φs ih =>
    cases φs with
    | nil => cases conj <;> cases φ <;> rfl
    | cons ψ φs => simp only [join, List.foldr_cons] at ih ⊢; rw [ih]

/-- `join`, recursing natively through the first `k` elements and folding the rest with
core's array-based `List.foldr` (`joinCut_eq`). -/
def joinCut (conj : Bool) : Nat → List Formula → Formula
  | _, [] => if conj then .tt else .ff
  | _, [φ] => φ
  | 0, φ :: ψ :: φs =>
    (φ :: ψ :: φs).foldr (fun φ ψ => if conj then mkAnd φ ψ else mkOr φ ψ)
      (if conj then .tt else .ff)
  | k + 1, φ :: ψ :: φs =>
    if conj then mkAnd φ (joinCut conj k (ψ :: φs)) else mkOr φ (joinCut conj k (ψ :: φs))

/-- For every bound `k`, `joinCut` gives the same right fold of the list by conjunction or
disjunction, with constant folding, as `join`. -/
theorem joinCut_eq (conj : Bool) : ∀ k (φs : List Formula), joinCut conj k φs = join conj φs
  | _, [] => by simp only [joinCut, join]
  | _, [_] => by simp only [joinCut, join]
  | 0, φ :: ψ :: φs => by rw [joinCut, join_eq_foldr]
  | k + 1, φ :: ψ :: φs => by rw [joinCut, joinCut_eq conj k (ψ :: φs)]; rfl

/-- `join` at bounded native stack (`join_eq_joinImpl`). -/
def joinImpl (conj : Bool) (φs : List Formula) : Formula := joinCut conj 64 φs

/-- `join` and its bounded-stack version `joinImpl` both right-fold `mkAnd` from `.tt` when `conj`
is true and `mkOr` from `.ff` otherwise, folding truth constants as they go. `joinImpl` bounds the
native stack used for the fold. -/
@[csimp] theorem join_eq_joinImpl : @join = @joinImpl := by
  funext conj φs
  exact (joinCut_eq conj 64 φs).symm

/-- Combine the simplified children of one chain through the literal table `Lits`. -/
def combineLits (conj : Bool) (cs : List Formula) : Formula :=
  let (lits, others) := collect conj 0 cs .leaf []
  join conj ((byPosition (lits.toList [])).map (fun e => e.2.2.atom e.2.1) ++ others.reverse)

/-! # The compiled literal table

`Lits` is not rebalanced, so compiled code keeps the table in a balanced search tree
(`Std.TreeMap`) instead. Both are search trees for `ListPoly.cmp` and list the same
entries in the same order (`combine_eq_combineImpl`). -/

/-- A literal-table entry: first position, polynomial, combined sign condition. -/
abbrev Entry := Nat × ListPoly × SignSet

/-- Strictly increasing in the polynomial, by `ListPoly.cmp`. -/
abbrev Lits.Sorted (l : List Entry) : Prop :=
  l.Pairwise fun a b => ListPoly.cmp a.2.1 b.2.1 = .lt

/-- `Lits.add` on the sorted list of entries. -/
def Lits.insertList (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) : List Entry → List Entry
  | [] => [(i, p, s)]
  | (j, q, t) :: rest =>
    match ListPoly.cmp p q with
    | .lt => (i, p, s) :: (j, q, t) :: rest
    | .gt => (j, q, t) :: insertList conj i p s rest
    | .eq => (j, q, if conj then t.inter s else t.union s) :: rest

/-- `t.toList acc` is the entries of `t` followed by `acc`. -/
theorem Lits.toList_acc : ∀ (t : Lits) (acc : List Entry), t.toList acc = t.toList [] ++ acc
  | .leaf, _ => rfl
  | .node l i p s r, acc => by
    rw [Lits.toList, Lits.toList, toList_acc l, toList_acc l ((i, p, s) :: r.toList []),
      toList_acc r]
    simp

/-- The entries of a node are those of its left subtree, its own entry, and those of its right
subtree. -/
theorem Lits.toList_node (l : Lits) (i : Nat) (p : ListPoly) (s : SignSet) (r : Lits) :
    (Lits.node l i p s r).toList [] = l.toList [] ++ (i, p, s) :: r.toList [] := by
  rw [Lits.toList, toList_acc l]

/-- Inserting `p` into `A ++ B`, where `p` is below every polynomial of `B`, inserts it into `A`. -/
theorem Lits.insertList_append_lt (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ (A B : List Entry), (∀ x ∈ B, ListPoly.cmp p x.2.1 = .lt) →
      insertList conj i p s (A ++ B) = insertList conj i p s A ++ B
  | [], [], _ => rfl
  | [], (j, q, t) :: B, h => by
    have hq : ListPoly.cmp p q = .lt := h _ (.head _)
    simp [insertList, hq]
  | (j, q, t) :: A, B, h => by
    cases hc : ListPoly.cmp p q <;>
      simp only [List.cons_append, insertList, hc, insertList_append_lt conj i p s A B h]

/-- Inserting `p` into `A ++ B`, where `p` is above every polynomial of `A`, inserts it into `B`. -/
theorem Lits.insertList_append_gt (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ (A B : List Entry), (∀ x ∈ A, ListPoly.cmp p x.2.1 = .gt) →
      insertList conj i p s (A ++ B) = A ++ insertList conj i p s B
  | [], _, _ => rfl
  | (j, q, t) :: A, B, h => by
    have hq : ListPoly.cmp p q = .gt := h _ (.head _)
    simp only [List.cons_append, insertList, hq,
      insertList_append_gt conj i p s A B (fun x hx => h x (.tail _ hx))]

/-- On a tree whose entries are sorted, the entries after `Lits.add` are `insertList` of its
entries. -/
theorem Lits.toList_add (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ t : Lits, Sorted (t.toList []) → (t.add conj i p s).toList [] = insertList conj i p s (t.toList [])
  | .leaf, _ => by simp [Lits.add, Lits.toList, insertList]
  | .node l j q u r, h => by
    rw [toList_node] at h
    simp only [Sorted, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hl, ⟨hq, hr⟩, hlr⟩ := h
    have below : ∀ x ∈ l.toList [], ListPoly.cmp x.2.1 q = .lt :=
      fun x hx => hlr x hx (j, q, u) (.inl rfl)
    unfold Lits.add
    split
    · rename_i hpq
      rw [toList_node, toList_node, toList_add conj i p s l hl, insertList_append_lt]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpq
      · exact Std.TransCmp.lt_trans hpq (hq x hx)
    · rename_i hpq
      have hqp : ListPoly.cmp q p = .lt := Std.OrientedCmp.gt_iff_lt.mp hpq
      rw [toList_node, toList_node, toList_add conj i p s r hr, insertList_append_gt]
      · simp only [insertList, hpq]
      · intro x hx
        exact Std.OrientedCmp.gt_iff_lt.mpr (Std.TransCmp.lt_trans (below x hx) hqp)
    · rename_i hpq
      have e := Std.LawfulEqCmp.eq_of_compare hpq
      subst e
      rw [toList_node, toList_node, insertList_append_gt]
      · simp only [insertList, Std.ReflCmp.compare_self]
      · intro x hx
        exact Std.OrientedCmp.gt_iff_lt.mpr (below x hx)

/-- Polynomials `p` and `q` with `ListPoly.cmp p q = .lt` are distinct. -/
theorem Lits.ne_of_lt {p q : ListPoly} (h : ListPoly.cmp p q = .lt) : p ≠ q := by
  rintro rfl
  rw [Std.ReflCmp.compare_self (cmp := ListPoly.cmp)] at h
  exact nomatch h

/-- The entries of `insertList` on a sorted list, given `o`, the condition the list holds for
`p` (if any). -/
theorem Lits.mem_insertList (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ (L : List Entry) (o : Option (Nat × SignSet)), Sorted L →
      (∀ v, o = some v ↔ (v.1, p, v.2) ∈ L) → ∀ e : Entry,
      e ∈ insertList conj i p s L ↔
        (e.2.1 ≠ p ∧ e ∈ L) ∨
          (e.2.1 = p ∧ (e.1, e.2.2) = match o with
            | none => (i, s)
            | some (j, t) => (j, if conj then t.inter s else t.union s))
  | [], o, _, ho, e => by
    have : o = none := by
      cases o with
      | none => rfl
      | some v => simpa using (ho v).mp rfl
    subst this
    obtain ⟨a, b, c⟩ := e
    simp only [insertList, List.mem_singleton, List.not_mem_nil, and_false, false_or, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | (j, q, t) :: rest, o, h, ho, e => by
    obtain ⟨hq, hrest⟩ := List.pairwise_cons.mp h
    obtain ⟨a, b, c⟩ := e
    cases hc : ListPoly.cmp p q
    · -- `p` is below every entry, so the list has no entry for it.
      have hkeys : ∀ x ∈ (j, q, t) :: rest, x.2.1 ≠ p := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (ne_of_lt hc).symm
        · exact (ne_of_lt (Std.TransCmp.lt_trans hc (hq x hx))).symm
      have : o = none := by
        cases o with
        | none => rfl
        | some v => exact absurd rfl (hkeys _ ((ho v).mp rfl))
      subst this
      simp only [insertList, hc, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | hx)
        · exact .inr ⟨rfl, rfl, rfl⟩
        · refine .inl ⟨hkeys (a, b, c) ?_, hx⟩
          rcases hx with ⟨rfl, rfl, rfl⟩ | hx
          · exact .head _
          · exact .tail _ hx
      · rintro (⟨_, hx⟩ | ⟨rfl, rfl, rfl⟩)
        · exact .inr hx
        · exact .inl ⟨rfl, rfl, rfl⟩
    · -- `p` is the head's polynomial.
      have e := Std.LawfulEqCmp.eq_of_compare hc
      subst e
      have hrest' : ∀ x ∈ rest, x.2.1 ≠ p := fun x hx => (ne_of_lt (hq x hx)).symm
      have : o = some (j, t) := by
        rw [ho]; exact .head _
      subst this
      simp only [insertList, Std.ReflCmp.compare_self, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | hx)
        · exact .inr ⟨rfl, rfl, rfl⟩
        · exact .inl ⟨hrest' _ hx, .inr hx⟩
      · rintro (⟨hb, ⟨rfl, rfl, rfl⟩ | hx⟩ | ⟨rfl, rfl, rfl⟩)
        · exact absurd rfl hb
        · exact .inr hx
        · exact .inl ⟨rfl, rfl, rfl⟩
    · -- `p` is above the head: the head stays, and `o` describes the rest.
      have hqp : ListPoly.cmp q p = .lt := Std.OrientedCmp.gt_iff_lt.mp hc
      have ho' : ∀ v, o = some v ↔ (v.1, p, v.2) ∈ rest := by
        intro v
        rw [ho, List.mem_cons]
        constructor
        · rintro (h | h)
          · simp only [Prod.mk.injEq] at h
            exact absurd h.2.1 (ne_of_lt hqp).symm
          · exact h
        · exact .inr
      have ih := mem_insertList conj i p s rest o hrest ho'
      simp only [insertList, hc, List.mem_cons]
      rw [ih (a, b, c)]
      constructor
      · rintro (h | h | h)
        · exact .inl ⟨by simp only [Prod.mk.injEq] at h; rw [h.2.1]; exact (ne_of_lt hqp),
            .inl h⟩
        · exact .inl ⟨h.1, .inr h.2⟩
        · exact .inr h
      · rintro (⟨hb, h | h⟩ | h)
        · exact .inl h
        · exact .inr (.inl ⟨hb, h⟩)
        · exact .inr (.inr h)

/-- Each entry of `insertList` has the new polynomial or one of the list's. -/
theorem Lits.key_insertList (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ (L : List Entry) (x : Entry), x ∈ insertList conj i p s L → x.2.1 = p ∨ ∃ y ∈ L, y.2.1 = x.2.1
  | [], x, hx => by
    simp only [insertList, List.mem_singleton] at hx
    subst hx
    exact .inl rfl
  | (j, q, t) :: rest, x, hx => by
    cases hc : ListPoly.cmp p q <;> simp only [insertList, hc, List.mem_cons] at hx
    · rcases hx with rfl | hx
      · exact .inl rfl
      · exact .inr ⟨x, List.mem_cons.mpr hx, rfl⟩
    · rcases hx with rfl | hx
      · exact .inr ⟨(j, q, t), .head _, rfl⟩
      · exact .inr ⟨x, .tail _ hx, rfl⟩
    · rcases hx with rfl | hx
      · exact .inr ⟨_, .head _, rfl⟩
      · rcases key_insertList conj i p s rest x hx with h | ⟨y, hy, h⟩
        · exact .inl h
        · exact .inr ⟨y, .tail _ hy, h⟩

/-- `insertList` of a list sorted by polynomial is sorted by polynomial. -/
theorem Lits.sorted_insertList (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ L : List Entry, Sorted L → Sorted (insertList conj i p s L)
  | [], _ => by simp [insertList]
  | (j, q, t) :: rest, h => by
    obtain ⟨hq, hrest⟩ := List.pairwise_cons.mp h
    cases hc : ListPoly.cmp p q
    · simp only [insertList, hc, Sorted, List.pairwise_cons, List.mem_cons]
      refine ⟨fun x hx => ?_, hq, hrest⟩
      rcases hx with rfl | hx
      · exact hc
      · exact Std.TransCmp.lt_trans hc (hq x hx)
    · simp only [insertList, hc, Sorted, List.pairwise_cons]
      exact ⟨hq, hrest⟩
    · have hqp : ListPoly.cmp q p = .lt := Std.OrientedCmp.gt_iff_lt.mp hc
      simp only [insertList, hc, Sorted, List.pairwise_cons]
      refine ⟨fun x hx => ?_, sorted_insertList conj i p s rest hrest⟩
      rcases key_insertList conj i p s rest x hx with h | ⟨y, hy, h⟩
      · rw [h]; exact hqp
      · rw [← h]; exact hq y hy

/-- The literal table of compiled code. -/
abbrev Table := Std.TreeMap ListPoly (Nat × SignSet) ListPoly.cmp

/-- The table's entries in `Lits.toList` form. -/
def Table.entries (m : Table) : List Entry := m.toList.map fun x => (x.2.1, x.1, x.2.2)

/-- `Lits.add` on the table. -/
def Table.add (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) (m : Table) : Table :=
  m.alter p fun
    | none => some (i, s)
    | some (j, t) => some (j, if conj then t.inter s else t.union s)

/-- `e` is an entry of `m` iff `m` maps its polynomial to its position and condition. -/
theorem Table.mem_entries (m : Table) (e : Entry) :
    e ∈ m.entries ↔ m[e.2.1]? = some (e.1, e.2.2) := by
  obtain ⟨a, b, c⟩ := e
  rw [← Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  simp only [entries, List.mem_map]
  constructor
  · rintro ⟨⟨x, y, z⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h
  · intro h
    exact ⟨_, h, rfl⟩

/-- The entries of a table are sorted by polynomial. -/
theorem Table.sorted_entries (m : Table) : Lits.Sorted m.entries := by
  simp only [entries, Lits.Sorted, List.pairwise_map]
  exact Std.TreeMap.ordered_keys_toList

/-- The empty table has no entries. -/
theorem Table.entries_empty : (∅ : Table).entries = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  rw [Table.mem_entries, Std.TreeMap.getElem?_emptyc] at he
  exact nomatch he

/-- The entries after `Table.add` are `insertList` of the entries. -/
theorem Table.entries_add (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) (m : Table) :
    (m.add conj i p s).entries = Lits.insertList conj i p s m.entries := by
  apply ListPoly.eq_of_pairwise (r := fun a b : Entry => ListPoly.cmp a.2.1 b.2.1 = .lt)
    (fun a b => ListPoly.cmp_asymm _ _) (sorted_entries _)
    (Lits.sorted_insertList _ _ _ _ _ (sorted_entries m))
  intro e
  rw [Lits.mem_insertList conj i p s m.entries m[p]? (sorted_entries m)
    (fun v => (mem_entries m (v.1, p, v.2)).symm)]
  obtain ⟨a, b, c⟩ := e
  simp only [mem_entries, Table.add, Std.TreeMap.getElem?_alter]
  by_cases hk : b = p
  · subst hk
    simp only [Std.ReflCmp.compare_self, ite_true, ne_eq, not_true_eq_false, false_and,
      true_and, false_or]
    cases m[b]? with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂.symm⟩
    | some v =>
      obtain ⟨j, t⟩ := v
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂.symm⟩
  · have hc : ¬ ListPoly.cmp p b = .eq := fun h => hk (Std.LawfulEqCmp.eq_of_compare h).symm
    simp only [hc, ite_false, ne_eq, hk, not_false_eq_true, true_and, false_and, or_false]

/-- A structural hash of a formula, for the set of children already seen. -/
def hashFormula : Formula → UInt64
  | .atom p c => mixHash (hash p) (match c with
      | .eq => 1 | .ne => 2 | .lt => 3 | .le => 4 | .gt => 5 | .ge => 6)
  | .tt => 7
  | .ff => 11
  | .not p => mixHash 13 (hashFormula p)
  | .and p q => mixHash 17 (mixHash (hashFormula p) (hashFormula q))
  | .or p q => mixHash 19 (mixHash (hashFormula p) (hashFormula q))
  | .iff p q => mixHash 23 (mixHash (hashFormula p) (hashFormula q))

/-- The hash of an atom in `hashFormula`. -/
def hashAtom (p : ListPoly) (c : Cmp) : UInt64 :=
  mixHash (hash p) (match c with
    | .eq => 1 | .ne => 2 | .lt => 3 | .le => 4 | .gt => 5 | .ge => 6)

/-- `hashFormula` is `Formula.rebuild` with the hash of each constructor. -/
theorem hashFormula_eq_rebuild (φ : Formula) :
    hashFormula φ = Formula.rebuild hashAtom 7 11 (mixHash 13 ·)
      (fun a b => mixHash 17 (mixHash a b)) (fun a b => mixHash 19 (mixHash a b))
      (fun a b => mixHash 23 (mixHash a b)) φ := by
  induction φ <;> simp only [hashFormula, Formula.rebuild, hashAtom, *]

/-- `hashFormula`, recursing natively to depth `k` and rebuilding the subformulas below it with
`Formula.rebuildGo` (`hashCut_eq`). -/
def hashCut : Nat → @& Formula → UInt64
  | 0, φ =>
    Formula.rebuildGo hashAtom 7 11 (mixHash 13 ·) (fun a b => mixHash 17 (mixHash a b))
      (fun a b => mixHash 19 (mixHash a b)) (fun a b => mixHash 23 (mixHash a b)) 7 [.visit φ] []
  | _ + 1, .atom p c => hashAtom p c
  | _ + 1, .tt => 7
  | _ + 1, .ff => 11
  | k + 1, .not p => mixHash 13 (hashCut k p)
  | k + 1, .and p q => mixHash 17 (mixHash (hashCut k p) (hashCut k q))
  | k + 1, .or p q => mixHash 19 (mixHash (hashCut k p) (hashCut k q))
  | k + 1, .iff p q => mixHash 23 (mixHash (hashCut k p) (hashCut k q))

/-- For every depth `k`, `hashCut` gives the same constructor-based structural hash as
`hashFormula`. -/
theorem hashCut_eq : ∀ (k : Nat) (φ : Formula), hashCut k φ = hashFormula φ
  | 0, φ => by rw [hashCut, Formula.rebuildGo_single, hashFormula_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => by simp only [hashCut, hashFormula, hashAtom]
  | k + 1, .not p => by simp only [hashCut, hashFormula, hashCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [hashCut, hashFormula, hashCut_eq k p, hashCut_eq k q]

/-- `hashFormula` at bounded native stack (`hashFormula_eq_hashFormulaImpl`). -/
@[inline] def hashFormulaImpl (φ : Formula) : UInt64 := hashCut 64 φ

/-- `hashFormula` and its bounded-stack version `hashFormulaImpl` give the same
constructor-based structural hash. -/
@[csimp] theorem hashFormula_eq_hashFormulaImpl : @hashFormula = @hashFormulaImpl := by
  funext φ; exact (hashCut_eq 64 φ).symm

/-- A chain child compared by `Formula.eqv`, at bounded native stack, and hashed by
`hashFormula`. -/
structure Child where
  /-- The formula carried by this child key. -/
  f : Formula

instance : BEq Child := ⟨fun a b => Formula.eqv a.f b.f⟩

/-- Comparing children by `Formula.eqv` is equality. -/
instance : LawfulBEq Child where
  rfl {a} := Formula.eqv_iff.mpr rfl
  eq_of_beq {a b} h := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    exact congrArg Child.mk (Formula.eqv_iff.mp h)

instance : Hashable Child := ⟨fun a => hashFormula a.f⟩

/-- `collect` on the compiled table. The children kept so far are also held in the
hash set `seen`, so testing a child for a repeat costs one lookup rather than a scan. -/
def collectImpl (conj : Bool) :
    Nat → List Formula → Table → List Formula → Std.HashSet Child → Table × List Formula
  | _, [], m, others, _ => (m, others)
  | i, .atom p c :: cs, m, others, seen =>
    collectImpl conj (i + 1) cs (m.add conj i p (SignSet.ofCmp c)) others seen
  | i, φ :: cs, m, others, seen =>
    if seen.contains ⟨φ⟩ then collectImpl conj (i + 1) cs m others seen
    else collectImpl conj (i + 1) cs m (φ :: others) (seen.insert ⟨φ⟩)

/-- From a tree with sorted entries equal to those of the table, and a hash set holding exactly the
kept children, `collect` and `collectImpl` give the same literal entries and the same other
children. -/
theorem collect_eq_collectImpl (conj : Bool) (cs : List Formula) :
    ∀ (i : Nat) (t : Lits) (m : Table) (others : List Formula) (seen : Std.HashSet Child),
      Lits.Sorted (t.toList []) → t.toList [] = m.entries →
        (∀ ψ, seen.contains ⟨ψ⟩ = others.any (· == ψ)) →
        (collect conj i cs t others).1.toList [] =
            (collectImpl conj i cs m others seen).1.entries ∧
          (collect conj i cs t others).2 = (collectImpl conj i cs m others seen).2 := by
  induction cs with
  | nil => intro i t m others _ _ h _; exact ⟨h, rfl⟩
  | cons φ cs ih =>
    intro i t m others seen hs h hseen
    cases φ with
    | atom p c =>
      simp only [collect, collectImpl]
      apply ih _ _ _ _ _ _ _ hseen
      · rw [Lits.toList_add _ _ _ _ t hs]; exact Lits.sorted_insertList _ _ _ _ _ hs
      · rw [Lits.toList_add _ _ _ _ t hs, Table.entries_add, h]
    | tt | ff | not _ | and _ _ | or _ _ | iff _ _ =>
      simp only [collect, collectImpl, hseen]
      split
      · exact ih _ _ _ _ _ hs h hseen
      · refine ih _ _ _ _ _ hs h fun ψ => ?_
        rw [Std.HashSet.contains_insert, hseen, List.any_cons]
        exact congrArg (· || _) (Formula.eqv_eq_beq _ _)

/-! # The kernel literal table by sorting

`Lits` is not rebalanced, and `byPosition` is an insertion sort, so on long chains the
kernel instead sorts the literals by polynomial, merges each run of equal polynomials in
order, and sorts the merged entries back by position (`combineSort_eq`). It deduplicates
the other children the same way: sorted by formula and then position, the first of each
run of equal formulas kept, and the kept children sorted back by position
(`othersSort_eq`). -/

/-- Literal-table entries compared by polynomial and then by position. -/
def entryCmp : Entry → Entry → Ordering :=
  compareLex (fun a b => ListPoly.cmp a.2.1 b.2.1) (fun a b => compare a.1 b.1)

/-- The atom children of a chain with their positions, counted from `i`, and their sign
conditions. -/
def atomsOf : Nat → List Formula → List Entry
  | _, [] => []
  | i, .atom p c :: cs => (i, p, SignSet.ofCmp c) :: atomsOf (i + 1) cs
  | i, _ :: cs => atomsOf (i + 1) cs

/-- The other children of a chain, without repeats, added to `others` as `collect` does. -/
def othersOf : List Formula → List Formula → List Formula
  | [], others => others
  | .atom _ _ :: cs, others => othersOf cs others
  | φ :: cs, others => othersOf cs (if others.any (· == φ) then others else φ :: others)

/-- Merge the run of entries with the polynomial of `e` that starts the list into `e`,
combining sign conditions in order as `Lits.add` does, then the following runs. -/
def runsFrom (conj : Bool) (e : Entry) : List Entry → List Entry
  | [] => [e]
  | f :: fs =>
    if ListPoly.cmp e.2.1 f.2.1 = .eq then
      runsFrom conj (e.1, e.2.1, if conj then e.2.2.inter f.2.2 else e.2.2.union f.2.2) fs
    else e :: runsFrom conj f fs

/-- Merge each run of entries with equal polynomials into its first entry. -/
def runs (conj : Bool) : List Entry → List Entry
  | [] => []
  | e :: es => runsFrom conj e es

/-- The non-atom children of a chain with their positions, counted from `i`. -/
def tagOthers : Nat → List Formula → List (Nat × Formula)
  | _, [] => []
  | i, .atom _ _ :: cs => tagOthers (i + 1) cs
  | i, φ :: cs => (i, φ) :: tagOthers (i + 1) cs

/-- Tagged children compared by formula and then by position. -/
def tagCmp : Nat × Formula → Nat × Formula → Ordering :=
  compareLex (fun a b => Formula.cmp a.2 b.2) (fun a b => compare a.1 b.1)

/-- Keep the first entry of each run of equal formulas, starting from the run of `e`. -/
def firstsFrom (e : Nat × Formula) : List (Nat × Formula) → List (Nat × Formula)
  | [] => [e]
  | f :: fs => if Formula.cmp e.2 f.2 = .eq then firstsFrom e fs else e :: firstsFrom f fs

/-- The first entry of each run of equal formulas. -/
def firsts : List (Nat × Formula) → List (Nat × Formula)
  | [] => []
  | e :: es => firstsFrom e es

/-- `(othersOf cs []).reverse` by sorting (`othersSort_eq`): the other children sorted by
formula and then position, the first of each run of equal formulas kept, and the kept
children sorted back by position: `O(k log k)` calls of `Formula.cmp` for `k` non-atom
children, each linear in the size of the smaller formula, counting the bit lengths of its
exponents and coefficients. -/
def othersSort (cs : List Formula) : List Formula :=
  (Hex.List.sort (firsts (Hex.List.sort (tagOthers 0 cs) fun a b => (tagCmp a b).isLE))
    fun a b => decide (a.1 ≤ b.1)).map (·.2)

/-- `combineLits` by sorting (`combineSort_eq`): the atom entries sorted by polynomial and
then position, each run of equal polynomials merged into its first entry, and the merged
entries sorted back by position. The other children are deduplicated the same way
(`othersSort`). The passes make `O(m log m)` polynomial comparisons for `m` atoms and
`O(k log k)` formula comparisons for `k` other children. -/
def combineSort (conj : Bool) (cs : List Formula) : Formula :=
  let es := runs conj (Hex.List.sort (atomsOf 0 cs) fun a b => (entryCmp a b).isLE)
  join conj ((Hex.List.sort es fun a b => decide (a.1 ≤ b.1)).map (fun e => e.2.2.atom e.2.1) ++
    othersSort cs)

/-- Combine the simplified children of one chain. This is the kernel-reduced form:
`combineLits` on chains of at most 32 children and `combineSort` on longer ones
(`combine_eq_combineLits`). Compiled code runs `combineImpl` (`combine_eq_combineImpl`).
The length test is a `match` rather than an `if`: under the elaborator's `decide`, the `if`
deepens the recursion at every nested chain enough to exceed the default depth. -/
noncomputable def combine (conj : Bool) (cs : List Formula) : Formula :=
  match cs.drop 32 with
  | [] => combineLits conj cs
  | _ :: _ => combineSort conj cs

namespace CombineSort

/-- `entryCmp` is a transitive comparison. -/
instance : Std.TransCmp entryCmp :=
  letI : Std.TransCmp (fun a b : Entry => ListPoly.cmp a.2.1 b.2.1) :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := ListPoly.cmp) (a := a.2.1)
        (b := b.2.1)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans (cmp := ListPoly.cmp)
        (a := a.2.1) (b := b.2.1) (c := c.2.1) }
  letI : Std.TransCmp (fun a b : Entry => compare a.1 b.1) :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
        (a := a.1) (b := b.1)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans
        (cmp := (compare : Nat → Nat → Ordering)) (a := a.1) (b := b.1) (c := c.1) }
  inferInstanceAs (Std.TransCmp (compareLex _ _))

/-- If `a` is at most `b` by `entryCmp`, the polynomial of `a` is at most that of `b`. -/
theorem cmp_isLE {a b : Entry} (h : (entryCmp a b).isLE) : (ListPoly.cmp a.2.1 b.2.1).isLE :=
  (Ordering.isLE_then_iff_and.mp h).1

/-- If `a` is at most `b` by `entryCmp` and they have the same polynomial, `a.1 ≤ b.1`. -/
theorem fst_le {a b : Entry} (h : (entryCmp a b).isLE) (e : a.2.1 = b.2.1) : a.1 ≤ b.1 := by
  have h' : (compare a.1 b.1).isLE := by
    simp only [entryCmp, compareLex, e, Std.ReflCmp.compare_self (cmp := ListPoly.cmp)] at h
    exact h
  revert h'
  cases hc : compare a.1 b.1
  · intro; exact Nat.le_of_lt (Nat.compare_eq_lt.mp hc)
  · intro; exact Nat.le_of_eq (Nat.compare_eq_eq.mp hc)
  · intro h; exact absurd h (by decide)

/-- Elements of a list along which `f` strictly increases with the same value of `f` are equal. -/
theorem eq_of_pairwise_lt {α : Type} {f : α → Nat} :
    ∀ {l : List α}, l.Pairwise (fun a b => f a < f b) → ∀ {x y : α}, x ∈ l → y ∈ l →
      f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · subst h1; have := h.1 y h2; omega
    · subst h2; have := h.1 x h1; omega
    · exact eq_of_pairwise_lt h.2 h1 h2 e

/-- Every position in `atomsOf i cs` is at least `i`. -/
theorem le_of_mem_atomsOf : ∀ (i : Nat) (cs : List Formula) (e : Entry), e ∈ atomsOf i cs → i ≤ e.1
  | _, [], _, h => nomatch h
  | i, .atom p c :: cs, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · have := le_of_mem_atomsOf (i + 1) cs e h; omega
  | i, .tt :: cs, e, h | i, .ff :: cs, e, h | i, .not _ :: cs, e, h | i, .and _ _ :: cs, e, h
  | i, .or _ _ :: cs, e, h | i, .iff _ _ :: cs, e, h => by
    have := le_of_mem_atomsOf (i + 1) cs e h; omega

/-- The positions along `atomsOf i cs` are strictly increasing. -/
theorem pairwise_atomsOf : ∀ (i : Nat) (cs : List Formula),
    (atomsOf i cs).Pairwise (fun a b => a.1 < b.1)
  | _, [] => .nil
  | i, .atom _ _ :: cs => List.pairwise_cons.mpr
      ⟨fun e he => le_of_mem_atomsOf (i + 1) cs e he, pairwise_atomsOf (i + 1) cs⟩
  | i, .tt :: cs | i, .ff :: cs | i, .not _ :: cs | i, .and _ _ :: cs | i, .or _ _ :: cs
  | i, .iff _ _ :: cs => pairwise_atomsOf (i + 1) cs

/-- One literal of the table. -/
abbrev ins (conj : Bool) (L : List Entry) (e : Entry) : List Entry :=
  Lits.insertList conj e.1 e.2.1 e.2.2 L

/-- From a tree with sorted entries, `collect` gives its entries with the atoms of `cs` inserted in
order by `insertList`, and the other children `othersOf cs others`. -/
theorem collect_eq (conj : Bool) :
    ∀ (cs : List Formula) (i : Nat) (t : Lits) (others : List Formula),
    Lits.Sorted (t.toList []) →
      (collect conj i cs t others).1.toList [] = (atomsOf i cs).foldl (ins conj) (t.toList []) ∧
        (collect conj i cs t others).2 = othersOf cs others
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | .atom p c :: cs, i, t, others, h => by
    simp only [collect, atomsOf, othersOf, List.foldl_cons]
    have := collect_eq conj cs (i + 1) (t.add conj i p (SignSet.ofCmp c)) others
      (by rw [Lits.toList_add conj i p _ t h]; exact Lits.sorted_insertList _ _ _ _ _ h)
    rw [Lits.toList_add conj i p _ t h] at this
    exact this
  | .tt :: cs, i, t, others, h | .ff :: cs, i, t, others, h | .not _ :: cs, i, t, others, h
  | .and _ _ :: cs, i, t, others, h | .or _ _ :: cs, i, t, others, h
  | .iff _ _ :: cs, i, t, others, h => by
    simp only [collect, atomsOf, othersOf]
    exact collect_eq conj cs (i + 1) t _ h

/-- The entry for `q` starting from `o`, updated by the literal `e`. -/
def info (conj : Bool) (q : ListPoly) (o : Option (Nat × SignSet)) (e : Entry) :
    Option (Nat × SignSet) :=
  if e.2.1 = q then
    some (match o with
      | none => (e.1, e.2.2)
      | some (j, t) => (j, if conj then t.inter e.2.2 else t.union e.2.2))
  else o

/-- If `O` gives exactly the optional entries of the sorted list `L`, inserting `l` in order
preserves sortedness, and the resulting optional entry at `q` is the fold of `info conj q` over `l`
from `O q`. -/
theorem mem_foldl (conj : Bool) : ∀ (l : List Entry) (L : List Entry)
    (O : ListPoly → Option (Nat × SignSet)), Lits.Sorted L →
      (∀ q v, O q = some v ↔ (v.1, q, v.2) ∈ L) →
      Lits.Sorted (l.foldl (ins conj) L) ∧
        ∀ q v, l.foldl (info conj q) (O q) = some v ↔ (v.1, q, v.2) ∈ l.foldl (ins conj) L
  | [], _, _, h, hO => ⟨h, hO⟩
  | e :: l, L, O, h, hO => by
    simp only [List.foldl_cons]
    refine mem_foldl conj l _ (fun q => info conj q (O q) e)
      (Lits.sorted_insertList _ _ _ _ _ h) ?_
    rintro q ⟨a, b⟩
    dsimp only
    rw [ins, Lits.mem_insertList conj e.1 e.2.1 e.2.2 L (O e.2.1) h
      (fun v => hO e.2.1 v) (a, q, b)]
    by_cases hq : e.2.1 = q
    · subst hq
      rw [info.eq_def, ite_eq_left rfl]
      simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or, Option.some.injEq]
      cases O e.2.1 with
      | none =>
        simp only [Prod.mk.injEq]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂.symm⟩
      | some v =>
        obtain ⟨j, t⟩ := v
        simp only [Prod.mk.injEq]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂.symm⟩
    · have hq' : q ≠ e.2.1 := fun h => hq h.symm
      simp only [info.eq_def, hq, ite_false, ne_eq, hq', not_false_eq_true, true_and, false_and,
        or_false]
      exact hO q (a, b)

/-- Folding `info conj q` over a list is folding it over the entries with the polynomial `q`. -/
theorem foldl_filter (conj : Bool) (q : ListPoly) : ∀ (l : List Entry) (o : Option (Nat × SignSet)),
    l.foldl (info conj q) o = (l.filter fun e => decide (e.2.1 = q)).foldl (info conj q) o
  | [], _ => rfl
  | e :: l, o => by
    by_cases h : e.2.1 = q
    · simp only [List.foldl_cons, List.filter_cons, h, decide_true, ite_true]
      exact foldl_filter conj q l _
    · simp only [List.foldl_cons, List.filter_cons, h, decide_false, Bool.false_eq_true,
        ite_false]
      rw [show info conj q o e = o by simp [info.eq_def, h]]
      exact foldl_filter conj q l o

/-- `A ++ [x]` is sorted by polynomial iff `A` is and every polynomial of `A` is below that of `x`.
-/
theorem sorted_snoc {A : List Entry} {x : Entry} :
    Lits.Sorted (A ++ [x]) ↔ Lits.Sorted A ∧ ∀ y ∈ A, ListPoly.cmp y.2.1 x.2.1 = .lt := by
  simp [Lits.Sorted, List.pairwise_append]

/-- Inserting a literal with the polynomial of `x` into `[x]` combines their conditions at the
position of `x`. -/
theorem insertList_eq {conj : Bool} {e x : Entry} (h : ListPoly.cmp e.2.1 x.2.1 = .eq) :
    Lits.insertList conj e.1 e.2.1 e.2.2 [x] =
      [(x.1, x.2.1, if conj then x.2.2.inter e.2.2 else x.2.2.union e.2.2)] := by
  obtain ⟨j, q, t⟩ := x
  dsimp only at h ⊢
  simp [Lits.insertList, h]

/-- Inserting a literal with a polynomial above that of `x` into `[x]` appends it. -/
theorem insertList_gt {conj : Bool} {e x : Entry} (h : ListPoly.cmp e.2.1 x.2.1 = .gt) :
    Lits.insertList conj e.1 e.2.1 e.2.2 [x] = [x, e] := by
  obtain ⟨j, q, t⟩ := x
  dsimp only at h ⊢
  simp [Lits.insertList, h]

/-- On a list ordered by polynomial, inserting the literals in order is merging runs. -/
theorem foldl_sorted (conj : Bool) : ∀ (fs A : List Entry) (x : Entry), Lits.Sorted (A ++ [x]) →
    (∀ f ∈ fs, (ListPoly.cmp x.2.1 f.2.1).isLE) →
    fs.Pairwise (fun a b => (ListPoly.cmp a.2.1 b.2.1).isLE) →
    fs.foldl (ins conj) (A ++ [x]) = A ++ runsFrom conj x fs
  | [], _, _, _, _, _ => rfl
  | f :: fs, A, x, hs, hx, hfs => by
    obtain ⟨hf, hfs⟩ := List.pairwise_cons.mp hfs
    have hxf := hx f (.head _)
    obtain ⟨hA, hAx⟩ := sorted_snoc.mp hs
    have hAf : ∀ y ∈ A, ListPoly.cmp f.2.1 y.2.1 = .gt := fun y hy =>
      Std.OrientedCmp.gt_iff_lt.mpr (Std.TransCmp.lt_of_lt_of_isLE (hAx y hy) hxf)
    rw [List.foldl_cons, ins, Lits.insertList_append_gt conj _ _ _ A [x] hAf, runsFrom]
    split
    · rename_i he
      have e := Std.LawfulEqCmp.eq_of_compare he
      have hfx : ListPoly.cmp f.2.1 x.2.1 = .eq := by rw [e]; exact Std.ReflCmp.compare_self
      rw [insertList_eq hfx]
      exact foldl_sorted conj fs A _ (sorted_snoc.mpr ⟨hA, hAx⟩)
        (fun f' hf' => hx f' (.tail _ hf')) hfs
    · rename_i he
      have hlt : ListPoly.cmp x.2.1 f.2.1 = .lt := by
        revert hxf he; cases ListPoly.cmp x.2.1 f.2.1 <;> decide
      have hfx : ListPoly.cmp f.2.1 x.2.1 = .gt := Std.OrientedCmp.gt_iff_lt.mpr hlt
      have hs' : Lits.Sorted ((A ++ [x]) ++ [f]) := by
        refine sorted_snoc.mpr ⟨hs, fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact Std.TransCmp.lt_trans (hAx y hy) hlt
        · rw [List.mem_singleton.mp hy]; exact hlt
      rw [insertList_gt hfx, show A ++ [x, f] = (A ++ [x]) ++ [f] by simp,
        foldl_sorted conj fs (A ++ [x]) f hs' (fun f' hf' => hf f' hf') hfs]
      simp

/-- Inserting the literals of a list ordered by polynomial one at a time into the empty list merges
its runs. -/
theorem foldl_eq_runs (conj : Bool) : ∀ s : List Entry,
    s.Pairwise (fun a b => (ListPoly.cmp a.2.1 b.2.1).isLE) → s.foldl (ins conj) [] = runs conj s
  | [], _ => rfl
  | e :: es, h => by
    obtain ⟨he, hes⟩ := List.pairwise_cons.mp h
    rw [List.foldl_cons, runs]
    show es.foldl (ins conj) ([] ++ [e]) = [] ++ runsFrom conj e es
    exact foldl_sorted conj es [] e (by simp [Lits.Sorted]) he hes

end CombineSort

namespace OthersSort

/-- `othersOf` on position-tagged children. -/
def othersTag : List (Nat × Formula) → List (Nat × Formula) → List (Nat × Formula)
  | [], acc => acc
  | x :: xs, acc => othersTag xs (if acc.any (·.2 == x.2) then acc else x :: acc)

/-- The formulas of `othersTag` on the non-atom children of `cs` with their positions are `othersOf
cs` of the formulas of `acc`. -/
theorem map_othersTag : ∀ (cs : List Formula) (i : Nat) (acc : List (Nat × Formula)),
    (othersTag (tagOthers i cs) acc).map Prod.snd = othersOf cs (acc.map Prod.snd)
  | [], _, _ => rfl
  | .atom _ _ :: cs, i, acc => by
    simp only [tagOthers, othersOf]; exact map_othersTag cs (i + 1) acc
  | .tt :: cs, i, acc | .ff :: cs, i, acc | .not _ :: cs, i, acc | .and _ _ :: cs, i, acc
  | .or _ _ :: cs, i, acc | .iff _ _ :: cs, i, acc => by
    simp only [tagOthers, othersOf, othersTag, List.any_map, Function.comp_def]
    rw [map_othersTag cs (i + 1)]
    split <;> rfl

/-- Every position in `tagOthers i cs` is at least `i`. -/
theorem le_of_mem_tagOthers : ∀ (i : Nat) (cs : List Formula) (e : Nat × Formula),
    e ∈ tagOthers i cs → i ≤ e.1
  | _, [], _, h => nomatch h
  | i, .atom _ _ :: cs, e, h => by
    have := le_of_mem_tagOthers (i + 1) cs e h; omega
  | i, .tt :: cs, e, h | i, .ff :: cs, e, h | i, .not _ :: cs, e, h | i, .and _ _ :: cs, e, h
  | i, .or _ _ :: cs, e, h | i, .iff _ _ :: cs, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · have := le_of_mem_tagOthers (i + 1) cs e h; omega

/-- The positions along `tagOthers i cs` are strictly increasing. -/
theorem pairwise_tagOthers : ∀ (i : Nat) (cs : List Formula),
    (tagOthers i cs).Pairwise (fun a b => a.1 < b.1)
  | _, [] => .nil
  | i, .atom _ _ :: cs => pairwise_tagOthers (i + 1) cs
  | i, .tt :: cs | i, .ff :: cs | i, .not _ :: cs | i, .and _ _ :: cs | i, .or _ _ :: cs
  | i, .iff _ _ :: cs =>
    List.pairwise_cons.mpr
      ⟨fun e he => le_of_mem_tagOthers (i + 1) cs e he, pairwise_tagOthers (i + 1) cs⟩

/-- An entry of `T` of least position among those with its formula. -/
def IsFirst (T : List (Nat × Formula)) (x : Nat × Formula) : Prop :=
  x ∈ T ∧ ∀ y ∈ T, y.2 = x.2 → x.1 ≤ y.1

/-- If `T` and `acc.reverse` are strictly increasing by position and every position in `acc`
precedes `T`, then the reversed result is strictly increasing and contains exactly the entries of
`acc` and the earliest entry of `T` for each formula absent from `acc`. -/
theorem othersTag_spec : ∀ (T acc : List (Nat × Formula)), T.Pairwise (fun a b => a.1 < b.1) →
    (∀ a ∈ acc, ∀ t ∈ T, a.1 < t.1) → acc.reverse.Pairwise (fun a b => a.1 < b.1) →
    (othersTag T acc).reverse.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ x, x ∈ othersTag T acc ↔
        x ∈ acc ∨ (IsFirst T x ∧ ∀ a ∈ acc, a.2 ≠ x.2)
  | [], acc, _, _, hacc => ⟨hacc, fun x => by simp [othersTag, IsFirst]⟩
  | x :: xs, acc, hT, hlt, hacc => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hT
    simp only [othersTag]
    split
    · rename_i hany
      obtain ⟨a, ha, hax⟩ := List.any_eq_true.mp hany
      have hax : a.2 = x.2 := beq_iff_eq.mp hax
      obtain ⟨h₁, h₂⟩ := othersTag_spec xs acc hxs (fun a ha t ht => hlt a ha t (.tail _ ht)) hacc
      refine ⟨h₁, fun z => ?_⟩
      rw [h₂]
      constructor
      · rintro (h | ⟨⟨hz, hzf⟩, hzacc⟩)
        · exact .inl h
        · refine .inr ⟨⟨.tail _ hz, fun y hy hyz => ?_⟩, hzacc⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd (hax.trans hyz) (hzacc a ha)
          · exact hzf y hy hyz
      · rintro (h | ⟨⟨hz, hzf⟩, hzacc⟩)
        · exact .inl h
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact absurd hax (hzacc a ha)
          · exact .inr ⟨⟨hz, fun y hy => hzf y (.tail _ hy)⟩, hzacc⟩
    · rename_i hany
      have hnot : ∀ a ∈ acc, a.2 ≠ x.2 := fun a ha e =>
        hany (List.any_eq_true.mpr ⟨a, ha, beq_iff_eq.mpr e⟩)
      obtain ⟨h₁, h₂⟩ := othersTag_spec xs (x :: acc) hxs
        (fun a ha t ht => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hx t ht
          · exact hlt a ha t (.tail _ ht))
        (by
          rw [List.reverse_cons, List.pairwise_append]
          refine ⟨hacc, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          exact hlt a (List.mem_reverse.mp ha) x (.head _))
      refine ⟨h₁, fun z => ?_⟩
      rw [h₂]
      constructor
      · rintro (h | ⟨⟨hz, hzf⟩, hzacc⟩)
        · rcases List.mem_cons.mp h with rfl | h
          · refine .inr ⟨⟨.head _, fun y hy _ => ?_⟩, hnot⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (hx y hy)
          · exact .inl h
        · refine .inr ⟨⟨.tail _ hz, fun y hy hyz => ?_⟩,
            fun a ha => hzacc a (.tail _ ha)⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd hyz (hzacc _ (.head _))
          · exact hzf y hy hyz
      · rintro (h | ⟨⟨hz, hzf⟩, hzacc⟩)
        · exact .inl (.tail _ h)
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact .inl (.head _)
          · refine .inr ⟨⟨hz, fun y hy => hzf y (.tail _ hy)⟩, fun a ha => ?_⟩
            have hxz := hx z hz
            rcases List.mem_cons.mp ha with rfl | ha
            · intro e
              have := hzf a (.head _) e
              omega
            · exact hzacc a ha

/-- `tagCmp` is a transitive comparison. -/
instance : Std.TransCmp tagCmp :=
  letI : Std.TransCmp (fun a b : Nat × Formula => Formula.cmp a.2 b.2) :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := Formula.cmp) (a := a.2)
        (b := b.2)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans (cmp := Formula.cmp)
        (a := a.2) (b := b.2) (c := c.2) }
  letI : Std.TransCmp (fun a b : Nat × Formula => compare a.1 b.1) :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
        (a := a.1) (b := b.1)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans
        (cmp := (compare : Nat → Nat → Ordering)) (a := a.1) (b := b.1) (c := c.1) }
  inferInstanceAs (Std.TransCmp (compareLex _ _))

/-- If `a` is at most `b` by `tagCmp`, the formula of `a` is at most that of `b`. -/
theorem cmp_isLE {a b : Nat × Formula} (h : (tagCmp a b).isLE) : (Formula.cmp a.2 b.2).isLE :=
  (Ordering.isLE_then_iff_and.mp h).1

/-- If `a` is at most `b` by `tagCmp` and they have the same formula, `a.1 ≤ b.1`. -/
theorem fst_le {a b : Nat × Formula} (h : (tagCmp a b).isLE) (e : a.2 = b.2) : a.1 ≤ b.1 := by
  have h' : (compare a.1 b.1).isLE := by
    simp only [tagCmp, compareLex, e, Std.ReflCmp.compare_self (cmp := Formula.cmp)] at h
    exact h
  exact Nat.isLE_compare.mp h'

/-- For a list `e :: fs` ordered by `tagCmp` in which entries sharing a position are equal,
`firstsFrom e fs` contains exactly the entries of least position for their respective formulas. -/
theorem firstsFrom_spec : ∀ (fs : List (Nat × Formula)) (e : Nat × Formula),
    (e :: fs).Pairwise (fun a b => (tagCmp a b).isLE) →
    (∀ a ∈ e :: fs, ∀ b ∈ e :: fs, a.1 = b.1 → a = b) →
    ∀ x, x ∈ firstsFrom e fs ↔ IsFirst (e :: fs) x
  | [], e, _, _, x => by
    simp only [firstsFrom]
    constructor
    · intro h
      rw [List.mem_singleton.mp h]
      exact ⟨.head _, fun y hy _ => by rw [List.mem_singleton.mp hy]; exact Nat.le_refl _⟩
    · rintro ⟨h, _⟩; exact h
  | f :: fs, e, hp, uniq, x => by
    obtain ⟨he, hp'⟩ := List.pairwise_cons.mp hp
    obtain ⟨hf, _⟩ := List.pairwise_cons.mp hp'
    have hef := he f (.head _)
    rw [firstsFrom]
    split
    · rename_i hc
      have e2 : e.2 = f.2 := Std.LawfulEqCmp.eq_of_compare hc
      have hle : e.1 ≤ f.1 := fst_le hef e2
      have ih := firstsFrom_spec fs e
        (List.pairwise_cons.mpr ⟨fun a ha => he a (.tail _ ha), (List.pairwise_cons.mp hp').2⟩)
        (fun a ha b hb => uniq a (List.mem_cons.mpr ((List.mem_cons.mp ha).imp id (.tail _)))
          b (List.mem_cons.mpr ((List.mem_cons.mp hb).imp id (.tail _)))) x
      rw [ih]
      constructor
      · rintro ⟨hx, hxf⟩
        refine ⟨List.mem_cons.mpr ((List.mem_cons.mp hx).imp id (.tail _)), fun y hy hyx => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hxf y (.head _) hyx
        rcases List.mem_cons.mp hy with rfl | hy
        · have := hxf e (.head _) (e2.trans hyx); omega
        · exact hxf y (.tail _ hy) hyx
      · rintro ⟨hx, hxf⟩
        refine ⟨?_, fun y hy => hxf y (List.mem_cons.mpr ((List.mem_cons.mp hy).imp id (.tail _)))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .head _
        rcases List.mem_cons.mp hx with rfl | hx
        · have := hxf e (.head _) e2
          have : e = x := uniq e (.head _) x (.tail _ (.head _)) (by omega)
          exact this ▸ .head _
        · exact .tail _ hx
    · rename_i hc
      have ih := firstsFrom_spec fs f hp'
        (fun a ha b hb => uniq a (.tail _ ha) b (.tail _ hb)) x
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hx, hxf⟩)
        · refine ⟨.head _, fun y hy hyx => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Nat.le_refl _
          · exact fst_le (he y hy) hyx.symm
        · refine ⟨.tail _ hx, fun y hy hyx => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · -- `y = e` has the formula of `x`, so of `f`, against `hc`
            exfalso
            apply hc
            have h₁ : (Formula.cmp y.2 f.2).isLE := cmp_isLE hef
            have h₂ : (Formula.cmp f.2 x.2).isLE := by
              rcases List.mem_cons.mp hx with rfl | hx
              · rw [Std.ReflCmp.compare_self (cmp := Formula.cmp)]; rfl
              · exact cmp_isLE (hf x hx)
            rw [hyx] at h₁
            rw [Std.OrientedCmp.eq_swap (cmp := Formula.cmp) (a := f.2)] at h₂
            rw [hyx]
            revert h₁ h₂
            cases Formula.cmp x.2 f.2 <;> decide
          · exact hxf y hy hyx
      · rintro ⟨hx, hxf⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl rfl
        · exact .inr ⟨hx, fun y hy => hxf y (.tail _ hy)⟩

/-- `firstsFrom e fs` is a sublist of `e :: fs`. -/
theorem sublist_firstsFrom : ∀ (fs : List (Nat × Formula)) (e : Nat × Formula),
    (firstsFrom e fs).Sublist (e :: fs)
  | [], _ => List.Sublist.refl _
  | f :: fs, e => by
    rw [firstsFrom]
    split
    · exact (sublist_firstsFrom fs e).trans ((List.sublist_cons_self f fs).cons_cons e)
    · exact (sublist_firstsFrom fs f).cons_cons e

/-- `firsts s` is a sublist of `s`. -/
theorem sublist_firsts : ∀ s : List (Nat × Formula), (firsts s).Sublist s
  | [] => List.Sublist.refl _
  | e :: es => sublist_firstsFrom es e

end OthersSort

open OthersSort in
/-- `othersSort cs` and `(othersOf cs []).reverse` both list the first occurrence of each non-atom
child of `cs`, in its original order. -/
theorem othersSort_eq (cs : List Formula) : othersSort cs = (othersOf cs []).reverse := by
  have pT := pairwise_tagOthers 0 cs
  have uniqT : ∀ a ∈ tagOthers 0 cs, ∀ b ∈ tagOthers 0 cs, a.1 = b.1 → a = b :=
    fun a ha b hb e => CombineSort.eq_of_pairwise_lt (f := Prod.fst) pT ha hb e
  obtain ⟨r₁, r₂⟩ := othersTag_spec (tagOthers 0 cs) [] pT (by simp) .nil
  have hR : (othersOf cs []).reverse = ((othersTag (tagOthers 0 cs) []).reverse).map Prod.snd := by
    rw [List.map_reverse, map_othersTag cs 0 []]; rfl
  rw [hR, othersSort]
  simp only [Hex.List.sort_eq]
  congr 1
  have trans₁ : ∀ a b c : Nat × Formula, (tagCmp a b).isLE → (tagCmp b c).isLE →
      (tagCmp a c).isLE := fun _ _ _ => Std.TransCmp.isLE_trans
  have total₁ : ∀ a b : Nat × Formula, ((tagCmp a b).isLE || (tagCmp b a).isLE) := by
    intro a b
    rw [Std.OrientedCmp.eq_swap (cmp := tagCmp) (a := b)]
    cases tagCmp a b <;> rfl
  have ps := List.mergeSort_perm (tagOthers 0 cs) (fun a b => (tagCmp a b).isLE)
  have ss := List.pairwise_mergeSort trans₁ total₁ (tagOthers 0 cs)
  revert ps ss
  generalize (tagOthers 0 cs).mergeSort (fun a b => (tagCmp a b).isLE) = s
  intro ps ss
  have uniqs : ∀ a ∈ s, ∀ b ∈ s, a.1 = b.1 → a = b := fun a ha b hb e =>
    uniqT a (ps.mem_iff.mp ha) b (ps.mem_iff.mp hb) e
  -- the kept entries are the first occurrences
  have memF : ∀ x, x ∈ firsts s ↔ IsFirst (tagOthers 0 cs) x := by
    intro x
    have hfirst : IsFirst s x ↔ IsFirst (tagOthers 0 cs) x := by
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨ps.mem_iff.mp h₁, fun y hy => h₂ y (ps.mem_iff.mpr hy)⟩,
        fun ⟨h₁, h₂⟩ => ⟨ps.mem_iff.mpr h₁, fun y hy => h₂ y (ps.mem_iff.mp hy)⟩⟩
    rw [← hfirst]
    cases s with
    | nil => simp [firsts, IsFirst]
    | cons e es => exact firstsFrom_spec es e ss uniqs x
  have nT : (tagOthers 0 cs).Nodup := pT.imp fun h e => by subst e; exact Nat.lt_irrefl _ h
  have nF : (firsts s).Nodup := (sublist_firsts s).nodup (ps.nodup_iff.mpr nT)
  have memT : ∀ x ∈ firsts s, x ∈ tagOthers 0 cs := fun x hx => ((memF x).mp hx).1
  have pt := List.mergeSort_perm (firsts s) (fun a b => decide (a.1 ≤ b.1))
  have st := (List.pairwise_mergeSort
    (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (firsts s)).and
    (pt.nodup_iff.mpr nF)
  apply ListPoly.eq_of_pairwise (r := fun a b : Nat × Formula => a.1 < b.1)
    (fun a b h h' => Nat.lt_asymm h h') _ r₁
  · intro x
    rw [pt.mem_iff, memF, List.mem_reverse, r₂]
    simp
  · refine st.imp_of_mem fun {a b} ha hb h => ?_
    obtain ⟨h₁, h₂⟩ := h
    simp only [decide_eq_true_eq] at h₁
    have : a.1 ≠ b.1 := fun e =>
      h₂ (uniqT a (memT a (pt.mem_iff.mp ha)) b (memT b (pt.mem_iff.mp hb)) e)
    omega


open CombineSort in
/-- Combining by sorting (`combineSort`) and through the literal table (`combineLits`) give the
same formula: repeated atom conditions on a polynomial are combined at its first position, and
duplicate other children are removed. -/
theorem combineSort_eq (conj : Bool) (cs : List Formula) :
    combineSort conj cs = combineLits conj cs := by
  unfold combineSort; rw [othersSort_eq]
  have trans₁ : ∀ a b c : Entry, (entryCmp a b).isLE → (entryCmp b c).isLE →
      (entryCmp a c).isLE := fun _ _ _ => Std.TransCmp.isLE_trans
  have total₁ : ∀ a b : Entry, ((entryCmp a b).isLE || (entryCmp b a).isLE) := by
    intro a b
    rw [Std.OrientedCmp.eq_swap (cmp := entryCmp) (a := b)]
    cases entryCmp a b <;> rfl
  have pa := pairwise_atomsOf 0 cs
  have na : (atomsOf 0 cs).Nodup := pa.imp fun h e => by subst e; exact Nat.lt_irrefl _ h
  have ps := List.mergeSort_perm (atomsOf 0 cs) (fun a b => (entryCmp a b).isLE)
  have ss := List.pairwise_mergeSort trans₁ total₁ (atomsOf 0 cs)
  obtain ⟨h₁, h₂⟩ := collect_eq conj cs 0 .leaf [] (by simp [Lits.toList])
  unfold combineLits
  rcases hc : collect conj 0 cs .leaf [] with ⟨t, o⟩
  rw [hc] at h₁ h₂
  simp only [Lits.toList] at h₁ h₂ ⊢
  rw [h₂, h₁, byPosition_eq_byPositionImpl, byPositionImpl]
  simp only [Hex.List.sort_eq]
  congr 4
  revert ps ss
  generalize (atomsOf 0 cs).mergeSort (fun a b => (entryCmp a b).isLE) = s
  intro ps ss
  rw [← foldl_eq_runs conj s (ss.imp cmp_isLE)]
  -- both tables are sorted by polynomial and hold the same entries
  have hO : ∀ q v, (fun _ => none : ListPoly → Option (Nat × SignSet)) q = some v ↔
      (v.1, q, v.2) ∈ ([] : List Entry) := by simp
  obtain ⟨sa, ma⟩ := mem_foldl conj (atomsOf 0 cs) [] (fun _ => none) .nil hO
  obtain ⟨sb, mb⟩ := mem_foldl conj s [] (fun _ => none) .nil hO
  have hf : ∀ q, (atomsOf 0 cs).filter (fun e => decide (e.2.1 = q)) =
      s.filter (fun e => decide (e.2.1 = q)) := by
    intro q
    apply ListPoly.eq_of_pairwise (r := fun a b : Entry => a.1 < b.1)
      (fun a b h h' => Nat.lt_asymm h h') (pa.filter _)
    · have nd : s.Nodup := ps.nodup_iff.mpr na
      refine ((ss.and nd).filter _).imp_of_mem fun {a b} ha hb hab => ?_
      obtain ⟨hab, hne⟩ := hab
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      have hle := fst_le hab (ha.2.trans hb.2.symm)
      have : a.1 ≠ b.1 := fun e =>
        hne (eq_of_pairwise_lt pa (ps.mem_iff.mp ha.1) (ps.mem_iff.mp hb.1) e)
      omega
    · intro x
      exact (ps.filter _).mem_iff.symm
  apply ListPoly.eq_of_pairwise (r := fun a b : Entry => ListPoly.cmp a.2.1 b.2.1 = .lt)
    (fun a b => ListPoly.cmp_asymm _ _) sb sa
  rintro ⟨a, q, b⟩
  have h1 := mb q (a, b)
  have h2 := ma q (a, b)
  dsimp only at h1 h2
  rw [foldl_filter conj q s, ← hf q, ← foldl_filter conj q (atomsOf 0 cs)] at h1
  exact h1.symm.trans h2

/-- On chains of every length, `combine` gives the same combination of repeated atom conditions
and removal of duplicate other children as `combineLits`. -/
theorem combine_eq_combineLits (conj : Bool) (cs : List Formula) :
    combine conj cs = combineLits conj cs := by
  unfold combine
  split
  · rfl
  · exact combineSort_eq conj cs

/-- `combine` on the balanced table (`combine_eq_combineImpl`): each literal costs
`O(log (d + 1))` calls of `ListPoly.cmp`, for `d` distinct polynomials in the table,
instead of the height of the unbalanced `Lits`. Chains of at most 32 children use
`combineLits`, whose unbalanced table is cheaper to build at that size. -/
def combineImpl (conj : Bool) (cs : List Formula) : Formula :=
  if (cs.drop 32).isEmpty then combineLits conj cs else
    let (m, others) := collectImpl conj 0 cs ∅ [] ∅
    join conj ((byPosition m.entries).map (fun e => e.2.2.atom e.2.1) ++ others.reverse)

/-- `combine` and `combineImpl`, which uses the balanced table on chains of more than 32
children, give the same combination of repeated atom conditions and removal of duplicate other
children. -/
@[csimp] theorem combine_eq_combineImpl : @combine = @combineImpl := by
  funext conj cs
  rw [combine_eq_combineLits]
  unfold combineImpl
  split
  · rfl
  obtain ⟨h₁, h₂⟩ := collect_eq_collectImpl conj cs 0 .leaf ∅ [] ∅ (by simp [Lits.toList])
    (by rw [Table.entries_empty]; rfl) (by simp)
  simp only [combineLits]
  rcases hc : collect conj 0 cs .leaf [] with ⟨t, o⟩
  rcases hc' : collectImpl conj 0 cs ∅ [] ∅ with ⟨m, o'⟩
  rw [hc, hc'] at h₁ h₂
  simp only at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- Whether `φ` has no biconditional. Compiled code stops at the first one it meets
(`iffFree_eq_iffFreeImpl`). -/
def iffFree : Formula → Bool
  | .iff _ _ => false
  | .not p => iffFree p
  | .and p q | .or p q => iffFree p && iffFree q
  | .atom _ _ | .tt | .ff => true

/-- `iffFree` of every formula of `todo`, at constant native stack (`iffFreeGo_cons`). -/
def iffFreeGo : List Formula → Bool
  | [] => true
  | .iff _ _ :: _ => false
  | .not p :: todo => iffFreeGo (p :: todo)
  | .and p q :: todo | .or p q :: todo => iffFreeGo (p :: q :: todo)
  | .atom _ _ :: todo | .tt :: todo | .ff :: todo => iffFreeGo todo
termination_by todo => (todo.map sizeOf).sum
decreasing_by all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]); try omega)

/-- The test `iffFreeGo` succeeds on `φ :: todo` exactly when the head `φ` and every remaining
formula of `todo` are free of biconditionals. -/
theorem iffFreeGo_cons : ∀ (φ : Formula) (todo : List Formula),
    iffFreeGo (φ :: todo) = (iffFree φ && iffFreeGo todo)
  | .iff _ _, _ => by rw [iffFreeGo]; rfl
  | .not p, todo => by rw [iffFreeGo, iffFreeGo_cons p, iffFree]
  | .and p q, todo | .or p q, todo => by
    rw [iffFreeGo, iffFreeGo_cons p, iffFreeGo_cons q, iffFree, Bool.and_assoc]
  | .atom _ _, _ | .tt, _ | .ff, _ => by rw [iffFreeGo, iffFree, Bool.true_and]

/-- `iffFree` at constant native stack (`iffFree_eq_iffFreeImpl`). -/
@[inline] def iffFreeImpl (φ : Formula) : Bool := iffFreeGo [φ]

/-- `iffFree` and its constant-stack version `iffFreeImpl` agree on whether a formula has no
biconditional. -/
@[csimp] theorem iffFree_eq_iffFreeImpl : @iffFree = @iffFreeImpl := by
  funext φ; rw [iffFreeImpl, iffFreeGo_cons, iffFreeGo, Bool.and_true]

/-- The negation of `φ`, pushed through its connectives in one pass, the negation of a
biconditional into its right operand: an atom takes the complementary comparison. -/
def neg : Formula → Formula
  | .atom p c => .atom p c.complement
  | .tt => .ff
  | .ff => .tt
  | .not p => p
  | .and p q => .or (neg p) (neg q)
  | .or p q => .and (neg p) (neg q)
  | .iff p q => .iff p (neg q)

/-- `φ` and `neg φ`, built bottom-up by `Formula.rebuild` (`negPair_eq`). -/
def negPair (φ : Formula) : Formula × Formula :=
  Formula.rebuild (fun p c => (.atom p c, .atom p c.complement)) (.tt, .ff) (.ff, .tt)
    (fun a => (.not a.1, a.1)) (fun a b => (.and a.1 b.1, .or a.2 b.2))
    (fun a b => (.or a.1 b.1, .and a.2 b.2)) (fun a b => (.iff a.1 b.1, .iff a.1 b.2)) φ

/-- `negPair φ` is the pair of the original formula `φ` and its negation `neg φ`, pushed in through
the connectives. -/
theorem negPair_eq (φ : Formula) : negPair φ = (φ, neg φ) := by
  induction φ <;> simp_all [negPair, Formula.rebuild, neg]

/-- `neg`, recursing natively to depth `k` and handing the subformulas below it to
`Formula.rebuildGo` (`negCut_eq`). -/
def negCut : Nat → @& Formula → Formula
  | 0, φ =>
    (Formula.rebuildGo (fun p c => (.atom p c, .atom p c.complement)) (.tt, .ff) (.ff, .tt)
      (fun a => (.not a.1, a.1)) (fun a b => (.and a.1 b.1, .or a.2 b.2))
      (fun a b => (.or a.1 b.1, .and a.2 b.2)) (fun a b => (.iff a.1 b.1, .iff a.1 b.2))
      (.tt, .ff) [.visit φ] []).2
  | _ + 1, .atom p c => .atom p c.complement
  | _ + 1, .tt => .ff
  | _ + 1, .ff => .tt
  | _ + 1, .not p => p
  | k + 1, .and p q => .or (negCut k p) (negCut k q)
  | k + 1, .or p q => .and (negCut k p) (negCut k q)
  | k + 1, .iff p q => .iff p (negCut k q)

/-- For every depth `k`, `negCut` gives the same negation, pushed through the connectives, as
`neg`. -/
theorem negCut_eq : ∀ (k : Nat) (φ : Formula), negCut k φ = neg φ
  | 0, φ => by
    rw [negCut, Formula.rebuildGo_single]
    exact congrArg Prod.snd (negPair_eq φ)
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff | _ + 1, .not _ => rfl
  | k + 1, .and p q | k + 1, .or p q => by simp only [negCut, neg, negCut_eq k p, negCut_eq k q]
  | k + 1, .iff p q => by simp only [negCut, neg, negCut_eq k q]

/-- `neg` at bounded native stack (`neg_eq_negImpl`). -/
@[inline] def negImpl (φ : Formula) : Formula := negCut 64 φ

/-- `neg` and its bounded-stack version `negImpl` give the same negation, pushed through the
connectives. -/
@[csimp] theorem neg_eq_negImpl : @neg = @negImpl := by
  funext φ; exact (negCut_eq 64 φ).symm

/-- Whether a formula is a constant. -/
def isConst : Formula → Bool
  | .tt | .ff => true
  | _ => false

/-- The polarity at which the other operand of a biconditional with the constant operand
`φ` is read: `pos` for `true`, `!pos` for `false`. -/
def constPos (pos : Bool) : Formula → Bool
  | .ff => !pos
  | _ => pos

/-- Whether `φ` is a biconditional. -/
def isIff : Formula → Bool
  | .iff _ _ => true
  | _ => false

/-- Whether an atom polynomial of `p` is one of `q`. -/
def shares (p q : Formula) : Bool :=
  let qs := Formula.polysOnto q []
  (Formula.polysOnto p []).any fun c => qs.contains c

/-- After inserting the elements of `l` into `s`, the set contains `c` iff `s` or `l` does. -/
theorem contains_foldl_insert (c : ListPoly) :
    ∀ (l : List ListPoly) (s : Std.HashSet ListPoly),
      (l.foldl (fun s d => s.insert d) s).contains c = (s.contains c || l.contains c)
  | [], s => by simp
  | d :: l, s => by
    rw [List.foldl_cons, contains_foldl_insert c l, Std.HashSet.contains_insert, List.contains_cons]
    by_cases h : d = c
    · subst h; simp
    · have h₁ : (d == c) = false := beq_eq_false_iff_ne.mpr h
      have h₂ : (c == d) = false := beq_eq_false_iff_ne.mpr fun e => h e.symm
      rw [h₁, h₂, Bool.false_or, Bool.false_or]

/-- `shares` with one hash-set lookup per atom of `p` (`shares_eq_sharesImpl`). -/
def sharesImpl (p q : Formula) : Bool :=
  let qs := (Formula.polysOnto q []).foldl (fun s d => s.insert d) (∅ : Std.HashSet ListPoly)
  (Formula.polysOnto p []).any qs.contains

/-- `shares` and its hash-set version `sharesImpl` agree on whether two formulas have a common
atom polynomial. -/
@[csimp] theorem shares_eq_sharesImpl : @shares = @sharesImpl := by
  funext p q
  simp only [shares, sharesImpl]
  congr 1
  funext c
  rw [contains_foldl_insert, Std.HashSet.contains_empty, Bool.false_or]

/-- Whether `φ` is a biconditional of two biconditional-free operands with a common atom
polynomial, whose expansions the simplifier also tries. The combined chains of an expansion
are smaller only when they merge or drop atoms, which needs such a common polynomial. -/
def expandable : Formula → Bool
  | .iff p q => iffFree p && iffFree q && shares p q
  | _ => false

/-- The chain `a ∧ b` (`conj = true`) or `a ∨ b`, combined as the simplifier combines a
chain of simplified children. -/
def pair (conj : Bool) (a b : Formula) : Formula :=
  combine conj (parts conj a (parts conj b []))

/-- The expansion of the biconditional `a ↔ b` of simplified operands, its chains combined:
the conjunctive `(¬a ∨ b) ∧ (¬b ∨ a)` (`dnf = false`) or the disjunctive
`(a ∧ b) ∨ (¬a ∧ ¬b)`, each negation by `neg`. -/
def expansion (dnf : Bool) (a b : Formula) : Formula :=
  bif dnf then pair false (pair true a b) (pair true (neg a) (neg b))
  else pair true (pair false (neg a) b) (pair false (neg b) a)

/-- `expansion dnf` of an `expandable` biconditional; any other formula unchanged. -/
def expand (dnf : Bool) : Formula → Formula
  | .iff a b => bif expandable (.iff a b) then expansion dnf a b else .iff a b
  | φ => φ

/-- The one of `a` and `b` with fewer nodes, `b` on a tie. -/
def smaller (a b : Formula) : Formula :=
  if Formula.nodeCount b ≤ Formula.nodeCount a then b else a

/-- The smallest of an `expandable` biconditional of simplified operands, its conjunctive
and its disjunctive expansion, the later one on a tie; any other formula unchanged. -/
def pick : Formula → Formula
  | .iff a b =>
    bif expandable (.iff a b) then
      smaller (smaller (.iff a b) (expansion false a b)) (expansion true a b)
    else .iff a b
  | φ => φ

/-- The biconditional of the simplified operands `a` and `b`: `a` when `b` is `true`, its
negation when `b` is `false`, otherwise `pick` of `a ↔ b`. -/
def iffClose (a b : Formula) : Formula :=
  match b with
  | .tt => a
  | .ff => neg a
  | b => pick (.iff a b)

/-- `p ↔ q` at polarity `pos` from the simplified left operand `a`, `f c φ` simplifying `φ`
at polarity `c`: the right operand at the matching polarity when `a` is constant. -/
def iffOpen (f : Bool → Formula → Formula) (pos : Bool) (q a : Formula) : Formula :=
  if isConst a then f (constPos pos a) q else iffClose a (f pos q)

/-- `p ↔ q` at polarity `pos` (its negation for `pos = false`), `f c φ` simplifying `φ` at
polarity `c`. An operand that is `true` or `false`, as given or once simplified, folds the
biconditional to the other operand, simplified once at the matching polarity, or to the
negation of the simplified left operand. Otherwise the result is `iffClose` of the
simplified operands, the negation moved into the right one. -/
def joinIff (f : Bool → Formula → Formula) (pos : Bool) (p q : Formula) : Formula :=
  if isConst p then f (constPos pos p) q
  else if isConst q then f (constPos pos q) p
  else iffOpen f pos q (f true p)

/-- A node of the connective. -/
def node (conj : Bool) (p q : Formula) : Formula := if conj then .and p q else .or p q

/-- Whether a formula is a node of the connective. -/
def isNode (conj : Bool) : Formula → Bool
  | .and .. => conj
  | .or .. => !conj
  | _ => false

/-- `combine conj` of the simplified children `rs` of a chain, or when one is `expandable` and
none is a chain of the same connective, the smallest of that and the two results with every
such child replaced by its expansion, the later on a tie. A child that is a chain of the same
connective is flattened into the result, so trying the expansions would read it again, once
per enclosing level of a chain that simplification keeps exposing. -/
def expandChain (conj : Bool) (rs : List Formula) : Formula :=
  bif !rs.any (isNode conj) && rs.any expandable then
    smaller (smaller (combine conj (rs.foldr (parts conj) []))
        (combine conj (rs.foldr (fun r acc => parts conj (expand false r) acc) [])))
      (combine conj (rs.foldr (fun r acc => parts conj (expand true r) acc) []))
  else combine conj (rs.foldr (parts conj) [])

/-- Simplify `φ` (`pos = true`) or its negation (`pos = false`). Compiled code runs
`goC` (`go_eq_goC`). -/
noncomputable def go : Nat → Bool → Formula → Formula
  | 0, pos, φ => if pos then φ else mkNot φ
  | _ + 1, pos, .atom p c => literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)
  | _ + 1, pos, .tt => if pos then .tt else .ff
  | _ + 1, pos, .ff => if pos then .ff else .tt
  | fuel + 1, pos, .not p => go fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    let cs := chain pos pos (.and p q) []
    bif cs.any (fun c => isIff c.2) then expandChain pos (cs.map fun c => go fuel c.1 c.2)
    else combine pos (cs.foldr (fun c acc => parts pos (go fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .or p q =>
    let cs := chain (!pos) pos (.or p q) []
    bif cs.any (fun c => isIff c.2) then expandChain (!pos) (cs.map fun c => go fuel c.1 c.2)
    else combine (!pos) (cs.foldr (fun c acc => parts (!pos) (go fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .iff p q => joinIff (go fuel) pos p q

end Simplify

end Hex.VirtualSubst
