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
unchanged.-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- A sign condition: the signs `<0`, `=0`, `>0` a value may take. -/
structure SignSet where
  neg : Bool
  zero : Bool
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

theorem insertAt_eq_insertLE (e : Nat × ListPoly × SignSet) :
    ∀ fs, insertAt e fs = insertLE (fun a b => decide (a.1 ≤ b.1)) e fs
  | [] => rfl
  | f :: fs => by
    simp only [insertAt, insertLE, decide_eq_true_eq]
    split
    · rfl
    · rw [insertAt_eq_insertLE e fs]

theorem byPosition_eq_foldr :
    ∀ es : List (Nat × ListPoly × SignSet),
      byPosition es = es.foldr (insertLE fun a b => decide (a.1 ≤ b.1)) []
  | [] => rfl
  | e :: es => by rw [byPosition, insertAt_eq_insertLE, byPosition_eq_foldr es, List.foldr_cons]

/-- `byPosition` by the `O(m log m)` stable merge sort (`byPosition_eq_byPositionImpl`). -/
def byPositionImpl (es : List (Nat × ListPoly × SignSet)) : List (Nat × ListPoly × SignSet) :=
  es.mergeSort fun a b => decide (a.1 ≤ b.1)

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

/-- Conjunction or disjunction of a list, with constant folding. -/
def join (conj : Bool) : List Formula → Formula
  | [] => if conj then .tt else .ff
  | [φ] => φ
  | φ :: φs => if conj then mkAnd φ (join conj φs) else mkOr φ (join conj φs)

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

theorem joinCut_eq (conj : Bool) : ∀ k (φs : List Formula), joinCut conj k φs = join conj φs
  | _, [] => by simp only [joinCut, join]
  | _, [_] => by simp only [joinCut, join]
  | 0, φ :: ψ :: φs => by rw [joinCut, join_eq_foldr]
  | k + 1, φ :: ψ :: φs => by rw [joinCut, joinCut_eq conj k (ψ :: φs)]; rfl

/-- `join` at bounded native stack (`join_eq_joinImpl`). -/
def joinImpl (conj : Bool) (φs : List Formula) : Formula := joinCut conj 64 φs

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

theorem Lits.toList_acc : ∀ (t : Lits) (acc : List Entry), t.toList acc = t.toList [] ++ acc
  | .leaf, _ => rfl
  | .node l i p s r, acc => by
    rw [Lits.toList, Lits.toList, toList_acc l, toList_acc l ((i, p, s) :: r.toList []),
      toList_acc r]
    simp

theorem Lits.toList_node (l : Lits) (i : Nat) (p : ListPoly) (s : SignSet) (r : Lits) :
    (Lits.node l i p s r).toList [] = l.toList [] ++ (i, p, s) :: r.toList [] := by
  rw [Lits.toList, toList_acc l]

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

theorem Lits.insertList_append_gt (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) :
    ∀ (A B : List Entry), (∀ x ∈ A, ListPoly.cmp p x.2.1 = .gt) →
      insertList conj i p s (A ++ B) = A ++ insertList conj i p s B
  | [], _, _ => rfl
  | (j, q, t) :: A, B, h => by
    have hq : ListPoly.cmp p q = .gt := h _ (.head _)
    simp only [List.cons_append, insertList, hq,
      insertList_append_gt conj i p s A B (fun x hx => h x (.tail _ hx))]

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

theorem Table.sorted_entries (m : Table) : Lits.Sorted m.entries := by
  simp only [entries, Lits.Sorted, List.pairwise_map]
  exact Std.TreeMap.ordered_keys_toList

theorem Table.entries_empty : (∅ : Table).entries = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  rw [Table.mem_entries, Std.TreeMap.getElem?_emptyc] at he
  exact nomatch he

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

theorem hashCut_eq : ∀ (k : Nat) (φ : Formula), hashCut k φ = hashFormula φ
  | 0, φ => by rw [hashCut, Formula.rebuildGo_single, hashFormula_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => by simp only [hashCut, hashFormula, hashAtom]
  | k + 1, .not p => by simp only [hashCut, hashFormula, hashCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [hashCut, hashFormula, hashCut_eq k p, hashCut_eq k q]

/-- `hashFormula` at bounded native stack (`hashFormula_eq_hashFormulaImpl`). -/
@[inline] def hashFormulaImpl (φ : Formula) : UInt64 := hashCut 64 φ

@[csimp] theorem hashFormula_eq_hashFormulaImpl : @hashFormula = @hashFormulaImpl := by
  funext φ; exact (hashCut_eq 64 φ).symm

local instance : Hashable Formula := ⟨hashFormula⟩

/-- `collect` on the compiled table. The children kept so far are also held in the
hash set `seen`, so testing a child for a repeat costs one lookup rather than a scan. -/
def collectImpl (conj : Bool) :
    Nat → List Formula → Table → List Formula → Std.HashSet Formula → Table × List Formula
  | _, [], m, others, _ => (m, others)
  | i, .atom p c :: cs, m, others, seen =>
    collectImpl conj (i + 1) cs (m.add conj i p (SignSet.ofCmp c)) others seen
  | i, φ :: cs, m, others, seen =>
    if seen.contains φ then collectImpl conj (i + 1) cs m others seen
    else collectImpl conj (i + 1) cs m (φ :: others) (seen.insert φ)

theorem collect_eq_collectImpl (conj : Bool) (cs : List Formula) :
    ∀ (i : Nat) (t : Lits) (m : Table) (others : List Formula) (seen : Std.HashSet Formula),
      Lits.Sorted (t.toList []) → t.toList [] = m.entries →
        (∀ ψ, seen.contains ψ = others.any (· == ψ)) →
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

/-! # The kernel literal table by sorting

`Lits` is not rebalanced, and `byPosition` is an insertion sort, so on long chains the
kernel instead sorts the literals by polynomial, merges each run of equal polynomials in
order, and sorts the merged entries back by position (`combineSort_eq`). -/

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

/-- `combineLits` by sorting (`combineSort_eq`): the atom entries sorted by polynomial and
then position, each run of equal polynomials merged into its first entry, and the merged
entries sorted back by position. The atom passes make `O(m log m)` comparisons for `m`
atoms. The other children are deduplicated by `othersOf` as in `collect`, with up to
`k (k - 1) / 2` formula equality tests for `k` distinct non-atom children. -/
def combineSort (conj : Bool) (cs : List Formula) : Formula :=
  let es := runs conj (Hex.List.sort (atomsOf 0 cs) fun a b => (entryCmp a b).isLE)
  join conj ((Hex.List.sort es fun a b => decide (a.1 ≤ b.1)).map (fun e => e.2.2.atom e.2.1) ++
    (othersOf cs []).reverse)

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

theorem cmp_isLE {a b : Entry} (h : (entryCmp a b).isLE) : (ListPoly.cmp a.2.1 b.2.1).isLE :=
  (Ordering.isLE_then_iff_and.mp h).1

theorem fst_le {a b : Entry} (h : (entryCmp a b).isLE) (e : a.2.1 = b.2.1) : a.1 ≤ b.1 := by
  have h' : (compare a.1 b.1).isLE := by
    simp only [entryCmp, compareLex, e, Std.ReflCmp.compare_self (cmp := ListPoly.cmp)] at h
    exact h
  revert h'
  cases hc : compare a.1 b.1
  · intro; exact Nat.le_of_lt (Nat.compare_eq_lt.mp hc)
  · intro; exact Nat.le_of_eq (Nat.compare_eq_eq.mp hc)
  · intro h; exact absurd h (by decide)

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

theorem le_of_mem_atomsOf : ∀ (i : Nat) (cs : List Formula) (e : Entry), e ∈ atomsOf i cs → i ≤ e.1
  | _, [], _, h => nomatch h
  | i, .atom p c :: cs, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · have := le_of_mem_atomsOf (i + 1) cs e h; omega
  | i, .tt :: cs, e, h | i, .ff :: cs, e, h | i, .not _ :: cs, e, h | i, .and _ _ :: cs, e, h
  | i, .or _ _ :: cs, e, h | i, .iff _ _ :: cs, e, h => by
    have := le_of_mem_atomsOf (i + 1) cs e h; omega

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

theorem sorted_snoc {A : List Entry} {x : Entry} :
    Lits.Sorted (A ++ [x]) ↔ Lits.Sorted A ∧ ∀ y ∈ A, ListPoly.cmp y.2.1 x.2.1 = .lt := by
  simp [Lits.Sorted, List.pairwise_append]

theorem insertList_eq {conj : Bool} {e x : Entry} (h : ListPoly.cmp e.2.1 x.2.1 = .eq) :
    Lits.insertList conj e.1 e.2.1 e.2.2 [x] =
      [(x.1, x.2.1, if conj then x.2.2.inter e.2.2 else x.2.2.union e.2.2)] := by
  obtain ⟨j, q, t⟩ := x
  dsimp only at h ⊢
  simp [Lits.insertList, h]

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

theorem foldl_eq_runs (conj : Bool) : ∀ s : List Entry,
    s.Pairwise (fun a b => (ListPoly.cmp a.2.1 b.2.1).isLE) → s.foldl (ins conj) [] = runs conj s
  | [], _ => rfl
  | e :: es, h => by
    obtain ⟨he, hes⟩ := List.pairwise_cons.mp h
    rw [List.foldl_cons, runs]
    show es.foldl (ins conj) ([] ++ [e]) = [] ++ runsFrom conj e es
    exact foldl_sorted conj es [] e (by simp [Lits.Sorted]) he hes

end CombineSort

open CombineSort in
theorem combineSort_eq (conj : Bool) (cs : List Formula) :
    combineSort conj cs = combineLits conj cs := by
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
  unfold combineSort combineLits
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

theorem iffFreeGo_cons : ∀ (φ : Formula) (todo : List Formula),
    iffFreeGo (φ :: todo) = (iffFree φ && iffFreeGo todo)
  | .iff _ _, _ => by rw [iffFreeGo]; rfl
  | .not p, todo => by rw [iffFreeGo, iffFreeGo_cons p, iffFree]
  | .and p q, todo | .or p q, todo => by
    rw [iffFreeGo, iffFreeGo_cons p, iffFreeGo_cons q, iffFree, Bool.and_assoc]
  | .atom _ _, _ | .tt, _ | .ff, _ => by rw [iffFreeGo, iffFree, Bool.true_and]

/-- `iffFree` at constant native stack (`iffFree_eq_iffFreeImpl`). -/
@[inline] def iffFreeImpl (φ : Formula) : Bool := iffFreeGo [φ]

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

theorem negCut_eq : ∀ (k : Nat) (φ : Formula), negCut k φ = neg φ
  | 0, φ => by
    rw [negCut, Formula.rebuildGo_single]
    exact congrArg Prod.snd (negPair_eq φ)
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff | _ + 1, .not _ => rfl
  | k + 1, .and p q | k + 1, .or p q => by simp only [negCut, neg, negCut_eq k p, negCut_eq k q]
  | k + 1, .iff p q => by simp only [negCut, neg, negCut_eq k q]

/-- `neg` at bounded native stack (`neg_eq_negImpl`). -/
@[inline] def negImpl (φ : Formula) : Formula := negCut 64 φ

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

/-! # The compiled simplifier

`go` combines each chain from the simplified children, flattening a child that is a chain
of the same connective into its children. When simplification repeatedly exposes a
growing chain, as in `(((a₀ ∧ ⊤) ∨ a₁) ∧ ⊤) ∨ a₂ …`, every level flattens and collects the
whole chain below it again, `Θ(f²)` child visits for `f` nodes.

`goC` instead returns a chain that may still grow as its collect state (`St`): the literal
table and the other children, each a `KeySeq` in order of first occurrence, every other
child held with its hash (`Key`). A parent chain of the same connective merges that state
into its own, adding the smaller state to the larger, and a parent of the other connective
whose only child that is not its unit is such a chain returns it unchanged. Every other
chain is written out as `go` builds it, with its hash computed from those of its children.
A written-out chain is collected again only when a parent of the other connective reduces
two equal children to it and a later parent flattens it, which the discarded copy pays for.

A merge moves at most as many entries as the input added below its smaller side, so a
formula of `f` nodes causes `O(f log f)` moves, each an `O(log f)` ordered-map operation and
an expected amortized constant number of hash-map operations. Hashing a moved literal's
polynomial, and comparing keys on a hash-map hit, cost time linear in the polynomial or
formula involved, and a polynomial may move at every merge. Counting those costs, and the
normalization of each atom that `go` also does, separately, simplification takes expected
amortized `O(f log² f)` time. On a chain that grows by a child per level, at either end, or
that alternates connectives, with polynomials of bounded size, each level costs expected
amortized `O(log f)`, `O(f log f)` in all: the extra factor comes only from balanced merges
of two large states, and a merge of sizes `m ≤ n` in `O(m log (n/m + 1))` would remove it.

Collect states cost more than `go`'s lists on short chains, so a chain whose input has at
most `small` nodes (`fits`) is simplified as `go` does (`goShort`): `O(small²)` child visits
plus the cost of `combine`. Below a larger chain its result is hashed when it is built, and
a parent of the same connective flattens it and hashes its parts again, each at a cost
linear in the result's nodes and atom terms; a formula of at most `small` nodes is simplified
by `goShort` alone. Testing a larger chain visits `small + 1` nodes,
`O(small · f)` in all. -/

/-- The constant `join conj` drops. -/
def unit (conj : Bool) : Formula := if conj then .tt else .ff

/-- The constant `join conj` returns as soon as it is a child. -/
def zero (conj : Bool) : Formula := if conj then .ff else .tt

/-- The combined condition of two literals on one polynomial in a chain. -/
def comb (conj : Bool) (t s : SignSet) : SignSet := if conj then t.inter s else t.union s

/-- The condition whose literal is `zero conj`. -/
def zsign (conj : Bool) : SignSet := if conj then ⟨false, false, false⟩ else ⟨true, true, true⟩

/-- The condition whose literal is `unit conj`. -/
def usign (conj : Bool) : SignSet := if conj then ⟨true, true, true⟩ else ⟨false, false, false⟩

/-- Whether a formula is an atom. -/
def isAtom : Formula → Bool
  | .atom .. => true
  | _ => false

/-- The connective applied to a list of children. -/
def build (conj : Bool) : List Formula → Formula
  | [] => unit conj
  | [φ] => φ
  | φ :: ψ :: φs => node conj φ (build conj (ψ :: φs))

theorem mk_unit (conj : Bool) (φ : Formula) :
    (if conj then mkAnd φ (unit conj) else mkOr φ (unit conj)) = φ := by
  cases conj <;> cases φ <;> rfl

theorem unit_mk (conj : Bool) (φ : Formula) :
    (if conj then mkAnd (unit conj) φ else mkOr (unit conj) φ) = φ := by
  cases conj <;> cases φ <;> rfl

theorem zero_mk (conj : Bool) (φ : Formula) :
    (if conj then mkAnd (zero conj) φ else mkOr (zero conj) φ) = zero conj := by
  cases conj <;> cases φ <;> rfl

theorem mk_zero (conj : Bool) (φ : Formula) :
    (if conj then mkAnd φ (zero conj) else mkOr φ (zero conj)) = zero conj := by
  cases conj <;> cases φ <;> rfl

theorem mk_node (conj : Bool) {φ ψ : Formula} (hφ : isConst φ = false) (hψ : isConst ψ = false) :
    (if conj then mkAnd φ ψ else mkOr φ ψ) = node conj φ ψ := by
  cases conj <;> cases φ <;> cases ψ <;>
    first | rfl | (simp [isConst] at hφ hψ)

theorem join_cons (conj : Bool) (φ : Formula) :
    ∀ φs, join conj (φ :: φs) = if conj then mkAnd φ (join conj φs) else mkOr φ (join conj φs)
  | [] => (mk_unit conj φ).symm
  | _ :: _ => by cases conj <;> rfl

theorem join_filter (conj : Bool) :
    ∀ l : List Formula, join conj (l.filter (· != unit conj)) = join conj l
  | [] => rfl
  | φ :: l => by
    rw [List.filter_cons]
    by_cases h : φ = unit conj
    · rw [ite_eq_right (by simp [h]), join_filter conj l, join_cons, h, unit_mk]
    · rw [ite_eq_left (by simpa using h), join_cons, join_cons, join_filter conj l]

theorem join_zero (conj : Bool) :
    ∀ l : List Formula, zero conj ∈ l → join conj l = zero conj
  | [], h => nomatch h
  | φ :: l, h => by
    rw [join_cons]
    by_cases hφ : φ = zero conj
    · rw [hφ, zero_mk]
    · have : zero conj ∈ l := (List.mem_cons.mp h).resolve_left fun e => hφ e.symm
      rw [join_zero conj l this, mk_zero]

theorem isConst_build (conj : Bool) :
    ∀ l : List Formula, l ≠ [] → (∀ φ ∈ l, isConst φ = false) → isConst (build conj l) = false
  | [], h, _ => absurd rfl h
  | [φ], _, h => h φ (.head _)
  | φ :: ψ :: l, _, _ => by cases conj <;> rfl

theorem join_build (conj : Bool) :
    ∀ l : List Formula, (∀ φ ∈ l, isConst φ = false) → join conj l = build conj l
  | [], _ => rfl
  | [φ], _ => rfl
  | φ :: ψ :: l, h => by
    rw [join_cons, join_build conj (ψ :: l) fun x hx => h x (.tail _ hx)]
    exact mk_node conj (h φ (.head _))
      (isConst_build conj (ψ :: l) (List.cons_ne_nil _ _) fun x hx => h x (.tail _ hx))

theorem parts_leaf (conj : Bool) {φ : Formula} (h : isNode conj φ = false) (acc : List Formula) :
    parts conj φ acc = φ :: acc := by
  cases φ <;> cases conj <;> first | rfl | (simp [isNode] at h)

theorem parts_node (conj : Bool) (φ ψ : Formula) (acc : List Formula) :
    parts conj (node conj φ ψ) acc = parts conj φ (parts conj ψ acc) := by
  cases conj <;> rfl

theorem parts_build (conj : Bool) :
    ∀ l : List Formula, l ≠ [] → (∀ φ ∈ l, isNode conj φ = false) → ∀ acc,
      parts conj (build conj l) acc = l ++ acc
  | [], h, _, _ => absurd rfl h
  | [φ], _, h, acc => parts_leaf conj (h φ (.head _)) acc
  | φ :: ψ :: l, _, h, acc => by
    rw [build, parts_node, parts_build conj (ψ :: l) (List.cons_ne_nil _ _)
      (fun x hx => h x (.tail _ hx)), parts_leaf conj (h φ (.head _))]
    rfl

theorem parts_acc (conj : Bool) :
    ∀ (φ : Formula) (acc : List Formula), parts conj φ acc = parts conj φ [] ++ acc
  | .and p q, acc => by
    cases conj
    · rfl
    · simp only [parts, ite_true]
      rw [parts_acc true p, parts_acc true q, parts_acc true p (parts true q []),
        List.append_assoc]
  | .or p q, acc => by
    cases conj
    · simp only [parts, Bool.not_false, ite_true]
      rw [parts_acc false p, parts_acc false q, parts_acc false p (parts false q []),
        List.append_assoc]
    · rfl
  | .atom _ _, _ | .tt, _ | .ff, _ | .not _, _ | .iff _ _, _ => rfl

theorem isNode_parts (conj : Bool) :
    ∀ (φ : Formula) (acc : List Formula) (ψ : Formula), ψ ∈ parts conj φ acc →
      ψ ∈ acc ∨ isNode conj ψ = false
  | .and p q, acc, ψ, h => by
    cases conj
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl h
    · simp only [parts, ite_true] at h
      rcases isNode_parts true p _ ψ h with h | h
      · exact isNode_parts true q acc ψ h
      · exact .inr h
  | .or p q, acc, ψ, h => by
    cases conj
    · simp only [parts, Bool.not_false, ite_true] at h
      rcases isNode_parts false p _ ψ h with h | h
      · exact isNode_parts false q acc ψ h
      · exact .inr h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl h
  | .atom _ _, acc, ψ, h | .tt, acc, ψ, h | .ff, acc, ψ, h | .not _, acc, ψ, h
  | .iff _ _, acc, ψ, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (by cases conj <;> rfl)
    · exact .inl h

/-- The collect state of a chain, as lists: the literal entries and the other children
except `unit conj`, each in order of first occurrence. -/
structure Col where
  lits : List (ListPoly × SignSet)
  oth : List (Formula × Unit)

/-- Add a child to a collect state. -/
def Col.step (conj : Bool) (c : Col) : Formula → Col
  | .atom p k => ⟨KeySeq.pushL (comb conj) c.lits p (SignSet.ofCmp k), c.oth⟩
  | φ => if φ = unit conj then c else ⟨c.lits, KeySeq.pushL (fun a _ => a) c.oth φ ()⟩

/-- The children of the combined chain. -/
def Col.items (c : Col) : List Formula := c.lits.map (fun e => e.2.atom e.1) ++ c.oth.map (·.1)

/-- The combined chain. -/
def Col.out (conj : Bool) (c : Col) : Formula := join conj c.items

theorem Col.step_atom (conj : Bool) (c : Col) (p : ListPoly) (k : Cmp) :
    c.step conj (.atom p k) = ⟨KeySeq.pushL (comb conj) c.lits p (SignSet.ofCmp k), c.oth⟩ := rfl

theorem Col.step_other (conj : Bool) (c : Col) {φ : Formula} (h : isAtom φ = false) :
    c.step conj φ =
      if φ = unit conj then c else ⟨c.lits, KeySeq.pushL (fun a _ => a) c.oth φ ()⟩ := by
  cases φ <;> first | rfl | (simp [isAtom] at h)

theorem collect_other (conj : Bool) {φ : Formula} (h : isAtom φ = false) (i : Nat) (cs : List Formula)
    (t : Lits) (others : List Formula) :
    collect conj i (φ :: cs) t others =
      collect conj (i + 1) cs t (if others.any (· == φ) then others else φ :: others) := by
  cases φ <;> first | rfl | (simp [isAtom] at h)

theorem eq_of_pairwise_ne {α γ : Type} {f : α → γ} :
    ∀ {l : List α}, l.Pairwise (fun a b => f a ≠ f b) → ∀ {x y : α}, x ∈ l → y ∈ l →
      f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd e (h.1 y h2)
    · subst h2; exact absurd e.symm (h.1 x h1)
    · exact eq_of_pairwise_ne h.2 h1 h2 e

/-- `byPosition` of a sorted literal list is the strictly position-ordered list with the
same entries. -/
theorem byPosition_eq {L M : List Entry} (hL : Lits.Sorted L)
    (hM : M.Pairwise fun a b => a.1 < b.1) (h : ∀ e, e ∈ L ↔ e ∈ M) : byPosition L = M := by
  rw [byPosition_eq_byPositionImpl, byPositionImpl]
  have hperm := List.mergeSort_perm L (fun a b => decide (a.1 ≤ b.1))
  have hnd : L.Nodup := hL.imp fun {a b} hab e => by subst e; exact Lits.ne_of_lt hab rfl
  have hsorted := List.pairwise_mergeSort (le := fun a b : Entry => decide (a.1 ≤ b.1))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  have hM' : M.Pairwise fun a b => a.1 ≠ b.1 := hM.imp fun h => Nat.ne_of_lt h
  apply ListPoly.eq_of_pairwise (r := fun a b : Entry => a.1 < b.1)
    (fun a b h h' => by omega) _ hM
  · intro x; rw [hperm.mem_iff, h]
  · refine (hsorted.and (hperm.nodup_iff.mpr hnd)).imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨hab, hne⟩ := hab
    simp only [decide_eq_true_eq] at hab
    rcases Nat.lt_or_eq_of_le hab with hlt | heq
    · exact hlt
    · exact absurd (eq_of_pairwise_ne hM' ((h a).mp (hperm.mem_iff.mp ha))
        ((h b).mp (hperm.mem_iff.mp hb)) heq) hne

/-- The entries of the literal table after one literal, positioned. -/
theorem collect_lit (conj : Bool) (i : Nat) (t : Lits) (c : Col) (M : List Entry) (p : ListPoly)
    (s : SignSet) (h₁ : Lits.Sorted (t.toList [])) (h₂ : ∀ e, e ∈ t.toList [] ↔ e ∈ M)
    (h₃ : M.Pairwise (fun a b => a.1 < b.1)) (h₄ : ∀ e ∈ M, e.1 < i) (h₅ : c.lits = M.map (·.2))
    (h₆ : KeySeq.Distinct c.lits) :
    ∃ M' : List Entry, (∀ e, e ∈ (t.add conj i p s).toList [] ↔ e ∈ M') ∧
      M'.map (·.2) = KeySeq.pushL (comb conj) c.lits p s ∧
      M'.Pairwise (fun a b => a.1 < b.1) ∧ (∀ e ∈ M', e.1 < i + 1) := by
  have hdM : M.Pairwise fun a b => a.2.1 ≠ b.2.1 := by
    have := h₆; rw [h₅, KeySeq.Distinct, List.pairwise_map] at this; exact this
  have hadd := Lits.toList_add conj i p s t h₁
  cases hlk : c.lits.lookup p with
  | none =>
    have hno : ∀ e ∈ M, e.2.1 ≠ p := fun e he hp =>
      (KeySeq.lookup_none_iff.mp hlk) e.2 (by rw [h₅]; exact List.mem_map_of_mem he) hp
    refine ⟨M ++ [(i, p, s)], fun e => ?_, ?_, ?_, ?_⟩
    · rw [hadd, Lits.mem_insertList conj i p s (t.toList []) none h₁ (fun v => by
        constructor
        · intro h; exact nomatch h
        · intro hv; exact absurd rfl (hno _ ((h₂ _).mp hv)))]
      rw [List.mem_append, List.mem_singleton, h₂]
      obtain ⟨a, b, d⟩ := e
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨-, h⟩ | ⟨rfl, rfl, rfl⟩)
        · exact .inl h
        · exact .inr ⟨rfl, rfl, rfl⟩
      · rintro (h | ⟨rfl, rfl, rfl⟩)
        · exact .inl ⟨hno _ h, h⟩
        · exact .inr ⟨rfl, rfl, rfl⟩
    · simp only [KeySeq.pushL, hlk]
      rw [h₅, List.map_append, List.map_singleton]
    · rw [List.pairwise_append]
      refine ⟨h₃, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; exact h₄ a ha
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (h₄ e he)
      · rw [List.mem_singleton] at he; subst he; exact Nat.lt_succ_self i
  | some a =>
    have hpa : (p, a) ∈ c.lits := (KeySeq.lookup_some_iff h₆).mp hlk
    rw [h₅] at hpa
    obtain ⟨⟨j₀, p₀, a₀⟩, he₀, he₀2⟩ := List.mem_map.mp hpa
    simp only [Prod.mk.injEq] at he₀2
    obtain ⟨rfl, rfl⟩ := he₀2
    let g : Entry → Entry := fun e => if e.2.1 = p₀ then (e.1, p₀, comb conj e.2.2 s) else e
    have hg1 : ∀ e, (g e).1 = e.1 := fun e => by
      by_cases h : e.2.1 = p₀ <;> simp [g, h]
    have huniq : ∀ x ∈ M, x.2.1 = p₀ → x = (j₀, p₀, a₀) := fun x hx hp =>
      eq_of_pairwise_ne hdM hx he₀ hp
    refine ⟨M.map g, fun e => ?_, ?_, ?_, ?_⟩
    · rw [hadd, Lits.mem_insertList conj i p₀ s (t.toList []) (some (j₀, a₀)) h₁ (fun v => by
        rw [h₂]
        constructor
        · intro h; obtain rfl := Option.some.inj h; exact he₀
        · intro hv
          obtain ⟨v₁, v₂⟩ := v
          have := huniq _ hv rfl
          simp only [Prod.mk.injEq, true_and] at this
          rw [this.1, this.2])]
      rw [h₂, List.mem_map]
      obtain ⟨a, b, d⟩ := e
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨hb, h⟩ | ⟨hb, h1, h2⟩)
        · refine ⟨(a, b, d), h, ?_⟩
          simp [g, hb]
        · refine ⟨(j₀, p₀, a₀), he₀, ?_⟩
          rw [hb, h1, h2]
          simp [g, comb]
      · rintro ⟨⟨x, y, w⟩, hx, he⟩
        by_cases hy : y = p₀
        · have := huniq _ hx hy
          simp only [Prod.mk.injEq] at this
          simp only [g, hy, ite_true, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact .inr ⟨rfl, this.1, by rw [this.2.2]; rfl⟩
        · simp only [g, hy, ite_false, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact .inl ⟨hy, hx⟩
    · simp only [KeySeq.pushL, hlk]
      rw [h₅, List.map_map, List.map_map]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp_apply]
      by_cases he : e.2.1 = p₀
      · rw [KeySeq.bump_of_eq _ _ he]
        simp [g, he]
      · rw [KeySeq.bump_of_ne _ _ he]
        simp [g, he]
    · rw [List.pairwise_map]
      exact h₃.imp fun h => by rw [hg1, hg1]; exact h
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      rw [hg1]; exact Nat.lt_succ_of_lt (h₄ x hx)

/-- The other children after one child that is not an atom. -/
theorem collect_others (conj : Bool) (others : List Formula) (c : Col) {φ : Formula}
    (hφ : isAtom φ = false) (h₇ : others.reverse.filter (· != unit conj) = c.oth.map (·.1)) :
    (if others.any (· == φ) then others else φ :: others).reverse.filter (· != unit conj) =
      (c.step conj φ).oth.map (·.1) := by
  rw [Col.step_other conj c hφ]
  by_cases hu : φ = unit conj
  · rw [ite_eq_left hu]
    split
    · exact h₇
    · rw [List.reverse_cons, List.filter_append, h₇]
      simp [hu]
  · rw [ite_eq_right hu]
    have hiff : others.any (· == φ) = (c.oth.lookup φ).isSome := by
      rw [Bool.eq_iff_iff, List.any_eq_true, KeySeq.lookup_isSome_iff]
      constructor
      · rintro ⟨x, hx, he⟩
        have hx' : φ ∈ c.oth.map (·.1) := by
          rw [← h₇, List.mem_filter, List.mem_reverse]
          rw [beq_iff_eq] at he; subst he
          exact ⟨hx, by simpa using hu⟩
        obtain ⟨e, he₂, he₃⟩ := List.mem_map.mp hx'
        exact ⟨e, he₂, he₃⟩
      · rintro ⟨e, he, rfl⟩
        have : e.1 ∈ others.reverse.filter (· != unit conj) := by
          rw [h₇]; exact List.mem_map_of_mem he
        exact ⟨e.1, List.mem_reverse.mp (List.mem_filter.mp this).1, beq_iff_eq.mpr rfl⟩
    cases hl : c.oth.lookup φ with
    | none =>
      rw [hl] at hiff
      rw [ite_eq_right (by rw [hiff]; exact Bool.false_ne_true), List.reverse_cons, List.filter_append,
        h₇]
      simp only [KeySeq.pushL, hl, List.map_append, List.map_singleton]
      simp [hu]
    | some _ =>
      rw [hl] at hiff
      rw [ite_eq_left (by rw [hiff]; rfl), h₇]
      simp only [KeySeq.pushL, hl, List.map_map]
      apply List.map_congr_left
      intro e _
      exact (KeySeq.bump_fst _ _ _ e).symm

/-- The kernel collector, with the literal entries positioned by `M`, against `Col.step`. -/
theorem collect_col (conj : Bool) :
    ∀ (cs : List Formula) (i : Nat) (t : Lits) (others : List Formula) (c : Col) (M : List Entry),
      Lits.Sorted (t.toList []) → (∀ e, e ∈ t.toList [] ↔ e ∈ M) →
      M.Pairwise (fun a b => a.1 < b.1) → (∀ e ∈ M, e.1 < i) → c.lits = M.map (·.2) →
      KeySeq.Distinct c.lits → others.reverse.filter (· != unit conj) = c.oth.map (·.1) →
      ∃ M' : List Entry, Lits.Sorted ((collect conj i cs t others).1.toList []) ∧
        (∀ e, e ∈ (collect conj i cs t others).1.toList [] ↔ e ∈ M') ∧
        M'.Pairwise (fun a b => a.1 < b.1) ∧ (cs.foldl (Col.step conj) c).lits = M'.map (·.2) ∧
        (collect conj i cs t others).2.reverse.filter (· != unit conj) =
          (cs.foldl (Col.step conj) c).oth.map (·.1)
  | [], _, _, _, _, M, h₁, h₂, h₃, _, h₅, _, h₇ => ⟨M, h₁, h₂, h₃, h₅, h₇⟩
  | φ :: cs, i, t, others, c, M, h₁, h₂, h₃, h₄, h₅, h₆, h₇ => by
    rw [List.foldl_cons]
    cases hφ : isAtom φ
    · rw [collect_other conj hφ]
      refine collect_col conj cs (i + 1) t _ (c.step conj φ) M h₁ h₂ h₃
        (fun e he => Nat.lt_succ_of_lt (h₄ e he)) ?_ ?_ (collect_others conj others c hφ h₇)
      · rw [Col.step_other conj c hφ]; split
        · exact h₅
        · exact h₅
      · rw [Col.step_other conj c hφ]; split
        · exact h₆
        · exact h₆
    · obtain ⟨p, k, rfl⟩ : ∃ p k, φ = .atom p k := by
        cases φ <;> first | exact ⟨_, _, rfl⟩ | (simp [isAtom] at hφ)
      obtain ⟨M', hmem, hlits, hsorted, hbound⟩ :=
        collect_lit conj i t c M p (SignSet.ofCmp k) h₁ h₂ h₃ h₄ h₅ h₆
      have hs' : Lits.Sorted ((t.add conj i p (SignSet.ofCmp k)).toList []) := by
        rw [Lits.toList_add conj i p _ t h₁]; exact Lits.sorted_insertList _ _ _ _ _ h₁
      exact collect_col conj cs (i + 1) _ others (c.step conj (.atom p k)) M' hs' hmem hsorted
        hbound (by rw [Col.step_atom]; exact hlits.symm)
        (by rw [Col.step_atom]; exact KeySeq.distinct_pushL _ h₆ _ _)
        (by rw [Col.step_atom]; exact h₇)

/-- `combine` is the combined chain of the collect state. -/
theorem combine_eq_out (conj : Bool) (cs : List Formula) :
    combine conj cs = (cs.foldl (Col.step conj) ⟨[], []⟩).out conj := by
  rw [combine_eq_combineLits]
  obtain ⟨M', hs, hmem, hM', hlits, hoth⟩ := collect_col conj cs 0 .leaf [] ⟨[], []⟩ []
    (by simp [Lits.toList]) (by simp [Lits.toList]) List.Pairwise.nil (by simp) rfl
    List.Pairwise.nil rfl
  simp only [combineLits]
  rcases hc : collect conj 0 cs .leaf [] with ⟨t, o⟩
  rw [hc] at hs hmem hoth
  simp only at hs hmem hoth ⊢
  have hO : ((cs.foldl (Col.step conj) ⟨[], []⟩).oth.map (·.1)).filter (· != unit conj) =
      (cs.foldl (Col.step conj) ⟨[], []⟩).oth.map (·.1) := by
    rw [← hoth, List.filter_filter]
    apply List.filter_congr
    intro x _
    rw [Bool.and_self]
  have e1 : ∀ A : List Formula, join conj (A ++ o.reverse) =
      join conj (A ++ (cs.foldl (Col.step conj) ⟨[], []⟩).oth.map (·.1)) := fun A => by
    rw [← join_filter conj (A ++ o.reverse), ← join_filter conj (A ++ _), List.filter_append,
      List.filter_append, hoth, hO]
  rw [byPosition_eq hs hM' hmem, e1, Col.out, Col.items, hlits, List.map_map]
  rfl


theorem comb_zsign (conj : Bool) (b : SignSet) : comb conj (zsign conj) b = zsign conj := by
  cases conj <;> rfl

theorem comb_zsign' (conj : Bool) (a : SignSet) : comb conj a (zsign conj) = zsign conj := by
  cases conj <;> obtain ⟨_ | _, _ | _, _ | _⟩ := a <;> rfl

theorem comb_ne_usign (conj : Bool) {a : SignSet} (b : SignSet) (h : a ≠ usign conj) :
    comb conj a b ≠ usign conj := by
  revert h
  cases conj <;> obtain ⟨_ | _, _ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _, _ | _⟩ := b <;> decide

theorem ofCmp_ne_usign (conj : Bool) (k : Cmp) : SignSet.ofCmp k ≠ usign conj := by
  cases conj <;> cases k <;> decide

theorem atom_zsign (conj : Bool) (p : ListPoly) : (zsign conj).atom p = zero conj := by
  cases conj <;> rfl

theorem atom_of (conj : Bool) {s : SignSet} (h₁ : s ≠ zsign conj) (h₂ : s ≠ usign conj)
    (p : ListPoly) : ∃ k, s.atom p = .atom p k ∧ SignSet.ofCmp k = s := by
  cases conj <;> obtain ⟨_ | _, _ | _, _ | _⟩ := s <;>
    first | exact ⟨_, rfl, rfl⟩ | (simp [zsign, usign] at h₁ h₂)

theorem isConst_eq (conj : Bool) {φ : Formula} (h : isConst φ = true) :
    φ = unit conj ∨ φ = zero conj := by
  cases φ <;> cases conj <;> simp_all [isConst, unit, zero]

theorem build_node (conj : Bool) {l : List Formula} (h : 2 ≤ l.length) :
    ∃ a b, build conj l = node conj a b := by
  match l, h with
  | a :: b :: r, _ => exact ⟨a, build conj (b :: r), rfl⟩

theorem isNode_node {c conj : Bool} (h : c ≠ conj) (a b : Formula) :
    isNode conj (node c a b) = false ∧ isAtom (node c a b) = false ∧ node c a b ≠ unit conj := by
  cases c <;> cases conj <;> simp_all [isNode, isAtom, node, unit]

/-- `hashFormula` of the literal of an entry of the literal table. -/
def hashLit (e : ListPoly × SignSet) : UInt64 :=
  match e.2.neg, e.2.zero, e.2.pos with
  | false, false, false => 11
  | true, true, true => 7
  | false, true, false => mixHash (hash e.1) 1
  | true, false, true => mixHash (hash e.1) 2
  | true, false, false => mixHash (hash e.1) 3
  | true, true, false => mixHash (hash e.1) 4
  | false, false, true => mixHash (hash e.1) 5
  | false, true, true => mixHash (hash e.1) 6

theorem hashLit_eq (e : ListPoly × SignSet) : hashLit e = hashFormula (e.2.atom e.1) := by
  obtain ⟨p, ⟨_ | _, _ | _, _ | _⟩⟩ := e <;> rfl

/-- A formula with its hash and its node count, computed from those of its parts. -/
structure Key where
  h : UInt64
  f : Formula
  n : Nat
  deriving BEq, ReflBEq, LawfulBEq

instance : Hashable Key := ⟨Key.h⟩

/-- `φ` with its hash and its node count. -/
def key (φ : Formula) : Key := ⟨hashFormula φ, φ, Formula.nodeCount φ⟩

theorem key_inj (a b : Formula) (h : key a = key b) : a = b := congrArg Key.f h

/-- `φ` with its hash, except that an atom, which a chain keeps in its literal table,
gets none. -/
def leafKey (φ : Formula) : Key :=
  match φ with
  | .atom p c => ⟨0, .atom p c, 1⟩
  | φ => key φ

theorem leafKey_f (φ : Formula) : (leafKey φ).f = φ := by
  cases φ <;> rfl

theorem leafKey_good (φ : Formula) :
    isAtom (leafKey φ).f = false → leafKey φ = key (leafKey φ).f := by
  cases φ with
  | atom => intro h; simp [leafKey, isAtom] at h
  | _ => intro _; rfl

/-- `Formula.nodeCount` of `build conj l` from the node counts of `l`, read in order. -/
def countBuild : List Nat → Nat
  | [] => 1
  | x :: xs => xs.foldl (fun a y => a + 1 + y) x

theorem foldl_count (c : Nat) :
    ∀ (xs : List Nat) (b : Nat),
      xs.foldl (fun a y => a + 1 + y) (c + b) = c + xs.foldl (fun a y => a + 1 + y) b
  | [], _ => rfl
  | x :: xs, b => by
    simp only [List.foldl_cons]
    rw [show c + b + 1 + x = c + (b + 1 + x) by omega, foldl_count c xs]

theorem countBuild_map (conj : Bool) :
    ∀ l : List Formula, countBuild (l.map Formula.nodeCount) = Formula.nodeCount (build conj l)
  | [] => by cases conj <;> rfl
  | [_] => rfl
  | φ :: ψ :: l => by
    have ih := countBuild_map conj (ψ :: l)
    simp only [List.map_cons, countBuild, List.foldl_cons] at ih ⊢
    rw [show Formula.nodeCount φ + 1 + Formula.nodeCount ψ =
      (Formula.nodeCount φ + 1) + Formula.nodeCount ψ from rfl, foldl_count, ih, build]
    cases conj <;> simp [node, Formula.nodeCount] <;> omega

/-- `hashFormula` of `build conj l` from the hashes of `l`. -/
def hashBuild (conj : Bool) : List UInt64 → UInt64
  | [] => hashFormula (unit conj)
  | [x] => x
  | x :: y :: xs => mixHash (if conj then 17 else 19) (mixHash x (hashBuild conj (y :: xs)))

theorem hashBuild_map (conj : Bool) :
    ∀ l : List Formula, hashBuild conj (l.map hashFormula) = hashFormula (build conj l)
  | [] => rfl
  | [_] => rfl
  | φ :: ψ :: l => by
    have ih := hashBuild_map conj (ψ :: l)
    simp only [List.map_cons] at ih ⊢
    rw [hashBuild, ih, build]
    cases conj <;> rfl

theorem hashBuild_cons (conj : Bool) (x : UInt64) :
    ∀ {l : List UInt64}, l ≠ [] →
      hashBuild conj (x :: l) = mixHash (if conj then 17 else 19) (mixHash x (hashBuild conj l))
  | _ :: _, _ => rfl

/-- `hashBuild conj (xs.reverse ++ [h])`, folding from the right end of the list
(`hashBuildRev_eq`). -/
def hashBuildRev (conj : Bool) (h : UInt64) : List UInt64 → UInt64
  | [] => h
  | x :: xs => hashBuildRev conj (mixHash (if conj then 17 else 19) (mixHash x h)) xs

theorem hashBuild_last (conj : Bool) (x h : UInt64) : ∀ ys : List UInt64,
    hashBuild conj (ys ++ [mixHash (if conj then 17 else 19) (mixHash x h)]) =
      hashBuild conj (ys ++ [x, h])
  | [] => rfl
  | y :: ys => by
    simp only [List.cons_append]
    rw [hashBuild_cons conj y (by simp), hashBuild_cons conj y (by simp),
      hashBuild_last conj x h ys]

theorem hashBuildRev_eq (conj : Bool) :
    ∀ (xs : List UInt64) (h : UInt64), hashBuildRev conj h xs = hashBuild conj (xs.reverse ++ [h])
  | [], _ => rfl
  | x :: xs, h => by
    rw [hashBuildRev, hashBuildRev_eq conj xs, hashBuild_last]
    simp

/-- `hashBuild`, recursing natively over the first `k` hashes and folding the rest from the
right end (`hashBuildCut_eq`). -/
def hashBuildCut (conj : Bool) : Nat → List UInt64 → UInt64
  | _, [] => hashFormula (unit conj)
  | _, [x] => x
  | 0, x :: y :: xs =>
    match (x :: y :: xs).reverse with
    | [] => hashFormula (unit conj)
    | h :: rest => hashBuildRev conj h rest
  | k + 1, x :: y :: xs =>
    mixHash (if conj then 17 else 19) (mixHash x (hashBuildCut conj k (y :: xs)))

theorem hashBuildCut_eq (conj : Bool) :
    ∀ (k : Nat) (l : List UInt64), hashBuildCut conj k l = hashBuild conj l
  | _, [] | _, [_] => by simp only [hashBuildCut, hashBuild]
  | 0, x :: y :: xs => by
    rw [hashBuildCut]
    split
    · rename_i h; simp at h
    · rename_i h rest hr
      rw [hashBuildRev_eq, ← List.reverse_cons, ← hr, List.reverse_reverse]
  | k + 1, x :: y :: xs => by rw [hashBuildCut, hashBuildCut_eq conj k, hashBuild]

/-- `hashBuild` at bounded native stack (`hashBuild_eq_hashBuildImpl`). -/
@[inline] def hashBuildImpl (conj : Bool) (l : List UInt64) : UInt64 := hashBuildCut conj 64 l

@[csimp] theorem hashBuild_eq_hashBuildImpl : @hashBuild = @hashBuildImpl := by
  funext conj l; exact (hashBuildCut_eq conj 64 l).symm

/-- The compiled collect state of a chain (`St.col`): the literal table, the other
children with their hashes, and whether some literal's condition is `zsign conj`. -/
structure St where
  lits : KeySeq ListPoly SignSet
  oth : KeySeq Key Unit
  dead : Bool

namespace St

/-- No children. -/
def empty : St := ⟨.empty, .empty, false⟩

/-- The collect state as lists. -/
def col (s : St) : Col := ⟨s.lits.toList, s.oth.toList.map (KeySeq.mapKey Key.f)⟩

/-- `Col.step` on the compiled state, adding a child with its hash. -/
def stepKey (conj : Bool) (s : St) (k : Key) : St :=
  match k.f with
  | .atom p c =>
    let r := s.lits.push (comb conj) p (SignSet.ofCmp c)
    ⟨r.1, s.oth, s.dead || r.2 == zsign conj⟩
  | φ => if φ = unit conj then s else ⟨s.lits, (s.oth.push (fun a _ => a) k ()).1, s.dead⟩

/-- `Col.step` on the compiled state. -/
def step (conj : Bool) (s : St) (φ : Formula) : St := s.stepKey conj (key φ)

/-- The children of `a` followed by those of `b`. -/
def merge (conj : Bool) (a b : St) : St :=
  let r := KeySeq.merge (comb conj) (· == zsign conj) a.lits b.lits a.dead b.dead
  ⟨r.1, (KeySeq.merge (fun x _ => x) (fun _ => false) a.oth b.oth false false).1, r.2⟩

/-- Whether the combined chain is `zero conj`. -/
def absorbed (conj : Bool) (s : St) : Bool := s.dead || s.oth.contains (key (zero conj))

/-- The combined chain. -/
def out (conj : Bool) (s : St) : Formula := s.col.out conj

/-- The hashes of the children of the combined chain. -/
def hashes (s : St) : List UInt64 :=
  s.lits.toList.map hashLit ++ s.oth.toList.map (·.1.h)

/-- The node counts of the children of the combined chain. -/
def counts (s : St) : List Nat :=
  s.lits.toList.map (fun _ => 1) ++ s.oth.toList.map (·.1.n)

/-- The combined chain with its hash and its node count. -/
def outKey (conj : Bool) (s : St) : Key :=
  let ls := s.lits.toList
  let os := s.oth.toList
  ⟨hashBuild conj (ls.map hashLit ++ os.map (·.1.h)),
    join conj (ls.map (fun e => e.2.atom e.1) ++ os.map (·.1.f)),
    countBuild (ls.map (fun _ => 1) ++ os.map (·.1.n))⟩

/-- The invariant of a collect state of the connective `conj`. -/
structure Inv (conj : Bool) (s : St) : Prop where
  lits : s.lits.WF
  oth : s.oth.WF
  dead : s.dead = KeySeq.anyVal (· == zsign conj) s.lits.toList
  sign : ∀ e ∈ s.lits.toList, e.2 ≠ usign conj
  item : ∀ e ∈ s.oth.toList,
    e.1 = key e.1.f ∧ e.1.f ≠ unit conj ∧ isAtom e.1.f = false ∧ isNode conj e.1.f = false

/-- A state whose combined chain is a node of the connective. -/
def Good (conj : Bool) (s : St) : Prop :=
  s.Inv conj ∧ s.absorbed conj = false ∧ 2 ≤ s.lits.size + s.oth.size

end St

/-- A simplified formula with its hash, or a chain still in its collect state. -/
inductive Res where
  | done (k : Key)
  | pend (conj : Bool) (s : St)

/-- The simplified formula. -/
def Res.toF : Res → Formula
  | .done k => k.f
  | .pend conj s => s.out conj

/-- The invariant of a result. -/
def Res.Good : Res → Prop
  | .done k => isAtom k.f = false → k = key k.f
  | .pend conj s => s.Good conj

/-- Whether a result is `unit conj`. -/
def Res.isUnit (conj : Bool) : Res → Bool
  | .done k => decide (k.f = unit conj)
  | .pend .. => false

/-- The only child of a chain that is not `unit conj`, when it is a chain of the other
connective. -/
def solo (conj : Bool) : List Res → Option Res
  | [] => none
  | .done k :: rs => if k.f = unit conj then solo conj rs else none
  | .pend c x :: rs => if c ≠ conj ∧ rs.all (Res.isUnit conj) then some (.pend c x) else none

/-- Add a simplified child to the collect state of a chain. -/
def absorb (conj : Bool) (s : St) : Res → St
  | .pend c x => if c = conj then s.merge conj x else s.stepKey conj (x.outKey c)
  | .done k =>
    if isNode conj k.f then (parts conj k.f []).foldl (St.step conj) s else s.stepKey conj k

/-- The result of a chain from its collect state. -/
def finish (conj : Bool) (s : St) : Res :=
  if s.absorbed conj then .done (key (zero conj))
  else if s.lits.size + s.oth.size ≤ 1 then .done (s.outKey conj)
  else .pend conj s

/-- `combine` of the simplified children of a chain. -/
def chainImpl (conj : Bool) (rs : List Res) : Res :=
  match solo conj rs with
  | some r => r
  | none => finish conj (rs.foldl (absorb conj) St.empty)

/-- A compiled copy of `go`, for formulas of at most `small` nodes: compiled code calling
`go` itself would run `goC` (`go_eq_goC`). -/
def goShort : Nat → Bool → Formula → Formula
  | 0, pos, φ => if pos then φ else mkNot φ
  | _ + 1, pos, .atom p c => literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)
  | _ + 1, pos, .tt => if pos then .tt else .ff
  | _ + 1, pos, .ff => if pos then .ff else .tt
  | fuel + 1, pos, .not p => goShort fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    let cs := chain pos pos (.and p q) []
    bif cs.any (fun c => isIff c.2) then expandChain pos (cs.map fun c => goShort fuel c.1 c.2)
    else combine pos (cs.foldr (fun c acc => parts pos (goShort fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .or p q =>
    let cs := chain (!pos) pos (.or p q) []
    bif cs.any (fun c => isIff c.2) then expandChain (!pos) (cs.map fun c => goShort fuel c.1 c.2)
    else combine (!pos) (cs.foldr (fun c acc => parts (!pos) (goShort fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .iff p q => joinIff (goShort fuel) pos p q

theorem goShort_eq : ∀ (fuel : Nat) (pos : Bool) (φ : Formula), goShort fuel pos φ = go fuel pos φ
  | 0, _, _ | _ + 1, _, .atom _ _ | _ + 1, _, .tt | _ + 1, _, .ff => rfl
  | fuel + 1, pos, .not p => by rw [goShort, go]; exact goShort_eq fuel (!pos) p
  | fuel + 1, pos, .iff p q => by
    rw [goShort, go]
    have : goShort fuel = go fuel := funext fun c => funext fun φ => goShort_eq fuel c φ
    rw [this]
  | fuel + 1, pos, .and p q | fuel + 1, pos, .or p q => by
    rw [goShort, go]
    have : goShort fuel = go fuel := funext fun c => funext fun φ => goShort_eq fuel c φ
    simp only [this]

/-- The number of nodes up to which `goC` runs `goShort`, whose chains are collected as
lists, cheaper than collect states at that size. -/
def small : Nat := 64

/-- The budget `n` less the nodes of `φ`, or `none` if `φ` has more than `n`, after visiting
at most `n` of them. -/
def fits : Nat → Formula → Option Nat
  | 0, _ => none
  | n + 1, .atom _ _ | n + 1, .tt | n + 1, .ff => some n
  | n + 1, .not p => fits n p
  | n + 1, .and p q | n + 1, .or p q | n + 1, .iff p q =>
    match fits n p with
    | some m => fits m q
    | none => none

/-- The key of a result's formula (`Res.keyOf_eq`): an atom's is computed, a chain's comes
from the hashes of its children. -/
def Res.keyOf : Res → Key
  | .done k => if isAtom k.f then key k.f else k
  | .pend conj s => s.outKey conj

/-- `pick` on a result, which it keeps unless `pick` chooses an expansion. -/
def pickRes (r : Res) : Res :=
  if expandable r.toF then
    let w := pick r.toF
    if w == r.toF then r else .done (key w)
  else r

/-- `iffClose` on results. A biconditional of two results is hashed and counted from their
keys. -/
def iffCloseRes (a b : Res) : Res :=
  match b.toF with
  | .tt => a
  | .ff => .done (key (neg a.toF))
  | _ =>
    let ka := a.keyOf
    let kb := b.keyOf
    pickRes (.done ⟨mixHash 23 (mixHash ka.h kb.h), .iff a.toF b.toF, 1 + ka.n + kb.n⟩)

/-- Whether a result is a constant, without building a collect state's chain (a chain in
its collect state has at least two children, so it is never a constant). -/
def Res.isConst : Res → Bool
  | .done k => Simplify.isConst k.f
  | .pend .. => false

/-- `iffOpen` on results. -/
def iffOpenRes (f : Bool → Formula → Res) (pos : Bool) (q : Formula) (a : Res) : Res :=
  if a.isConst then f (constPos pos a.toF) q else iffCloseRes a (f pos q)

/-- `joinIff` on results. -/
def joinIffRes (f : Bool → Formula → Res) (pos : Bool) (p q : Formula) : Res :=
  if isConst p then f (constPos pos p) q
  else if isConst q then f (constPos pos q) p
  else iffOpenRes f pos q (f true p)

/-- `isNode conj` of a result, without building a collect state's chain. -/
def Res.isNodeOf (conj : Bool) : Res → Bool
  | .done k => isNode conj k.f
  | .pend c _ => c == conj

/-- `expandable` of a result: a collect state's chain is not a biconditional. -/
def Res.expandable : Res → Bool
  | .done k => Simplify.expandable k.f
  | .pend .. => false

/-- `expand dnf` of a result. -/
def Res.expand (dnf : Bool) : Res → Res
  | .done k =>
    if Simplify.expandable k.f then .done (key (Simplify.expand dnf k.f)) else .done k
  | r => r

/-- The node count of a result's formula, without building a collect state's chain. -/
def Res.count : Res → Nat
  | .done k => if isAtom k.f then Formula.nodeCount k.f else k.n
  | .pend _ s => countBuild s.counts

/-- `smaller` of two results, compared by their node counts. -/
def Res.smaller (a b : Res) : Res := if b.count ≤ a.count then b else a

/-- The chain of the connective `conj` from its simplified children `rs`, `iff` telling
whether a child was a biconditional: `expandChain` on the collect states of the chain and of
its two expansions, compared by the node counts of their keys. -/
def chainArm (conj iff : Bool) (rs : List Res) : Res :=
  if iff && !rs.any (Res.isNodeOf conj) && rs.any Res.expandable then
    (chainImpl conj rs).smaller (chainImpl conj (rs.map (Res.expand false))) |>.smaller
      (chainImpl conj (rs.map (Res.expand true)))
  else chainImpl conj rs

/-- `go`, returning chains that may still grow as collect states. -/
def goImpl : Nat → Bool → Formula → Res
  | 0, pos, φ => .done (key (if pos then φ else mkNot φ))
  | _ + 1, pos, .atom p c =>
    .done (leafKey (literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)))
  | _ + 1, pos, .tt => .done (key (if pos then .tt else .ff))
  | _ + 1, pos, .ff => .done (key (if pos then .ff else .tt))
  | fuel + 1, pos, .not p => goImpl fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    if (fits small (.and p q)).isSome then .done (key (goShort (fuel + 1) pos (.and p q))) else
    let cs := chain pos pos (.and p q) []
    chainArm pos (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)
  | fuel + 1, pos, .or p q =>
    if (fits small (.or p q)).isSome then .done (key (goShort (fuel + 1) pos (.or p q))) else
    let cs := chain (!pos) pos (.or p q) []
    chainArm (!pos) (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)
  | fuel + 1, pos, .iff p q => joinIffRes (goImpl fuel) pos p q

/-- Pending work of `goImplGo`: a formula to simplify with its fuel and polarity; the `n`
simplified children on top of the result list to combine as a chain; or the remaining steps
of a biconditional, after its left operand (`iffL`, the right operand `q` still to visit)
and after both (`iffR`, the left result `a`). -/
inductive Frame where
  | visit (fuel : Nat) (pos : Bool) (φ : Formula)
  | close (conj iff : Bool) (n : Nat)
  | iffL (fuel : Nat) (pos : Bool) (q : Formula)
  | iffR (a : Res)

/-- A bound on the steps `goImplGo` takes for one pending item. -/
noncomputable def Frame.cost : Frame → Nat
  | .visit _ _ φ => 3 * sizeOf φ
  | .iffL _ _ q => 3 * sizeOf q + 2
  | .close _ _ _ | .iffR _ => 1

/-- The frames visiting the children `cs` of a chain with fuel `fuel`. -/
def visits (fuel : Nat) (cs : List (Bool × Formula)) : List Frame :=
  cs.map fun c => .visit fuel c.1 c.2

theorem visits_cost (fuel : Nat) (cs : List (Bool × Formula)) :
    ((visits fuel cs).map Frame.cost).sum = 3 * (cs.map fun c => sizeOf c.2).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [visits, List.map_cons, List.sum_cons, Frame.cost] at ih ⊢; omega

theorem chain_and_lt (pos : Bool) (p q : Formula) :
    ((chain pos pos (.and p q) []).map fun c => sizeOf c.2).sum < sizeOf (Kernel.Body.and p q) := by
  have h₁ := chain_size pos pos q []
  have h₂ := chain_size pos pos p (chain pos pos q [])
  rw [chain]; split
  · simp only [List.map_nil, List.sum_nil, Kernel.Body.and.sizeOf_spec] at h₁ h₂ ⊢; omega
  · rename_i h; simp at h

theorem chain_or_lt (pos : Bool) (p q : Formula) :
    ((chain (!pos) pos (.or p q) []).map fun c => sizeOf c.2).sum < sizeOf (Kernel.Body.or p q) := by
  have h₁ := chain_size (!pos) pos q []
  have h₂ := chain_size (!pos) pos p (chain (!pos) pos q [])
  rw [chain]; split
  · simp only [List.map_nil, List.sum_nil, Kernel.Body.or.sizeOf_spec] at h₁ h₂ ⊢; omega
  · rename_i h; cases pos <;> simp at h

/-- The first `n` entries of `xs`, reversed onto `acc`, and the rest of `xs` (`popN_eq`).
Moving the entries keeps a uniquely held collect state unshared, so `chainImpl` updates it
in place. -/
def popN {α : Type} : Nat → List α → List α → List α × List α
  | n + 1, x :: xs, acc => popN n xs (x :: acc)
  | _, xs, acc => (acc, xs)

theorem popN_eq {α : Type} : ∀ (n : Nat) (xs acc : List α),
    popN n xs acc = ((xs.take n).reverse ++ acc, xs.drop n)
  | 0, _, _ => by simp [popN]
  | _ + 1, [], _ => by simp [popN]
  | n + 1, x :: xs, acc => by rw [popN, popN_eq n xs]; simp

/-- `goImpl` over the pending work `todo` onto the results `rs`, at constant native stack
(`goImplGo_visit`). -/
def goImplGo : List Frame → List Res → Res
  | [], [] => .done (key .tt)
  | [], r :: _ => r
  | .visit 0 pos φ :: todo, rs => goImplGo todo (.done (key (if pos then φ else mkNot φ)) :: rs)
  | .visit (_ + 1) pos (.atom p c) :: todo, rs =>
    goImplGo todo
      (.done (leafKey (literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl))) :: rs)
  | .visit (_ + 1) pos .tt :: todo, rs => goImplGo todo (.done (key (if pos then .tt else .ff)) :: rs)
  | .visit (_ + 1) pos .ff :: todo, rs => goImplGo todo (.done (key (if pos then .ff else .tt)) :: rs)
  | .visit (fuel + 1) pos (.not p) :: todo, rs => goImplGo (.visit fuel (!pos) p :: todo) rs
  | .visit (fuel + 1) pos (.and p q) :: todo, rs =>
    if (fits small (.and p q)).isSome then
      goImplGo todo (.done (key (goShort (fuel + 1) pos (.and p q))) :: rs)
    else
      let cs := chain pos pos (.and p q) []
      have := chain_and_lt pos p q
      goImplGo (visits fuel cs ++ .close pos (cs.any fun c => isIff c.2) cs.length :: todo) rs
  | .visit (fuel + 1) pos (.or p q) :: todo, rs =>
    if (fits small (.or p q)).isSome then
      goImplGo todo (.done (key (goShort (fuel + 1) pos (.or p q))) :: rs)
    else
      let cs := chain (!pos) pos (.or p q) []
      have := chain_or_lt pos p q
      goImplGo (visits fuel cs ++ .close (!pos) (cs.any fun c => isIff c.2) cs.length :: todo) rs
  | .visit (fuel + 1) pos (.iff p q) :: todo, rs =>
    if isConst p then goImplGo (.visit fuel (constPos pos p) q :: todo) rs
    else if isConst q then goImplGo (.visit fuel (constPos pos q) p :: todo) rs
    else goImplGo (.visit fuel true p :: .iffL fuel pos q :: todo) rs
  | .iffL fuel pos q :: todo, a :: rs =>
    if a.isConst then goImplGo (.visit fuel (constPos pos a.toF) q :: todo) rs
    else goImplGo (.visit fuel pos q :: .iffR a :: todo) rs
  | .iffL _ _ _ :: todo, [] => goImplGo todo []
  | .iffR a :: todo, b :: rs => goImplGo todo (iffCloseRes a b :: rs)
  | .iffR _ :: todo, [] => goImplGo todo []
  | .close conj iff n :: todo, rs =>
    let (cs, rs) := popN n rs []
    goImplGo todo (chainArm conj iff cs :: rs)
termination_by todo => (todo.map Frame.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp only [visits_cost, Frame.cost, Kernel.Body.not.sizeOf_spec,
    Kernel.Body.iff.sizeOf_spec] at *
  all_goals first | omega | exact Nat.mul_pos (by decide) (Formula.sizeOf_pos _)

theorem goImplGo_visit : ∀ (fuel : Nat) (pos : Bool) (φ : Formula) (todo : List Frame)
    (rs : List Res), goImplGo (.visit fuel pos φ :: todo) rs = goImplGo todo (goImpl fuel pos φ :: rs)
  | 0, _, _, _, _ => by rw [goImplGo, goImpl]
  | _ + 1, _, .atom _ _, _, _ | _ + 1, _, .tt, _, _ | _ + 1, _, .ff, _, _ => by
    rw [goImplGo, goImpl]
  | fuel + 1, pos, .not p, todo, rs => by rw [goImplGo, goImplGo_visit fuel, goImpl]
  | fuel + 1, pos, .iff p q, todo, rs => by
    rw [goImplGo, goImpl]
    unfold joinIffRes
    by_cases hp : isConst p
    · simp only [hp, ↓reduceIte]; rw [goImplGo_visit fuel]
    by_cases hq : isConst q
    · simp only [hp, hq, ↓reduceIte, Bool.false_eq_true]; rw [goImplGo_visit fuel]
    simp only [hp, hq, ↓reduceIte, Bool.false_eq_true]
    rw [goImplGo_visit fuel, goImplGo]
    unfold iffOpenRes
    by_cases ha : (goImpl fuel true p).isConst
    · simp only [ha, ↓reduceIte]; rw [goImplGo_visit fuel]
    · simp only [ha, ↓reduceIte, Bool.false_eq_true]; rw [goImplGo_visit fuel, goImplGo]
  | fuel + 1, pos, .and p q, todo, rs => by
    rw [goImplGo, goImpl]; split
    · rfl
    · rw [visits_go fuel (goImplGo_visit fuel), goImplGo]
      simp only [popN_eq, List.append_nil]
      congr 2
      · rw [List.take_left' (by simp), List.reverse_reverse]
      · rw [List.drop_left' (by simp)]
  | fuel + 1, pos, .or p q, todo, rs => by
    rw [goImplGo, goImpl]; split
    · rfl
    · rw [visits_go fuel (goImplGo_visit fuel), goImplGo]
      simp only [popN_eq, List.append_nil]
      congr 2
      · rw [List.take_left' (by simp), List.reverse_reverse]
      · rw [List.drop_left' (by simp)]
where
  visits_go (fuel : Nat)
      (ih : ∀ (pos : Bool) (φ : Formula) (todo : List Frame) (rs : List Res),
        goImplGo (.visit fuel pos φ :: todo) rs = goImplGo todo (goImpl fuel pos φ :: rs)) :
      ∀ (cs : List (Bool × Formula)) (todo : List Frame) (rs : List Res),
        goImplGo (visits fuel cs ++ todo) rs =
          goImplGo todo ((cs.map fun c => goImpl fuel c.1 c.2).reverse ++ rs)
    | [], _, _ => rfl
    | c :: cs, todo, rs => by
      simp only [visits, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc]
      rw [ih]; exact visits_go fuel ih cs todo _

/-- `goImpl`, recursing natively with at most `k` calls pending, tail calls not counted, and
handing the formulas beyond that to `goImplGo` (`goImplCut_eq`). -/
def goImplCut : Nat → Nat → Bool → @& Formula → Res
  | 0, fuel, pos, φ => goImplGo [.visit fuel pos φ] []
  | _ + 1, 0, pos, φ => .done (key (if pos then φ else mkNot φ))
  | _ + 1, _ + 1, pos, .atom p c =>
    .done (leafKey (literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)))
  | _ + 1, _ + 1, pos, .tt => .done (key (if pos then .tt else .ff))
  | _ + 1, _ + 1, pos, .ff => .done (key (if pos then .ff else .tt))
  | k + 1, fuel + 1, pos, .not p => goImplCut (k + 1) fuel (!pos) p
  | k + 1, fuel + 1, pos, .and p q =>
    if (fits small (.and p q)).isSome then .done (key (goShort (fuel + 1) pos (.and p q))) else
    let cs := chain pos pos (.and p q) []
    chainArm pos (cs.any fun c => isIff c.2) (cs.map fun c => goImplCut k fuel c.1 c.2)
  | k + 1, fuel + 1, pos, .or p q =>
    if (fits small (.or p q)).isSome then .done (key (goShort (fuel + 1) pos (.or p q))) else
    let cs := chain (!pos) pos (.or p q) []
    chainArm (!pos) (cs.any fun c => isIff c.2) (cs.map fun c => goImplCut k fuel c.1 c.2)
  | k + 1, fuel + 1, pos, .iff p q => joinIffRes (goImplCut k fuel) pos p q

theorem goImplCut_eq : ∀ (k fuel : Nat) (pos : Bool) (φ : Formula),
    goImplCut k fuel pos φ = goImpl fuel pos φ
  | 0, fuel, pos, φ => by rw [goImplCut, goImplGo_visit, goImplGo]
  | _ + 1, 0, _, _ | _ + 1, _ + 1, _, .atom _ _ | _ + 1, _ + 1, _, .tt
  | _ + 1, _ + 1, _, .ff => by rw [goImplCut, goImpl]
  | k + 1, fuel + 1, pos, .not p => by rw [goImplCut, goImpl, goImplCut_eq (k + 1) fuel]
  | k + 1, fuel + 1, pos, .iff p q | k + 1, fuel + 1, pos, .and p q
  | k + 1, fuel + 1, pos, .or p q => by
    rw [goImplCut, goImpl]
    have : goImplCut k fuel = goImpl fuel := funext fun c => funext fun φ => goImplCut_eq k fuel c φ
    simp only [this]

/-- `goImpl` at bounded native stack (`goImpl_eq_goImplRun`). -/
@[inline] def goImplRun (fuel : Nat) (pos : Bool) (φ : Formula) : Res := goImplCut 64 fuel pos φ

@[csimp] theorem goImpl_eq_goImplRun : @goImpl = @goImplRun := by
  funext fuel pos φ; exact (goImplCut_eq 64 fuel pos φ).symm

/-- `go` by `goShort` on a formula of at most `small` nodes, otherwise by `goImpl`
(`go_eq_goC`). -/
def goC (fuel : Nat) (pos : Bool) (φ : Formula) : Formula :=
  if (fits small φ).isSome then goShort fuel pos φ else (goImpl fuel pos φ).toF

theorem St.step_other (conj : Bool) (s : St) {φ : Formula} (h : isAtom φ = false) :
    s.step conj φ =
      if φ = unit conj then s else ⟨s.lits, (s.oth.push (fun a _ => a) (key φ) ()).1, s.dead⟩ := by
  cases φ <;> first | rfl | (simp [isAtom] at h)

theorem St.stepKey_eq (conj : Bool) (s : St) {k : Key} (hk : isAtom k.f = false → k = key k.f) :
    s.stepKey conj k = s.step conj k.f := by
  cases ha : isAtom k.f
  · rw [St.step, ← hk ha]
  · obtain ⟨h, f⟩ := k
    cases f <;> first | rfl | (simp [isAtom] at ha)

theorem unkey (L : List (Formula × Unit)) :
    (L.map (KeySeq.mapKey key)).map (KeySeq.mapKey Key.f) = L := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [List.map_cons, List.map_cons, ih]; rfl

theorem St.oth_eq {s : St} (hs : s.Inv conj) : s.oth.toList = s.col.oth.map (KeySeq.mapKey key) := by
  show s.oth.toList = (s.oth.toList.map (KeySeq.mapKey Key.f)).map (KeySeq.mapKey key)
  rw [List.map_map]
  conv => lhs; rw [← List.map_id s.oth.toList]
  apply List.map_congr_left
  intro e he
  show e = (key e.1.f, e.2)
  rw [← (hs.item e he).1]

theorem St.item_col {s : St} (hs : s.Inv conj) :
    ∀ e ∈ s.col.oth, e.1 ≠ unit conj ∧ isAtom e.1 = false ∧ isNode conj e.1 = false := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact (hs.item e' he').2

theorem St.distinct_oth {s : St} (hs : s.Inv conj) : KeySeq.Distinct s.col.oth :=
  KeySeq.distinct_of_map (g := key) (by rw [← St.oth_eq hs]; exact KeySeq.distinct_toList hs.oth)

theorem St.hashes_eq {s : St} (hs : s.Inv conj) : s.hashes = s.col.items.map hashFormula := by
  simp only [St.hashes, St.col, Col.items, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun e _ => hashLit_eq e
  apply List.map_congr_left
  intro e he
  exact congrArg Key.h (hs.item e he).1

theorem nodeCount_lit (e : ListPoly × SignSet) : Formula.nodeCount (e.2.atom e.1) = 1 := by
  obtain ⟨p, ⟨_ | _, _ | _, _ | _⟩⟩ := e <;> rfl

theorem St.counts_eq {s : St} (hs : s.Inv conj) :
    s.counts = s.col.items.map Formula.nodeCount := by
  simp only [St.counts, St.col, Col.items, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun e _ => (nodeCount_lit e).symm
  apply List.map_congr_left
  intro e he
  exact congrArg Key.n (hs.item e he).1

theorem St.outKey_f (conj : Bool) (s : St) : (s.outKey conj).f = s.out conj := by
  simp only [St.outKey, St.out, St.col, Col.out, Col.items, List.map_map]
  rfl

theorem St.outKey_good {s : St} (hs : s.Inv conj) (hb : s.out conj = build conj s.col.items) :
    s.outKey conj = key (s.outKey conj).f := by
  rw [St.outKey_f]
  show (⟨hashBuild conj s.hashes, (s.outKey conj).f, countBuild s.counts⟩ : Key) = _
  rw [St.outKey_f, St.hashes_eq hs, hashBuild_map, St.counts_eq hs, countBuild_map conj, hb]
  rfl

theorem join_short (conj : Bool) : ∀ l : List Formula, l.length ≤ 1 → join conj l = build conj l
  | [], _ => by cases conj <;> rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

theorem St.inv_empty (conj : Bool) : St.empty.Inv conj where
  lits := KeySeq.wf_empty
  oth := KeySeq.wf_empty
  dead := by simp only [St.empty, KeySeq.toList_empty]; rfl
  sign := by simp [St.empty, KeySeq.toList_empty]
  item := by simp [St.empty, KeySeq.toList_empty]

theorem St.col_empty : St.empty.col = ⟨[], []⟩ := by
  simp only [St.col, St.empty, KeySeq.toList_empty, List.map_nil]

theorem St.step_spec (conj : Bool) {s : St} (hs : s.Inv conj) {ψ : Formula}
    (hn : isNode conj ψ = false) :
    (s.step conj ψ).Inv conj ∧ (s.step conj ψ).col = s.col.step conj ψ := by
  cases ha : isAtom ψ
  · rw [St.step_other conj s ha, Col.step_other conj s.col ha]
    by_cases hu : ψ = unit conj
    · rw [ite_eq_left hu, ite_eq_left hu]; exact ⟨hs, rfl⟩
    · rw [ite_eq_right hu, ite_eq_right hu]
      obtain ⟨w, ht, -⟩ := KeySeq.push_spec (fun a _ => a) hs.oth (key ψ) ()
      refine ⟨⟨hs.lits, w, hs.dead, hs.sign, ?_⟩, ?_⟩
      · show ∀ e ∈ (s.oth.push (fun a _ => a) (key ψ) ()).1.toList, _
        rw [ht]
        exact KeySeq.forall_pushL _ (fun e => e.1 = key e.1.f ∧ e.1.f ≠ unit conj ∧
          isAtom e.1.f = false ∧ isNode conj e.1.f = false) (fun _ _ _ h _ => h) hs.item
          (key ψ) () ⟨rfl, hu, ha, hn⟩
      · show (⟨s.lits.toList, (s.oth.push (fun a _ => a) (key ψ) ()).1.toList.map
          (KeySeq.mapKey Key.f)⟩ : Col) = _
        rw [ht, St.oth_eq hs, KeySeq.pushL_map key_inj, unkey]; rfl
  · obtain ⟨p, k, rfl⟩ : ∃ p k, ψ = .atom p k := by
      cases ψ <;> first | exact ⟨_, _, rfl⟩ | (simp [isAtom] at ha)
    obtain ⟨w, ht, hv⟩ := KeySeq.push_spec (comb conj) hs.lits p (SignSet.ofCmp k)
    refine ⟨⟨w, hs.oth, ?_, ?_, hs.item⟩, ?_⟩
    · show (s.dead || (s.lits.push (comb conj) p (SignSet.ofCmp k)).2 == zsign conj) =
        KeySeq.anyVal _ (s.lits.push (comb conj) p (SignSet.ofCmp k)).1.toList
      rw [ht, KeySeq.anyVal_pushL _ _ (fun a b h => by
          rw [beq_iff_eq] at h ⊢; rw [h, comb_zsign]) (KeySeq.distinct_toList hs.lits),
        ← hs.dead, hv]
    · show ∀ e ∈ (s.lits.push (comb conj) p (SignSet.ofCmp k)).1.toList, _
      rw [ht]
      exact KeySeq.forall_pushL _ (fun e => e.2 ≠ usign conj)
        (fun _ _ b h _ => comb_ne_usign conj b h) hs.sign p _ (ofCmp_ne_usign conj k)
    · show (⟨(s.lits.push (comb conj) p (SignSet.ofCmp k)).1.toList,
        s.oth.toList.map (KeySeq.mapKey Key.f)⟩ : Col) = _
      rw [ht]; rfl

theorem St.steps_spec (conj : Bool) :
    ∀ (l : List Formula) {s : St}, s.Inv conj → (∀ ψ ∈ l, isNode conj ψ = false) →
      (l.foldl (St.step conj) s).Inv conj ∧
        (l.foldl (St.step conj) s).col = l.foldl (Col.step conj) s.col
  | [], _, hs, _ => ⟨hs, rfl⟩
  | ψ :: l, s, hs, hl => by
    obtain ⟨w, hc⟩ := St.step_spec conj hs (hl ψ (.head _))
    obtain ⟨w', hc'⟩ := St.steps_spec conj l w fun x hx => hl x (.tail _ hx)
    refine ⟨w', ?_⟩
    rw [List.foldl_cons, hc', hc, List.foldl_cons]

theorem anyVal_false {κ β : Type} [BEq κ] (l : List (κ × β)) :
    KeySeq.anyVal (fun _ => false) l = false := by
  simp [KeySeq.anyVal]

theorem St.merge_spec (conj : Bool) {a b : St} (ha : a.Inv conj) (hb : b.Inv conj) :
    (a.merge conj b).Inv conj ∧ (a.merge conj b).col =
      ⟨KeySeq.mergeL (comb conj) a.col.lits b.col.lits,
        KeySeq.mergeL (fun x _ => x) a.col.oth b.col.oth⟩ := by
  have habs : ∀ x y : SignSet, (x == zsign conj) = true → (comb conj x y == zsign conj) = true :=
    fun x y h => by rw [beq_iff_eq] at h ⊢; rw [h, comb_zsign]
  have habs' : ∀ x y : SignSet, (x == zsign conj) = true → (comb conj y x == zsign conj) = true :=
    fun x y h => by rw [beq_iff_eq] at h ⊢; rw [h, comb_zsign']
  obtain ⟨w₁, t₁, v₁⟩ := KeySeq.merge_spec (comb conj) (· == zsign conj) habs habs' ha.lits
    hb.lits ha.dead hb.dead
  obtain ⟨w₂, t₂, -⟩ := KeySeq.merge_spec (fun x _ => x) (fun _ : Unit => false)
    (fun _ _ h => h) (fun _ _ h => h) ha.oth hb.oth (anyVal_false _).symm (anyVal_false _).symm
  refine ⟨⟨w₁, w₂, v₁, ?_, ?_⟩, ?_⟩
  · show ∀ e ∈ (KeySeq.merge (comb conj) (· == zsign conj) a.lits b.lits a.dead b.dead).1.toList, _
    rw [t₁]
    exact KeySeq.forall_mergeL _ (fun e => e.2 ≠ usign conj)
      (fun _ _ y h _ => comb_ne_usign conj y h) (KeySeq.distinct_toList hb.lits) ha.sign hb.sign
  · show ∀ e ∈ (KeySeq.merge (fun x _ => x) (fun _ => false) a.oth b.oth false false).1.toList, _
    rw [t₂]
    exact KeySeq.forall_mergeL _ (fun e => e.1 = key e.1.f ∧ e.1.f ≠ unit conj ∧
      isAtom e.1.f = false ∧ isNode conj e.1.f = false) (fun _ _ _ h _ => h)
      (KeySeq.distinct_toList hb.oth) ha.item hb.item
  · show (⟨(KeySeq.merge (comb conj) (· == zsign conj) a.lits b.lits a.dead b.dead).1.toList,
      (KeySeq.merge (fun x _ => x) (fun _ => false) a.oth b.oth false false).1.toList.map
        (KeySeq.mapKey Key.f)⟩ : Col) = _
    rw [t₁, t₂, St.oth_eq ha, St.oth_eq hb, KeySeq.mergeL_map key_inj, unkey]; rfl

theorem St.good_lits (conj : Bool) {s : St} (hs : s.Good conj) :
    ∀ e ∈ s.lits.toList, e.2 ≠ zsign conj ∧ e.2 ≠ usign conj := by
  intro e he
  refine ⟨fun h => ?_, hs.1.sign e he⟩
  have hd : s.dead = false := by
    have := hs.2.1; simp only [St.absorbed, Bool.or_eq_false_iff] at this; exact this.1
  rw [hs.1.dead, KeySeq.anyVal, List.any_eq_false] at hd
  exact hd e he (by rw [h]; exact beq_self_eq_true _)

theorem St.mem_oth (s : St) (hs : s.Inv conj) {φ : Formula}
    (h : s.oth.contains (key φ) = false) : ∀ e ∈ s.col.oth, e.1 ≠ φ := by
  intro e he hφ
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have hk : e'.1 = key φ := by rw [(hs.item e' he').1]; exact congrArg key hφ
  have := (KeySeq.contains_iff hs.oth (key φ)).mpr ⟨e'.2, by rw [← hk]; exact he'⟩
  rw [this] at h
  exact nomatch h

theorem St.items_good (conj : Bool) {s : St} (hs : s.Good conj) :
    ∀ φ ∈ s.col.items, isConst φ = false ∧ isNode conj φ = false := by
  intro φ hφ
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁, h₂⟩ := St.good_lits conj hs e he
    obtain ⟨k, hk, -⟩ := atom_of conj h₁ h₂ e.1
    rw [hk]; exact ⟨rfl, by cases conj <;> rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, -, hn⟩ := St.item_col hs.1 e he
    have hz : e.1 ≠ zero conj := by
      have := hs.2.1; simp only [St.absorbed, Bool.or_eq_false_iff] at this
      exact St.mem_oth s hs.1 this.2 e he
    refine ⟨?_, hn⟩
    cases hc : isConst e.1
    · rfl
    · rcases isConst_eq conj hc with h | h
      · exact absurd h hu
      · exact absurd h hz

theorem St.length_items (s : St) : s.col.items.length = s.lits.size + s.oth.size := by
  simp [St.col, Col.items, KeySeq.size_eq]

theorem St.out_good (conj : Bool) {s : St} (hs : s.Good conj) :
    s.out conj = build conj s.col.items :=
  join_build conj _ fun φ h => (St.items_good conj hs φ h).1

theorem St.parts_out (conj : Bool) {s : St} (hs : s.Good conj) (acc : List Formula) :
    parts conj (s.out conj) acc = s.col.items ++ acc := by
  rw [St.out_good conj hs]
  refine parts_build conj _ (fun h => ?_) (fun φ h => (St.items_good conj hs φ h).2) acc
  have h1 := St.length_items s
  rw [h, List.length_nil] at h1
  have := hs.2.2
  omega

theorem St.out_opp {c conj : Bool} (h : c ≠ conj) {s : St} (hs : s.Good c) :
    isNode conj (s.out c) = false ∧ isAtom (s.out c) = false ∧ s.out c ≠ unit conj := by
  obtain ⟨a, b, hab⟩ := build_node c (l := s.col.items) (by rw [St.length_items]; exact hs.2.2)
  rw [St.out_good c hs, hab]
  exact isNode_node h a b

theorem foldl_step_lits (conj : Bool) :
    ∀ (L : List (ListPoly × SignSet)), (∀ e ∈ L, e.2 ≠ zsign conj ∧ e.2 ≠ usign conj) →
      ∀ c : Col, (L.map fun e => e.2.atom e.1).foldl (Col.step conj) c =
        ⟨L.foldl (fun l e => KeySeq.pushL (comb conj) l e.1 e.2) c.lits, c.oth⟩
  | [], _, _ => rfl
  | e :: L, h, c => by
    obtain ⟨k, hk, hs⟩ := atom_of conj (h e (.head _)).1 (h e (.head _)).2 e.1
    rw [List.map_cons, List.foldl_cons, hk, Col.step_atom, hs,
      foldl_step_lits conj L (fun x hx => h x (.tail _ hx))]
    rfl

theorem foldl_step_oth (conj : Bool) :
    ∀ (L : List (Formula × Unit)), (∀ e ∈ L, e.1 ≠ unit conj ∧ isAtom e.1 = false) →
      ∀ c : Col, (L.map (·.1)).foldl (Col.step conj) c =
        ⟨c.lits, L.foldl (fun l e => KeySeq.pushL (fun a _ => a) l e.1 e.2) c.oth⟩
  | [], _, _ => rfl
  | e :: L, h, c => by
    rw [List.map_cons, List.foldl_cons, Col.step_other conj c (h e (.head _)).2,
      ite_eq_right (h e (.head _)).1, foldl_step_oth conj L (fun x hx => h x (.tail _ hx))]
    rfl

theorem St.fold_items (conj : Bool) {s : St} (hs : s.Good conj) (c : Col) :
    s.col.items.foldl (Col.step conj) c =
      ⟨KeySeq.mergeL (comb conj) c.lits s.col.lits, KeySeq.mergeL (fun x _ => x) c.oth s.col.oth⟩ := by
  rw [Col.items, List.foldl_append, foldl_step_lits conj s.col.lits (St.good_lits conj hs),
    foldl_step_oth conj s.col.oth
      (fun e he => ⟨(St.item_col hs.1 e he).1, (St.item_col hs.1 e he).2.1⟩)]
  simp only
  rw [KeySeq.foldl_pushL _ _ s.col.lits (KeySeq.distinct_toList hs.1.lits),
    KeySeq.foldl_pushL _ _ s.col.oth (St.distinct_oth hs.1)]

theorem absorb_spec (conj : Bool) {s : St} (hs : s.Inv conj) {r : Res} (hr : r.Good) :
    (absorb conj s r).Inv conj ∧
      (absorb conj s r).col = (parts conj r.toF []).foldl (Col.step conj) s.col := by
  have hparts : ∀ φ, ∀ ψ ∈ parts conj φ [], isNode conj ψ = false := fun φ ψ h =>
    (isNode_parts conj φ [] ψ h).resolve_left (by simp)
  cases r with
  | done k =>
    simp only [absorb, Res.toF]
    split
    · exact St.steps_spec conj _ hs (hparts k.f)
    · rename_i hn
      have hn : isNode conj k.f = false := by simpa using hn
      rw [St.stepKey_eq conj s hr, parts_leaf conj hn]
      exact St.step_spec conj hs hn
  | pend c x =>
    by_cases hc : c = conj
    · subst hc
      simp only [absorb, ite_true]
      obtain ⟨w, hcol⟩ := St.merge_spec c hs hr.1
      refine ⟨w, ?_⟩
      rw [hcol, Res.toF, St.parts_out c hr, List.append_nil, St.fold_items c hr]
    · simp only [absorb, hc, ite_false]
      obtain ⟨hn, -, -⟩ := St.out_opp hc hr
      rw [St.stepKey_eq conj s (fun _ => St.outKey_good hr.1 (St.out_good c hr)), St.outKey_f, Res.toF,
        parts_leaf conj hn]
      exact St.step_spec conj hs hn

/-- The children of a chain from its simplified children. -/
def chainParts (conj : Bool) (rs : List Res) : List Formula :=
  rs.foldr (fun r acc => parts conj r.toF acc) []

theorem foldl_chainParts (conj : Bool) :
    ∀ (rs : List Res) (c : Col), (chainParts conj rs).foldl (Col.step conj) c =
      rs.foldl (fun c r => (parts conj r.toF []).foldl (Col.step conj) c) c
  | [], _ => rfl
  | r :: rs, c => by
    rw [chainParts, List.foldr_cons, parts_acc, List.foldl_append, List.foldl_cons]
    exact foldl_chainParts conj rs _

theorem foldl_absorb (conj : Bool) :
    ∀ (rs : List Res) {s : St}, s.Inv conj → (∀ r ∈ rs, r.Good) →
      (rs.foldl (absorb conj) s).Inv conj ∧ (rs.foldl (absorb conj) s).col =
        rs.foldl (fun c r => (parts conj r.toF []).foldl (Col.step conj) c) s.col
  | [], _, hs, _ => ⟨hs, rfl⟩
  | r :: rs, s, hs, h => by
    obtain ⟨w, hc⟩ := absorb_spec conj hs (h r (.head _))
    obtain ⟨w', hc'⟩ := foldl_absorb conj rs w fun x hx => h x (.tail _ hx)
    refine ⟨w', ?_⟩
    rw [List.foldl_cons, hc', hc, List.foldl_cons]

theorem finish_spec (conj : Bool) {s : St} (hs : s.Inv conj) :
    (finish conj s).Good ∧ (finish conj s).toF = s.col.out conj := by
  unfold finish
  split
  · rename_i ha
    refine ⟨fun _ => rfl, (join_zero conj _ ?_).symm⟩
    simp only [St.absorbed, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · rw [hs.dead, KeySeq.anyVal, List.any_eq_true] at ha
      obtain ⟨e, he, hz⟩ := ha
      rw [beq_iff_eq] at hz
      refine List.mem_append_left _ (List.mem_map.mpr ⟨e, he, ?_⟩)
      rw [hz, atom_zsign]
    · obtain ⟨b, hb⟩ := (KeySeq.contains_iff hs.oth _).mp ha
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(zero conj, b),
        List.mem_map.mpr ⟨_, hb, rfl⟩, rfl⟩)
  · split
    · rename_i hle
      refine ⟨fun _ => St.outKey_good hs ?_, St.outKey_f conj s⟩
      exact join_short conj _ (by rw [St.length_items]; omega)
    · rename_i ha hle
      exact ⟨⟨hs, by simpa using ha, by omega⟩, rfl⟩

theorem foldl_units (conj : Bool) :
    ∀ (rs : List Res), rs.all (Res.isUnit conj) = true → ∀ c : Col,
      (chainParts conj rs).foldl (Col.step conj) c = c
  | [], _, _ => rfl
  | .done k :: rs, h, c => by
    simp only [List.all_cons, Bool.and_eq_true, Res.isUnit, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    have hu : isNode conj (unit conj) = false := by cases conj <;> rfl
    have ha : isAtom (unit conj) = false := by cases conj <;> rfl
    rw [chainParts, List.foldr_cons, Res.toF, hk, parts_leaf conj hu, List.foldl_cons,
      Col.step_other conj c ha, ite_eq_left rfl]
    exact foldl_units conj rs h c
  | .pend _ _ :: _, h, _ => by simp [Res.isUnit] at h

theorem solo_spec (conj : Bool) :
    ∀ (rs : List Res) {r : Res}, solo conj rs = some r → (∀ x ∈ rs, x.Good) →
      r.Good ∧ ∀ c : Col, (chainParts conj rs).foldl (Col.step conj) c = c.step conj r.toF ∧
        isAtom r.toF = false ∧ r.toF ≠ unit conj
  | [], _, h, _ => nomatch h
  | .done k :: rs, r, h, hg => by
    simp only [solo] at h
    split at h
    · rename_i hu
      obtain ⟨g, hf⟩ := solo_spec conj rs h fun x hx => hg x (.tail _ hx)
      refine ⟨g, fun c => ⟨?_, (hf c).2⟩⟩
      have hn : isNode conj (unit conj) = false := by cases conj <;> rfl
      have ha : isAtom (unit conj) = false := by cases conj <;> rfl
      rw [chainParts, List.foldr_cons, Res.toF, hu, parts_leaf conj hn, List.foldl_cons,
        Col.step_other conj c ha, ite_eq_left rfl]
      exact (hf c).1
    · exact nomatch h
  | .pend c' x :: rs, r, h, hg => by
    simp only [solo] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have hx : x.Good c' := hg _ (.head _)
      obtain ⟨hn, ha, hu⟩ := St.out_opp hc.1 hx
      refine ⟨hx, fun c => ⟨?_, ha, hu⟩⟩
      rw [chainParts, List.foldr_cons, Res.toF, parts_leaf conj hn, List.foldl_cons]
      exact foldl_units conj rs hc.2 _
    · exact nomatch h

theorem chainImpl_spec (conj : Bool) (rs : List Res) (h : ∀ r ∈ rs, r.Good) :
    (chainImpl conj rs).Good ∧ (chainImpl conj rs).toF = combine conj (chainParts conj rs) := by
  rw [combine_eq_out]
  unfold chainImpl
  split
  · rename_i r hr
    obtain ⟨g, hf⟩ := solo_spec conj rs hr h
    refine ⟨g, ?_⟩
    obtain ⟨he, ha, hu⟩ := hf ⟨[], []⟩
    rw [he, Col.step_other conj _ ha, ite_eq_right hu]
    rfl
  · obtain ⟨w, hc⟩ := foldl_absorb conj rs (St.inv_empty conj) h
    obtain ⟨g, ht⟩ := finish_spec conj w
    refine ⟨g, ?_⟩
    rw [ht, hc, St.col_empty, foldl_chainParts]

theorem Res.keyOf_eq {r : Res} (h : r.Good) : r.keyOf = key r.toF := by
  cases r with
  | done k =>
    simp only [Res.keyOf, Res.toF]
    split
    · rfl
    · rename_i ha; exact h (by simpa using ha)
  | pend conj s =>
    simp only [Res.keyOf, Res.toF]
    rw [St.outKey_good h.1 (St.out_good conj h), St.outKey_f]

theorem pickRes_spec {r : Res} (hr : r.Good) : (pickRes r).Good ∧ (pickRes r).toF = pick r.toF := by
  unfold pickRes
  split
  · simp only
    split
    · rename_i h; exact ⟨hr, (eq_of_beq h).symm⟩
    · exact ⟨fun _ => rfl, rfl⟩
  · rename_i h
    refine ⟨hr, ?_⟩
    cases hf : r.toF <;> simp_all [expandable, pick]

theorem iffCloseRes_spec {a b : Res} (ha : a.Good) (hb : b.Good) :
    (iffCloseRes a b).Good ∧ (iffCloseRes a b).toF = iffClose a.toF b.toF := by
  have hk : (⟨mixHash 23 (mixHash a.keyOf.h b.keyOf.h), .iff a.toF b.toF,
      1 + a.keyOf.n + b.keyOf.n⟩ : Key) = key (.iff a.toF b.toF) := by
    rw [Res.keyOf_eq ha, Res.keyOf_eq hb]; rfl
  have hp := pickRes_spec (r := .done ⟨mixHash 23 (mixHash a.keyOf.h b.keyOf.h), .iff a.toF b.toF,
    1 + a.keyOf.n + b.keyOf.n⟩) (fun _ => hk)
  unfold iffCloseRes iffClose
  cases hf : b.toF <;> rw [hf] at hp
  case tt => exact ⟨ha, rfl⟩
  case ff => exact ⟨fun _ => rfl, rfl⟩
  all_goals exact hp

theorem Res.out_node {c : Bool} {s : St} (h : s.Good c) : ∃ a b, s.out c = node c a b := by
  obtain ⟨a, b, hab⟩ := build_node c (l := s.col.items) (by rw [St.length_items]; exact h.2.2)
  exact ⟨a, b, by rw [St.out_good c h, hab]⟩

theorem Res.isConst_eq {r : Res} (h : r.Good) : r.isConst = Simplify.isConst r.toF := by
  cases r with
  | done k => rfl
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    simp only [Res.isConst, Res.toF, hab]
    cases c <;> rfl

theorem iffOpenRes_spec (f : Bool → Formula → Res) (g : Bool → Formula → Formula)
    (hf : ∀ c φ, (f c φ).Good ∧ (f c φ).toF = g c φ) (pos : Bool) (q : Formula) {a : Res}
    (ha : a.Good) :
    (iffOpenRes f pos q a).Good ∧ (iffOpenRes f pos q a).toF = iffOpen g pos q a.toF := by
  have hc := iffCloseRes_spec ha (hf pos q).1
  rw [(hf pos q).2] at hc
  unfold iffOpenRes iffOpen
  rw [Res.isConst_eq ha]
  by_cases h : Simplify.isConst a.toF
  · simp only [h, ↓reduceIte]; exact hf _ _
  · simp only [h, ↓reduceIte, Bool.false_eq_true]; exact hc

theorem joinIffRes_spec (f : Bool → Formula → Res) (g : Bool → Formula → Formula)
    (hf : ∀ c φ, (f c φ).Good ∧ (f c φ).toF = g c φ) (pos : Bool) (p q : Formula) :
    (joinIffRes f pos p q).Good ∧ (joinIffRes f pos p q).toF = joinIff g pos p q := by
  have ho := iffOpenRes_spec f g hf pos q (hf true p).1
  rw [(hf true p).2] at ho
  unfold joinIffRes joinIff
  split
  · exact hf _ _
  split
  · exact hf _ _
  · exact ho

theorem expandChain_eq (conj : Bool) {rs : List Formula}
    (h : (!rs.any (isNode conj) && rs.any expandable) = false) :
    expandChain conj rs = combine conj (rs.foldr (parts conj) []) := by
  rw [expandChain, h, Bool.cond_false]

theorem Res.isNodeOf_eq (conj : Bool) {r : Res} (h : r.Good) :
    r.isNodeOf conj = isNode conj r.toF := by
  cases r with
  | done k => rfl
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    simp only [Res.isNodeOf, Res.toF, hab]
    cases c <;> cases conj <;> rfl

theorem Res.expandable_eq {r : Res} (h : r.Good) : r.expandable = Simplify.expandable r.toF := by
  cases r with
  | done k => rfl
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    simp only [Res.expandable, Res.toF, hab]
    cases c <;> rfl

theorem expand_of_not {dnf : Bool} {φ : Formula} (h : expandable φ = false) :
    expand dnf φ = φ := by
  cases φ <;> simp_all [expand]

theorem Res.expand_spec (dnf : Bool) {r : Res} (h : r.Good) :
    (r.expand dnf).Good ∧ (r.expand dnf).toF = Simplify.expand dnf r.toF := by
  cases r with
  | done k =>
    simp only [Res.expand]
    split
    · exact ⟨fun _ => rfl, rfl⟩
    · rename_i he
      exact ⟨h, (expand_of_not (φ := k.f) (by simpa using he)).symm⟩
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    refine ⟨h, ?_⟩
    simp only [Res.expand, Res.toF, hab]
    cases c <;> rfl

theorem Res.smaller_spec {a b : Res} (ha : a.Good) (hb : b.Good) :
    (a.smaller b).Good ∧ (a.smaller b).toF = Simplify.smaller a.toF b.toF := by
  have hn : ∀ r : Res, r.Good → r.count = Formula.nodeCount r.toF := by
    intro r h
    have hc : r.count = r.keyOf.n := by
      cases r with
      | done k => simp only [Res.keyOf, Res.count]; split <;> rfl
      | pend c s => rfl
    rw [hc, Res.keyOf_eq h]; rfl
  unfold Res.smaller Simplify.smaller
  rw [hn a ha, hn b hb]
  split
  · exact ⟨hb, rfl⟩
  · exact ⟨ha, rfl⟩

theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem chainParts_expand (conj dnf : Bool) :
    ∀ rs : List Res, (∀ r ∈ rs, r.Good) →
      chainParts conj (rs.map (Res.expand dnf)) =
        (rs.map Res.toF).foldr (fun r acc => parts conj (expand dnf r) acc) []
  | [], _ => rfl
  | r :: rs, h => by
    have ih := chainParts_expand conj dnf rs fun r' hr' => h r' (by simp [hr'])
    simp only [chainParts, List.map_cons, List.foldr_cons] at ih ⊢
    rw [(Res.expand_spec dnf (h r (by simp))).2]
    exact congrArg _ ih

theorem chainArm_spec (conj iff : Bool) (rs : List Res) (h : ∀ r ∈ rs, r.Good) :
    (chainArm conj iff rs).Good ∧ (chainArm conj iff rs).toF =
      (bif iff then expandChain conj (rs.map Res.toF)
      else combine conj ((rs.map Res.toF).foldr (parts conj) [])) := by
  have hc := chainImpl_spec conj rs h
  have hn : (chainImpl conj rs).toF = combine conj ((rs.map Res.toF).foldr (parts conj) []) := by
    rw [hc.2, chainParts, List.foldr_map]
  have hx : ∀ dnf, (chainImpl conj (rs.map (Res.expand dnf))).Good ∧
      (chainImpl conj (rs.map (Res.expand dnf))).toF =
        combine conj ((rs.map Res.toF).foldr (fun r acc => parts conj (expand dnf r) acc) []) := by
    intro dnf
    have hg : ∀ r ∈ rs.map (Res.expand dnf), r.Good := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact (Res.expand_spec dnf (h r' hr')).1
    have := chainImpl_spec conj _ hg
    exact ⟨this.1, by rw [this.2, chainParts_expand conj dnf rs h]⟩
  have hnode : rs.any (Res.isNodeOf conj) = (rs.map Res.toF).any (isNode conj) := by
    rw [List.any_map]; exact any_congr_mem fun r hr => Res.isNodeOf_eq conj (h r hr)
  have hexp : rs.any Res.expandable = (rs.map Res.toF).any expandable := by
    rw [List.any_map]; exact any_congr_mem fun r hr => Res.expandable_eq (h r hr)
  unfold chainArm
  cases iff
  · exact ⟨hc.1, hn⟩
  · rw [Bool.cond_true, Bool.true_and, hnode, hexp]
    cases hb : (!(rs.map Res.toF).any (isNode conj) && (rs.map Res.toF).any expandable)
    · rw [expandChain_eq conj hb]
      exact ⟨hc.1, hn⟩
    · simp only [ite_true]
      have h01 := Res.smaller_spec hc.1 (hx false).1
      have h012 := Res.smaller_spec h01.1 (hx true).1
      refine ⟨h012.1, ?_⟩
      rw [h012.2, h01.2, hn, (hx false).2, (hx true).2, expandChain, hb, Bool.cond_true]

theorem goImpl_spec : ∀ (fuel : Nat) (pos : Bool) (φ : Formula),
    (goImpl fuel pos φ).Good ∧ (goImpl fuel pos φ).toF = go fuel pos φ
  | 0, _, _ => ⟨fun _ => rfl, rfl⟩
  | _ + 1, _, .atom _ _ => ⟨leafKey_good _, leafKey_f _⟩
  | _ + 1, _, .tt | _ + 1, _, .ff => ⟨fun _ => rfl, rfl⟩
  | fuel + 1, pos, .not p => by
    rw [goImpl, go]
    exact goImpl_spec fuel (!pos) p
  | fuel + 1, pos, .iff p q => by
    rw [goImpl, go]
    exact joinIffRes_spec _ _ (goImpl_spec fuel) pos p q
  | fuel + 1, pos, .and p q => by
    rw [goImpl]
    split
    · exact ⟨fun _ => rfl, goShort_eq _ _ _⟩
    rw [go]
    have hg : ∀ r ∈ (chain pos pos (.and p q) []).map (fun c => goImpl fuel c.1 c.2), Res.Good r :=
      fun r hr => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
        exact (goImpl_spec fuel c.1 c.2).1
    refine ⟨(chainArm_spec pos _ _ hg).1, ?_⟩
    rw [(chainArm_spec pos _ _ hg).2, List.map_map]
    have : (Res.toF ∘ fun c : Bool × Formula => goImpl fuel c.1 c.2) = fun c => go fuel c.1 c.2 :=
      funext fun c => (goImpl_spec fuel c.1 c.2).2
    rw [this, List.foldr_map]
  | fuel + 1, pos, .or p q => by
    rw [goImpl]
    split
    · exact ⟨fun _ => rfl, goShort_eq _ _ _⟩
    rw [go]
    have hg : ∀ r ∈ (chain (!pos) pos (.or p q) []).map (fun c => goImpl fuel c.1 c.2), Res.Good r :=
      fun r hr => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
        exact (goImpl_spec fuel c.1 c.2).1
    refine ⟨(chainArm_spec (!pos) _ _ hg).1, ?_⟩
    rw [(chainArm_spec (!pos) _ _ hg).2, List.map_map]
    have : (Res.toF ∘ fun c : Bool × Formula => goImpl fuel c.1 c.2) = fun c => go fuel c.1 c.2 :=
      funext fun c => (goImpl_spec fuel c.1 c.2).2
    rw [this, List.foldr_map]

@[csimp] theorem go_eq_goC : @go = @goC := by
  funext fuel pos φ
  unfold goC
  split
  · exact (goShort_eq fuel pos φ).symm
  · exact (goImpl_spec fuel pos φ).2.symm

end Simplify

/-- An equivalent formula in negation normal form, apart from biconditionals, with
primitive atoms and merged sign conditions (see the module docstring). The fuel covers the
depth of `φ` and the two levels an expansion of a biconditional adds. -/
def Formula.simplify (φ : Formula) : Formula := Simplify.go (Formula.nodeCount φ + 2) true φ

end Hex.VirtualSubst
