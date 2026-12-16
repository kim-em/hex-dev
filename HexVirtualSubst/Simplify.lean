/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Basic
public import Std.Data.TreeMap.Lemmas

@[expose] public section

/-!
Simplification of eliminated formulas.

Each elimination step substitutes test points into every atom, so its output
repeats the same polynomials, up to a constant factor, across many branches.
`Formula.simplify` rewrites a formula into an equivalent one in negation normal form:

* every atom polynomial is normalized, divided by the gcd of its
  coefficients and given a positive leading coefficient, with the comparison
  adjusted to match;
* each comparison becomes its sign condition, the set of signs (`<0`, `=0`,
  `>0`) it allows;
* within a flattened conjunction (disjunction), atoms over the same
  polynomial merge by intersecting (uniting) their sign conditions, constants
  fold, and repeated children are dropped.

The recursion is structural on a fuel argument equal to the node count, so
the kernel reduces it directly; exhausted fuel returns the formula unchanged.
-/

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

/-- The children of an already simplified formula's top chain. -/
def parts (conj : Bool) : Formula → List Formula → List Formula
  | .and p q, acc => if conj then parts conj p (parts conj q acc) else .and p q :: acc
  | .or p q, acc => if !conj then parts conj p (parts conj q acc) else .or p q :: acc
  | φ, acc => φ :: acc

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

/-- Combine the simplified children of one chain. -/
noncomputable def combine (conj : Bool) (cs : List Formula) : Formula :=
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
    | tt | ff | not _ | and _ _ | or _ _ =>
      simp only [collect, collectImpl, hseen]
      split
      · exact ih _ _ _ _ _ hs h hseen
      · refine ih _ _ _ _ _ hs h fun ψ => ?_
        rw [Std.HashSet.contains_insert, hseen, List.any_cons]

/-- A copy of `combine` for `combineImpl`'s short chains: compiled code calling `combine`
itself would run `combineImpl` (`combine_eq_combineImpl`). -/
def combineShort (conj : Bool) (cs : List Formula) : Formula :=
  let (lits, others) := collect conj 0 cs .leaf []
  join conj ((byPosition (lits.toList [])).map (fun e => e.2.2.atom e.2.1) ++ others.reverse)

/-- `combine` on the balanced table (`combine_eq_combineImpl`): each literal costs
`O(log (d + 1))` calls of `ListPoly.cmp`, for `d` distinct polynomials in the table,
instead of the height of the unbalanced `Lits`. Chains of at most 32 children use
`combineShort`, whose unbalanced table is cheaper to build at that size. -/
def combineImpl (conj : Bool) (cs : List Formula) : Formula :=
  if (cs.drop 32).isEmpty then combineShort conj cs else
    let (m, others) := collectImpl conj 0 cs ∅ [] ∅
    join conj ((byPosition m.entries).map (fun e => e.2.2.atom e.2.1) ++ others.reverse)

@[csimp] theorem combine_eq_combineImpl : @combine = @combineImpl := by
  funext conj cs
  unfold combineImpl
  split
  · rfl
  obtain ⟨h₁, h₂⟩ := collect_eq_collectImpl conj cs 0 .leaf ∅ [] ∅ (by simp [Lits.toList])
    (by rw [Table.entries_empty]; rfl) (by simp)
  simp only [combine]
  rcases hc : collect conj 0 cs .leaf [] with ⟨t, o⟩
  rcases hc' : collectImpl conj 0 cs ∅ [] ∅ with ⟨m, o'⟩
  rw [hc, hc'] at h₁ h₂
  simp only at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- Simplify `φ` (`pos = true`) or its negation (`pos = false`). -/
def go : Nat → Bool → Formula → Formula
  | 0, pos, φ => if pos then φ else mkNot φ
  | _ + 1, pos, .atom p c => literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)
  | _ + 1, pos, .tt => if pos then .tt else .ff
  | _ + 1, pos, .ff => if pos then .ff else .tt
  | fuel + 1, pos, .not p => go fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    let cs := chain pos pos (.and p q) []
    combine pos (cs.foldr (fun c acc => parts pos (go fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .or p q =>
    let cs := chain (!pos) pos (.or p q) []
    combine (!pos) (cs.foldr (fun c acc => parts (!pos) (go fuel c.1 c.2) acc) [])

end Simplify

/-- An equivalent formula in negation normal form with primitive atoms and
merged sign conditions (see the module docstring). -/
def Formula.simplify (φ : Formula) : Formula := Simplify.go (Formula.nodeCount φ) true φ

end Hex.VirtualSubst
