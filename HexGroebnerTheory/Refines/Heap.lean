/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Pairs
public import HexGroebner.Pairs
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Prod.Lex

@[expose] public section

/-! Semantics of the leftist critical-pair heap.

A `PairHeap` denotes the multiset of its pairs (`PairHeap.toMultiset`). Pairs
are scheduled by the lexicographic key `(priority, left, right)`
(`sortKey`); `PairHeap.Ordered` is the heap order for that key and
`PairHeap.WF` states that the cached rank and count are the right-spine length
and the pair count, with the leftist rank condition.

The main results: `meld` denotes the multiset sum and preserves both
invariants, `size` is the cardinality, `isEmpty` decides emptiness, and
`first?` of an ordered heap is a key-least pair. Distinct pairs may share a key
(same priority and indices, different LCM or sugar), so least elements are
stated by key and removal as a multiset decomposition. -/

namespace HexGroebnerTheory.Refines
open Hex.Groebner Hex.Groebner.PairHeap

/-- The scheduling key of a critical pair: priority, then left index, then right
index, compared lexicographically. -/
def sortKey (p : CriticalPair) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (p.priority, toLex (p.left, p.right))

/-- The executable pair comparison is strict comparison of scheduling keys. -/
private theorem before_iff (a b : CriticalPair) :
    before a b = true ↔ sortKey a < sortKey b := by
  simp [before, sortKey, Prod.Lex.toLex_lt_toLex]

namespace PairHeap

/-- The multiset of pairs stored in a heap. -/
def toMultiset : PairHeap → Multiset CriticalPair
  | .empty => 0
  | .node _ _ pair left right => pair ::ₘ (toMultiset left + toMultiset right)

/-- The cached rank of a heap node, zero for the empty heap. -/
def cachedRank : PairHeap → Nat
  | .empty => 0
  | .node rank _ _ _ _ => rank

/-- Heap order: every node's pair has a key at most that of every pair below it. -/
def Ordered : PairHeap → Prop
  | .empty => True
  | .node _ _ pair left right =>
    (∀ q ∈ toMultiset left + toMultiset right, sortKey pair ≤ sortKey q) ∧
      Ordered left ∧ Ordered right

/-- Cache well-formedness: each node caches its pair count and its right-spine
length, and the left child's right spine is at least as long as the right's. -/
def WF : PairHeap → Prop
  | .empty => True
  | .node r count _ left right =>
    count = left.size + right.size + 1 ∧ r = cachedRank right + 1 ∧
      cachedRank right ≤ cachedRank left ∧ WF left ∧ WF right

@[simp] theorem toMultiset_empty : toMultiset .empty = 0 := rfl

@[simp] theorem toMultiset_node (r count : Nat) (pair : CriticalPair) (left right : PairHeap) :
    toMultiset (.node r count pair left right) =
      pair ::ₘ (toMultiset left + toMultiset right) := rfl

private theorem rank_eq (h : PairHeap) : rank h = cachedRank h := by
  cases h <;> rfl

private theorem toMultiset_branch (pair : CriticalPair) (a b : PairHeap) :
    toMultiset (branch pair a b) = pair ::ₘ (toMultiset a + toMultiset b) := by
  unfold branch
  split
  · rfl
  · simp [add_comm]

private theorem ordered_branch {pair : CriticalPair} {a b : PairHeap}
    (h : ∀ q ∈ toMultiset a + toMultiset b, sortKey pair ≤ sortKey q)
    (ha : Ordered a) (hb : Ordered b) :
    Ordered (branch pair a b) := by
  unfold branch
  split
  · exact ⟨h, ha, hb⟩
  · refine ⟨fun q hq => h q ?_, hb, ha⟩
    rw [add_comm]; exact hq

private theorem wf_branch {pair : CriticalPair} {a b : PairHeap} (ha : WF a) (hb : WF b) :
    WF (branch pair a b) := by
  unfold branch
  simp only [rank_eq]
  split
  · exact ⟨rfl, rfl, by omega, ha, hb⟩
  · exact ⟨by omega, rfl, by omega, hb, ha⟩

/-- `meld` denotes the multiset sum. -/
theorem toMultiset_meld (a b : PairHeap) :
    toMultiset (meld a b) = toMultiset a + toMultiset b := by
  fun_induction meld a b with
  | case1 b => simp
  | case2 a h => simp
  | case3 ra ca x left right rb cb y left' right' hxy ih =>
    rw [toMultiset_branch, ih]
    simp only [toMultiset_node, ← Multiset.singleton_add]
    ac_rfl
  | case4 ra ca x left right rb cb y left' right' hxy ih =>
    rw [toMultiset_branch, ih]
    simp only [toMultiset_node, ← Multiset.singleton_add]
    ac_rfl

/-- The root of an ordered nonempty heap bounds every stored key. -/
theorem Ordered.root {r count : Nat} {pair : CriticalPair} {left right : PairHeap}
    (h : Ordered (.node r count pair left right)) :
    ∀ q ∈ toMultiset (.node r count pair left right), sortKey pair ≤ sortKey q := by
  intro q hq
  rw [toMultiset_node, Multiset.mem_cons] at hq
  rcases hq with rfl | hq
  · exact le_rfl
  · exact h.1 q hq

/-- `meld` preserves heap order. -/
theorem Ordered.meld {a b : PairHeap} (ha : Ordered a) (hb : Ordered b) :
    Ordered (meld a b) := by
  fun_induction Hex.Groebner.PairHeap.meld a b with
  | case1 b => exact hb
  | case2 a h => exact ha
  | case3 ra ca x left right rb cb y left' right' hxy ih =>
    have hxy' := (before_iff x y).1 hxy
    obtain ⟨hx, hl, hr⟩ := ha
    refine ordered_branch ?_ hl (ih hr hb)
    intro q hq
    rw [toMultiset_meld, ← add_assoc, Multiset.mem_add] at hq
    rcases hq with hq | hq
    · exact hx q hq
    · exact le_of_lt (lt_of_lt_of_le hxy' (Ordered.root hb q hq))
  | case4 ra ca x left right rb cb y left' right' hxy ih =>
    have hyx : sortKey y ≤ sortKey x := not_lt.1 fun h => hxy ((before_iff x y).2 h)
    obtain ⟨hy, hl, hr⟩ := hb
    refine ordered_branch ?_ hl (ih ha hr)
    intro q hq
    rw [toMultiset_meld, Multiset.mem_add, Multiset.mem_add] at hq
    rcases hq with hq | hq | hq
    · exact hy q (Multiset.mem_add.2 (.inl hq))
    · exact le_trans hyx (Ordered.root ha q hq)
    · exact hy q (Multiset.mem_add.2 (.inr hq))

/-- `meld` preserves the rank and count caches. -/
theorem WF.meld {a b : PairHeap} (ha : WF a) (hb : WF b) : WF (meld a b) := by
  fun_induction Hex.Groebner.PairHeap.meld a b with
  | case1 b => exact hb
  | case2 a h => exact ha
  | case3 ra ca x left right rb cb y left' right' hxy ih =>
    exact wf_branch ha.2.2.2.1 (ih ha.2.2.2.2 hb)
  | case4 ra ca x left right rb cb y left' right' hxy ih =>
    exact wf_branch hb.2.2.2.1 (ih ha hb.2.2.2.2)

/-- The cached count of a well-formed heap is its cardinality. -/
theorem WF.size_eq {h : PairHeap} (wf : WF h) : h.size = Multiset.card (toMultiset h) := by
  induction h with
  | empty => rfl
  | node r count pair left right ihl ihr =>
    obtain ⟨hc, -, -, hl, hr⟩ := wf
    simp only [size, toMultiset_node, Multiset.card_cons, Multiset.card_add]
    rw [hc, ihl hl, ihr hr]

/-- `isEmpty` decides emptiness of the stored multiset. -/
theorem isEmpty_iff (h : PairHeap) : h.isEmpty = true ↔ toMultiset h = 0 := by
  cases h <;> simp [isEmpty]

/-- `first?` is empty exactly on the empty heap. -/
theorem first?_eq_none (h : PairHeap) : h.first? = none ↔ toMultiset h = 0 := by
  cases h <;> simp [first?]

/-- On an ordered heap, `first?` returns a stored pair of least key. -/
theorem Ordered.first? {h : PairHeap} {p : CriticalPair} (ord : Ordered h)
    (hp : h.first? = some p) :
    p ∈ toMultiset h ∧ ∀ q ∈ toMultiset h, sortKey p ≤ sortKey q := by
  cases h with
  | empty => simp [PairHeap.first?] at hp
  | node r count pair left right =>
    simp only [PairHeap.first?, Option.some.injEq] at hp
    subst hp
    exact ⟨Multiset.mem_cons_self _ _, ord.root⟩

/-- A single-pair heap is ordered and well formed. -/
theorem ordered_single (p : CriticalPair) : Ordered (.node 1 1 p .empty .empty) :=
  ⟨by simp, trivial, trivial⟩

theorem wf_single (p : CriticalPair) : WF (.node 1 1 p .empty .empty) :=
  ⟨rfl, rfl, le_rfl, trivial, trivial⟩

end PairHeap
end HexGroebnerTheory.Refines

/-- info: 'HexGroebnerTheory.Refines.PairHeap.toMultiset_meld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.PairHeap.toMultiset_meld
/-- info: 'HexGroebnerTheory.Refines.PairHeap.Ordered.meld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.PairHeap.Ordered.meld
/-- info: 'HexGroebnerTheory.Refines.PairHeap.WF.meld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.PairHeap.WF.meld
/-- info: 'HexGroebnerTheory.Refines.PairHeap.Ordered.first?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.PairHeap.Ordered.first?
