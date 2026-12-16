/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Init

@[expose] public section

/-!
A leftist max-heap, the priority queue of heap division.

`le a b` decides `a ≤ b`. Every heap operation is stated by its element list
up to permutation, and `Ordered` says each node is at least every element
below it, so the root is a maximum. Merging walks the right spines, which a
leftist heap keeps logarithmic, so insertion and removal of the maximum cost
`O(log s)` comparisons on `s` elements.
-/

namespace Hex.MvPoly

universe u

/-- A leftist heap. A node stores the length of its right spine. -/
inductive Heap (α : Type u) where
  | leaf
  | node (rank : Nat) (x : α) (left right : Heap α)

namespace Heap

variable {α : Type u}

/-- The right-spine length recorded at the root. -/
def rank : Heap α → Nat
  | leaf => 0
  | node r _ _ _ => r

/-- The elements, root first. -/
def toList : Heap α → List α
  | leaf => []
  | node _ x a b => x :: (a.toList ++ b.toList)

/-- Number of stored elements. -/
def size : Heap α → Nat
  | leaf => 0
  | node _ _ a b => a.size + b.size + 1

/-- A node over two heaps, with the shorter right spine on the right. -/
def make (x : α) (a b : Heap α) : Heap α :=
  if b.rank ≤ a.rank then node (b.rank + 1) x a b else node (a.rank + 1) x b a

/-- Merge two heaps along their right spines. -/
def merge (le : α → α → Bool) : Heap α → Heap α → Heap α
  | leaf, h => h
  | node r x a b, leaf => node r x a b
  | node r₁ x a₁ b₁, node r₂ y a₂ b₂ =>
      if le y x then make x a₁ (merge le b₁ (node r₂ y a₂ b₂))
      else make y a₂ (merge le (node r₁ x a₁ b₁) b₂)
termination_by h₁ h₂ => h₁.size + h₂.size
decreasing_by all_goals simp only [size]; omega

/-- Insert one element. -/
def insert (le : α → α → Bool) (x : α) (h : Heap α) : Heap α :=
  merge le (node 1 x leaf leaf) h

/-- The root, a maximum of an ordered heap. -/
def peek? : Heap α → Option α
  | leaf => none
  | node _ x _ _ => some x

/-- Remove the root. -/
def pop? (le : α → α → Bool) : Heap α → Option (α × Heap α)
  | leaf => none
  | node _ x a b => some (x, merge le a b)

/-- Every node is at least each element of its two subheaps. -/
def Ordered (le : α → α → Bool) : Heap α → Prop
  | leaf => True
  | node _ x a b =>
      (∀ y ∈ a.toList, le y x = true) ∧ (∀ y ∈ b.toList, le y x = true) ∧
        Ordered le a ∧ Ordered le b

theorem size_eq_length (h : Heap α) : h.size = h.toList.length := by
  induction h with
  | leaf => rfl
  | node _ _ a b iha ihb => simp [size, toList, iha, ihb]

theorem toList_make (x : α) (a b : Heap α) :
    (make x a b).toList.Perm (x :: (a.toList ++ b.toList)) := by
  unfold make
  split
  · exact List.Perm.refl _
  · exact List.Perm.cons _ List.perm_append_comm

theorem toList_merge (le : α → α → Bool) (h₁ h₂ : Heap α) :
    (merge le h₁ h₂).toList.Perm (h₁.toList ++ h₂.toList) := by
  fun_induction merge le h₁ h₂ with
  | case1 h => exact List.Perm.refl _
  | case2 r x a b => simp [toList]
  | case3 r₁ x a₁ b₁ r₂ y a₂ b₂ hle ih =>
      refine (toList_make _ _ _).trans ?_
      simp only [toList, List.cons_append, List.append_assoc]
      exact List.Perm.cons _ (List.Perm.append_left _ ih)
  | case4 r₁ x a₁ b₁ r₂ y a₂ b₂ hle ih =>
      refine (toList_make _ _ _).trans ?_
      have hX := ih
      generalize (node r₁ x a₁ b₁).toList = X at hX ⊢
      simp only [toList]
      refine List.Perm.trans ?_ List.perm_middle.symm
      refine List.Perm.cons _ ?_
      refine (List.Perm.append_left _ hX).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

theorem ordered_make {le : α → α → Bool} {x : α} {a b : Heap α}
    (ha : ∀ y ∈ a.toList, le y x = true) (hb : ∀ y ∈ b.toList, le y x = true)
    (hoa : Ordered le a) (hob : Ordered le b) : Ordered le (make x a b) := by
  unfold make
  split
  · exact ⟨ha, hb, hoa, hob⟩
  · exact ⟨hb, ha, hob, hoa⟩

/-- Merging ordered heaps gives an ordered heap, for a total transitive
`le`. -/
theorem ordered_merge {le : α → α → Bool}
    (htotal : ∀ a b, le a b = false → le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (h₁ h₂ : Heap α) (ho₁ : Ordered le h₁) (ho₂ : Ordered le h₂) :
    Ordered le (merge le h₁ h₂) := by
  fun_induction merge le h₁ h₂ with
  | case1 h => exact ho₂
  | case2 r x a b => exact ho₁
  | case3 r₁ x a₁ b₁ r₂ y a₂ b₂ hle ih =>
      obtain ⟨hxa, hxb, hoa, hob⟩ := ho₁
      apply ordered_make hxa _ hoa (ih hob ho₂)
      intro z hz
      rcases List.mem_append.mp ((toList_merge le _ _).mem_iff.mp hz) with hz | hz
      · exact hxb z hz
      · simp only [toList, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz | hz
        · exact hle
        · exact htrans _ _ _ (ho₂.1 z hz) hle
        · exact htrans _ _ _ (ho₂.2.1 z hz) hle
  | case4 r₁ x a₁ b₁ r₂ y a₂ b₂ hle ih =>
      obtain ⟨hya, hyb, hoa, hob⟩ := ho₂
      have hxy : le x y = true := htotal _ _ (by simpa using hle)
      apply ordered_make hya _ hoa (ih ho₁ hob)
      intro z hz
      rcases List.mem_append.mp ((toList_merge le _ _).mem_iff.mp hz) with hz | hz
      · simp only [toList, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz | hz
        · exact hxy
        · exact htrans _ _ _ (ho₁.1 z hz) hxy
        · exact htrans _ _ _ (ho₁.2.1 z hz) hxy
      · exact hyb z hz

theorem toList_insert (le : α → α → Bool) (x : α) (h : Heap α) :
    (insert le x h).toList.Perm (x :: h.toList) :=
  toList_merge le _ _

theorem ordered_insert {le : α → α → Bool}
    (htotal : ∀ a b, le a b = false → le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (x : α) {h : Heap α} (ho : Ordered le h) : Ordered le (insert le x h) :=
  ordered_merge htotal htrans _ _ ⟨by simp [toList], by simp [toList], trivial, trivial⟩ ho

theorem peek?_eq_none_iff {h : Heap α} : h.peek? = none ↔ h.toList = [] := by
  cases h <;> simp [peek?, toList]

theorem le_of_peek? {le : α → α → Bool} {h : Heap α} {x : α}
    (ho : Ordered le h) (hrefl : ∀ a, le a a = true) (hx : h.peek? = some x) :
    ∀ y ∈ h.toList, le y x = true := by
  cases h with
  | leaf => simp [peek?] at hx
  | node r z a b =>
      simp only [peek?, Option.some.injEq] at hx
      subst hx
      intro y hy
      simp only [toList, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact hrefl _
      · exact ho.1 y hy
      · exact ho.2.1 y hy

theorem pop?_eq_none_iff {le : α → α → Bool} {h : Heap α} :
    h.pop? le = none ↔ h.toList = [] := by
  cases h <;> simp [pop?, toList]

theorem pop?_of_peek? {le : α → α → Bool} {h : Heap α} {x : α}
    (hx : h.peek? = some x) : ∃ h', h.pop? le = some (x, h') := by
  cases h with
  | leaf => simp [peek?] at hx
  | node r z a b =>
      simp only [peek?, Option.some.injEq] at hx
      exact ⟨_, by rw [← hx]; rfl⟩

/-- Removing the root keeps the other elements and the ordering. -/
theorem pop?_spec {le : α → α → Bool}
    (htotal : ∀ a b, le a b = false → le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    {h h' : Heap α} {x : α} (ho : Ordered le h) (hp : h.pop? le = some (x, h')) :
    h.peek? = some x ∧ h.toList.Perm (x :: h'.toList) ∧ Ordered le h' := by
  cases h with
  | leaf => simp [pop?] at hp
  | node r z a b =>
      simp only [pop?, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨rfl, List.Perm.cons _ (toList_merge le a b).symm,
        ordered_merge htotal htrans a b ho.2.2.1 ho.2.2.2⟩

end Heap

end Hex.MvPoly
