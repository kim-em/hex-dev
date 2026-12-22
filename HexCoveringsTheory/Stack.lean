/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Cell

/-!
# Families sharing a stack, and counts read off at stack roots

A refutation certificate reads root counts of family members at samples over different points
of a base. Over a delineated base these counts are taken at stack roots, whose positions do not
depend on the point, so a count read at one sample holds over the whole base:

* `HexCoveringsTheory.Delineation.ofMembers`: a family with the same members as a delineated
  family, up to identically zero ones, is delineated by the same root functions. This reindexes a
  delineation of a `Finset` family by list positions, and pads a subfamily by zeros.
* `HexCoveringsTheory.Delineation.card_filter_lt_root`, `card_filter_le_root`: the number of
  distinct roots of a member below, or at or below, a stack root is a fixed number of stack
  positions.
* `HexCoveringsTheory.exists_chainCell`: a strictly increasing list of values splits the real
  line into its values and the open intervals between them.
-/

@[expose] public section

open Polynomial Set

namespace HexCoveringsTheory.Delineation

open TauCeti

variable {X ι ι' : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]}

/-- A family with the same members as `P`, apart from identically zero ones, is delineated by
the root functions of `P`. -/
noncomputable def ofMembers [Nonempty X] (D : Delineation P) (Q : ι' → X → ℝ[X])
    (hQ : ∀ k, Q k = 0 ∨ ∃ i, Q k = P i) (hP : ∀ i, ∃ k, Q k = P i) : Delineation Q where
  count := D.count
  root := D.root
  continuous_root := D.continuous_root
  strictMono_root := D.strictMono_root
  multiplicity k i := open Classical in
    if h : ∃ j, Q k = P j then D.multiplicity h.choose i else 0
  rootMultiplicity_root k i x := by
    split
    · rename_i h
      rw [show Q k x = P h.choose x from congrFun h.choose_spec x]
      exact D.rootMultiplicity_root _ i x
    · rcases hQ k with h' | h'
      · simp [h']
      · contradiction
  exists_root_eq k x hk t ht := by
    rcases hQ k with h | ⟨j, h⟩
    · simp [h] at hk
    · rw [h] at hk ht
      exact D.exists_root_eq j x hk t ht
  exists_multiplicity_pos i := by
    obtain ⟨j, hj⟩ := D.exists_multiplicity_pos i
    obtain ⟨k, hk⟩ := hP j
    have h : ∃ j, Q k = P j := ⟨j, hk⟩
    refine ⟨k, ?_⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    rw [dite_eq_left h, ← D.rootMultiplicity_root _ i x, ← congrFun h.choose_spec x, hk,
      D.rootMultiplicity_root]
    exact hj
  eq_zero_or_ne_zero k := by
    rcases hQ k with h | ⟨j, h⟩
    · exact Or.inl fun x ↦ by simp [h]
    · rw [h]
      exact D.eq_zero_or_ne_zero j
  natDegree_eq k x y := by
    rcases hQ k with h | ⟨j, h⟩
    · simp [h]
    · rw [h]
      exact D.natDegree_eq j x y
  signInvariant_sectionSet k i := by
    rcases hQ k with h | ⟨j, h⟩
    · simp only [h, Pi.zero_apply, eval_zero]
      exact signInvariant_const 0
    · rw [h]
      exact D.signInvariant_sectionSet j i
  signInvariant_sectorSet k i := by
    rcases hQ k with h | ⟨j, h⟩
    · simp only [h, Pi.zero_apply, eval_zero]
      exact signInvariant_const 0
    · rw [h]
      exact D.signInvariant_sectorSet j i

variable (D : Delineation P)

/-- At each point, the `i`-th root function of a delineation is strictly less than the `j`-th
exactly when `i < j`. -/
theorem root_lt_root_iff {i j : Fin D.count} (x : X) : D.root i x < D.root j x ↔ i < j :=
  (D.strictMono_root x).lt_iff_lt

/-- At each point, the `i`-th root function of a delineation is at most the `j`-th exactly when
`i ≤ j`. -/
theorem root_le_root_iff {i j : Fin D.count} (x : X) : D.root i x ≤ D.root j x ↔ i ≤ j :=
  (D.strictMono_root x).le_iff_le

/-- A member that is the zero polynomial at one point occupies no stack position. -/
theorem rootIndices_eq_empty {k : ι} {x : X} (hk : P k x = 0) : rootIndices D k = ∅ := by
  ext i
  simp only [mem_rootIndices, ← D.rootMultiplicity_root k i x, hk, rootMultiplicity_zero,
    lt_irrefl, Finset.notMem_empty]

/-- At every point, the number of distinct real roots of a member is the number of stack
positions it occupies. A member that is the zero polynomial there has no roots in
`Polynomial.roots` and occupies none. -/
theorem card_roots_toFinset_eq (k : ι) (x : X) :
    (P k x).roots.toFinset.card = (rootIndices D k).card := by
  by_cases hk : P k x = 0
  · simp [hk, rootIndices_eq_empty D hk]
  · exact card_roots_toFinset D hk

/-- The distinct roots of a member below a stack root occupy a fixed set of stack positions. -/
theorem card_filter_lt_root (k : ι) (i : Fin D.count) (x : X) :
    ((P k x).roots.toFinset.filter (· < D.root i x)).card =
      ((rootIndices D k).filter (· < i)).card := by
  by_cases hk : P k x = 0
  · simp [hk, rootIndices_eq_empty D hk]
  · rw [roots_toFinset_eq D hk, Finset.filter_image,
      Finset.card_image_of_injective _ (D.strictMono_root x).injective]
    simp only [root_lt_root_iff D]

/-- The distinct roots of a member at or below a stack root occupy a fixed set of stack
positions. -/
theorem card_filter_le_root (k : ι) (i : Fin D.count) (x : X) :
    ((P k x).roots.toFinset.filter (· ≤ D.root i x)).card =
      ((rootIndices D k).filter (· ≤ i)).card := by
  by_cases hk : P k x = 0
  · simp [hk, rootIndices_eq_empty D hk]
  · rw [roots_toFinset_eq D hk, Finset.filter_image,
      Finset.card_image_of_injective _ (D.strictMono_root x).injective]
    simp only [root_le_root_iff D]

end HexCoveringsTheory.Delineation

namespace HexCoveringsTheory

/-- The cells of a strictly increasing list `rs` of values cover the line: cell `2 i + 1` is the
value `rs[i]`, and cell `2 i` is the open interval between `rs[i - 1]` and `rs[i]`, unbounded
below for `i = 0` and above for `i = rs.length`. -/
theorem exists_chainCell {rs : List ℝ} (hrs : rs.IsChain (· < ·)) (t : ℝ) :
    ∃ c < 2 * rs.length + 1, (c % 2 = 1 ∧ rs[c / 2]? = some t) ∨
      (c % 2 = 0 ∧ (∀ r, 0 < c / 2 → rs[c / 2 - 1]? = some r → r < t) ∧
        ∀ r, rs[c / 2]? = some r → t < r) := by
  induction rs with
  | nil => exact ⟨0, by simp, Or.inr ⟨rfl, by simp, by simp⟩⟩
  | cons r rs ih =>
    rcases lt_trichotomy t r with h | rfl | h
    · refine ⟨0, by simp, Or.inr ⟨rfl, by simp, ?_⟩⟩
      simp only [Nat.zero_div, List.getElem?_cons_zero, Option.some.injEq]
      rintro _ rfl
      exact h
    · exact ⟨1, by simp, Or.inl ⟨rfl, by simp⟩⟩
    · obtain ⟨c, hc, hcell⟩ := ih hrs.tail
      have e1 : (c + 2) % 2 = c % 2 := by omega
      have e2 : (c + 2) / 2 = c / 2 + 1 := by omega
      refine ⟨c + 2, by simp only [List.length_cons]; omega, ?_⟩
      rw [e1, e2]
      rcases hcell with ⟨hodd, hget⟩ | ⟨heven, hlo, hhi⟩
      · exact Or.inl ⟨hodd, by simpa using hget⟩
      · refine Or.inr ⟨heven, fun r' _ hr' ↦ ?_, fun r' hr' ↦ hhi r' (by simpa using hr')⟩
        rcases Nat.eq_zero_or_pos (c / 2) with h0 | hpos
        · rw [h0] at hr'
          simp only [zero_add, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hr'
          exact hr' ▸ h
        · have e3 : c / 2 + 1 - 1 = (c / 2 - 1) + 1 := by omega
          rw [e3, List.getElem?_cons_succ] at hr'
          exact hlo r' hpos hr'

end HexCoveringsTheory
