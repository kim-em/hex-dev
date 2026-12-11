/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation

/-!
# Indexed real roots and the root indices of a delineation

A covering certificate names a boundary of a cell as "the root of index `a` of `p` over `x`":
the `a`-th distinct real root of the specialized polynomial, counting from `0` in increasing
order. `HexCoveringsTheory.IsIndexedRoot q a t` is this predicate. The index is a count of the
distinct real roots below `t`, which is what complete root counts at a sample certify.

For a delineation `D` of a family `P` and a member `k` that is nowhere the zero polynomial,
the roots of `P k x` are the root functions `D.root i x` with `0 < D.multiplicity k i`. These
indices `D.rootIndices k` do not depend on `x`, so the increasing enumeration
`D.rootEmb k : Fin (D.rootIndices k).card ↪o Fin D.count` sends the root index of a member to
its position in the common stack, uniformly over the base (`Delineation.isIndexedRoot_iff`).
-/

@[expose] public section

open Polynomial

namespace HexCoveringsTheory

/-- `t` is the root of index `a` of the real polynomial `q`: `q` is nonzero, `t` is a root, and
exactly `a` distinct real roots of `q` lie strictly below `t`. Indices count from `0`. -/
def IsIndexedRoot (q : ℝ[X]) (a : ℕ) (t : ℝ) : Prop :=
  q ≠ 0 ∧ q.IsRoot t ∧ (q.roots.toFinset.filter (· < t)).card = a

/-- The root of a given index is unique. -/
theorem IsIndexedRoot.unique {q : ℝ[X]} {a : ℕ} {s t : ℝ} (hs : IsIndexedRoot q a s)
    (ht : IsIndexedRoot q a t) : s = t := by
  have key : ∀ {s t : ℝ}, IsIndexedRoot q a s → IsIndexedRoot q a t → ¬s < t := by
    intro s t hs ht hst
    have hsub : q.roots.toFinset.filter (· < s) ⊂ q.roots.toFinset.filter (· < t) := by
      refine Finset.ssubset_iff_of_subset (fun u hu ↦ ?_) |>.2 ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.trans hst⟩
      · simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hs.1]
        exact ⟨hs.2.1, hst⟩
      · simp
    have := Finset.card_lt_card hsub
    rw [hs.2.2, ht.2.2] at this
    exact lt_irrefl _ this
  rcases lt_trichotomy s t with h | h | h
  · exact absurd h (key hs ht)
  · exact h
  · exact absurd h (key ht hs)

end HexCoveringsTheory

namespace TauCeti.Delineation

open HexCoveringsTheory

variable {X ι : Type*} [TopologicalSpace X] {P : ι → X → ℝ[X]} (D : Delineation P)

/-- The positions in the common stack of the roots of the `k`-th member: the root functions in
which it has positive multiplicity. -/
def rootIndices (k : ι) : Finset (Fin D.count) :=
  Finset.univ.filter fun i ↦ 0 < D.multiplicity k i

/-- The increasing enumeration of `D.rootIndices k`. It sends the root index of the `k`-th
member to the position of that root in the common stack, at every point of the base. -/
def rootEmb (k : ι) : Fin (D.rootIndices k).card ↪o Fin D.count :=
  (D.rootIndices k).orderEmbOfFin rfl

theorem mem_rootIndices {k : ι} {i : Fin D.count} :
    i ∈ D.rootIndices k ↔ 0 < D.multiplicity k i := by
  simp [rootIndices]

theorem rootEmb_mem (k : ι) (b : Fin (D.rootIndices k).card) :
    D.rootEmb k b ∈ D.rootIndices k :=
  Finset.orderEmbOfFin_mem _ _ _

theorem exists_rootEmb_eq {k : ι} {i : Fin D.count} (hi : i ∈ D.rootIndices k) :
    ∃ b, D.rootEmb k b = i := by
  have : i ∈ Set.range (D.rootEmb k) := by
    rw [rootEmb, Finset.range_orderEmbOfFin]
    exact hi
  exact this

/-- Exactly `b` stack positions of roots of the `k`-th member lie below `D.rootEmb k b`. -/
theorem card_filter_lt_rootEmb (k : ι) (b : Fin (D.rootIndices k).card) :
    ((D.rootIndices k).filter (· < D.rootEmb k b)).card = b := by
  have h : (D.rootIndices k).filter (· < D.rootEmb k b) =
      (Finset.univ.filter (· < b)).map (D.rootEmb k).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hi, hlt⟩
      obtain ⟨c, rfl⟩ := D.exists_rootEmb_eq hi
      exact ⟨c, (D.rootEmb k).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨D.rootEmb_mem k c, (D.rootEmb k).lt_iff_lt.2 hc⟩
  rw [h, Finset.card_map, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The distinct real roots of a nonzero member are the stack values at its root indices. -/
theorem roots_toFinset_eq {k : ι} {x : X} (hk : P k x ≠ 0) :
    (P k x).roots.toFinset = (D.rootIndices k).image fun i ↦ D.root i x := by
  ext t
  simp only [Multiset.mem_toFinset, mem_roots hk, D.isRoot_iff hk, Finset.mem_image,
    mem_rootIndices]
  exact ⟨fun ⟨i, h, hi⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, h, hi⟩⟩

/-- A nonzero member has `(D.rootIndices k).card` distinct real roots at every point. -/
theorem card_roots_toFinset {k : ι} {x : X} (hk : P k x ≠ 0) :
    (P k x).roots.toFinset.card = (D.rootIndices k).card := by
  rw [D.roots_toFinset_eq hk,
    Finset.card_image_of_injective _ (D.strictMono_root x).injective]

/-- **Root index.** Over every point at which the `k`-th member is nonzero, its root of index
`a` is the stack root at position `D.rootEmb k a`. The embedding does not depend on the point. -/
theorem isIndexedRoot_iff {k : ι} {x : X} (hk : P k x ≠ 0) {a : ℕ} {t : ℝ} :
    IsIndexedRoot (P k x) a t ↔
      ∃ h : a < (D.rootIndices k).card, D.root (D.rootEmb k ⟨a, h⟩) x = t := by
  have hmono := D.strictMono_root x
  -- the number of distinct roots below a stack root of the member
  have hcount (b : Fin (D.rootIndices k).card) :
      ((P k x).roots.toFinset.filter (· < D.root (D.rootEmb k b) x)).card = b := by
    rw [D.roots_toFinset_eq hk, Finset.filter_image,
      Finset.card_image_of_injective _ hmono.injective]
    simp only [hmono.lt_iff_lt]
    exact D.card_filter_lt_rootEmb k b
  constructor
  · rintro ⟨-, hroot, hcard⟩
    obtain ⟨i, rfl, hi⟩ := (D.isRoot_iff hk t).1 hroot
    obtain ⟨b, rfl⟩ := D.exists_rootEmb_eq ((D.mem_rootIndices).2 hi)
    rw [hcount] at hcard
    subst hcard
    exact ⟨b.2, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨hk, (D.isRoot_iff hk _).2 ⟨_, rfl, (D.mem_rootIndices).1 (D.rootEmb_mem k _)⟩, ?_⟩
    exact hcount ⟨a, h⟩

/-- A member nonzero at one point is nonzero everywhere, so the root-index description holds
uniformly once it is checked that the member does not vanish at a sample. -/
theorem ne_zero_of_ne_zero (D : Delineation P) {k : ι} {x₀ : X} (hk : P k x₀ ≠ 0) (x : X) : P k x ≠ 0 :=
  (D.eq_zero_or_ne_zero k).resolve_left (fun h ↦ hk (h x₀)) x

end TauCeti.Delineation
