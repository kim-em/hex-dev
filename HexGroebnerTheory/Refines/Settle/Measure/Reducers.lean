/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Measure.Hull
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

@[expose] public section

/-! Successors of symbolic preprocessing.

When symbolic preprocessing processes a column `x` divisible by the leading
monomial `d` of a basis member `g`, it queues the support of the reducer
`X^(x - d) · g`. `Reducers.out m G x` collects these supports over every member
of `G` whose leading monomial divides `x`, so it does not depend on which
reducer the index returns. Each of its monomials is `x`, the reducer's own
leading monomial, or strictly smaller than `x` in the monomial order
(`Reducers.descent`), so `Hull.hull (out m G) seed` is a finite set that
contains the seed and is closed under reducer supports. It depends only on
`m`, `G` and the seed. -/

namespace HexGroebnerTheory.Refines.Settle.Reducers
open MvPolynomial

variable {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)

open Classical in
/-- The supports of all reducers of the column `x`: for every `g ∈ G` whose
leading monomial `d` divides `x`, the support of `g` shifted by `x - d`. -/
noncomputable def out (G : Finset (MvPolynomial σ R)) (x : σ →₀ ℕ) : Finset (σ →₀ ℕ) :=
  G.biUnion fun g => if m.degree g ≤ x then g.support.image (· + (x - m.degree g)) else ∅

variable {m}

/-- Every queued monomial is the processed column or strictly below it. -/
theorem descent (G : Finset (MvPolynomial σ R)) (x : σ →₀ ℕ) :
    ∀ y ∈ out m G x, y = x ∨ m.toSyn y < m.toSyn x := by
  classical
  intro y hy
  simp only [out, Finset.mem_biUnion] at hy
  obtain ⟨g, -, hy⟩ := hy
  split at hy
  · rename_i hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    have hx : m.degree g + (x - m.degree g) = x := add_tsub_cancel_of_le hd
    rcases eq_or_ne s (m.degree g) with rfl | hne
    · exact .inl hx
    · refine .inr ?_
      have hlt : m.toSyn s < m.toSyn (m.degree g) := lt_of_le_of_ne (m.le_degree hs)
        (fun h => hne (m.toSyn.injective h))
      conv_rhs => rw [← hx]
      rw [map_add, map_add]
      exact add_lt_add_left hlt _
  · simp at hy

/-- The descent relation of symbolic preprocessing is well-founded. -/
theorem wf : WellFounded (fun y x : σ →₀ ℕ => m.toSyn y < m.toSyn x) :=
  InvImage.wf m.toSyn wellFounded_lt

/-- The support of a reducer of the column `x` is among the successors of `x`. -/
theorem support_subset {G : Finset (MvPolynomial σ R)} {g : MvPolynomial σ R} (hg : g ∈ G)
    {x : σ →₀ ℕ} (hd : m.degree g ≤ x) :
    (monomial (x - m.degree g) (1 : R) * g).support ⊆ out m G x := by
  classical
  intro y hy
  rw [mem_support_iff, coeff_monomial_mul'] at hy
  split at hy
  · rename_i hle
    simp only [out, Finset.mem_biUnion]
    refine ⟨g, hg, ?_⟩
    simp only [hd, ↓reduceIte]
    refine Finset.mem_image.mpr ⟨y - (x - m.degree g), ?_, tsub_add_cancel_of_le hle⟩
    rw [mem_support_iff]
    intro h; exact hy (by rw [h, mul_zero])
  · exact absurd rfl hy

/-- **Closure finiteness.** The monomials reachable from `seed` through reducer
supports form the finite set `Hull.hull (out m G) seed`, which contains the
seed and every reducer support of each of its members. -/
theorem hull_spec (G : Finset (MvPolynomial σ R)) (seed : Finset (σ →₀ ℕ)) :
    seed ⊆ Hull.hull (out m G) seed ∧
      ∀ x ∈ Hull.hull (out m G) seed, ∀ g ∈ G, m.degree g ≤ x →
        (monomial (x - m.degree g) (1 : R) * g).support ⊆ Hull.hull (out m G) seed :=
  ⟨Hull.seed_subset wf (descent G) seed, fun _ hx _ hg hd =>
    (support_subset hg hd).trans (Hull.out_subset wf (descent G) hx)⟩

end HexGroebnerTheory.Refines.Settle.Reducers
