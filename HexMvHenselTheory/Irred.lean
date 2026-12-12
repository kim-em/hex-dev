/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel
public import HexMvPolyTheory
public import HexPolyZTheory.PolynomialEquivalence

public section

/-!
The Mathlib-free irreducibility predicate `Hex.MvHensel.Irred` is Mathlib's
`Irreducible` after transport along any multiplicative bijection, in
particular along the executable-to-Mathlib equivalences for multivariate and
dense integer polynomials.
-/

namespace HexMvHenselTheory

open Hex

open scoped HexMvPolyTheory

universe u v

section Generic

variable {α : Type u} {M : Type v} [One α] [Mul α] [CommMonoid M]

/-- A right inverse in the source is a unit after transport. -/
theorem exists_mul_eq_one_iff (φ : α ≃ M) (h1 : φ 1 = 1)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (a : α) :
    (∃ u, a * u = 1) ↔ IsUnit (φ a) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨φ u, by rw [← hmul, hu, h1]⟩
  · rintro ⟨v, hv⟩
    refine ⟨φ.symm v, φ.injective ?_⟩
    rw [hmul, φ.apply_symm_apply, hv, h1]

/-- `Irred` is `Irreducible` along a multiplicative bijection. -/
theorem irred_iff_of_equiv (φ : α ≃ M) (h1 : φ 1 = 1)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (p : α) :
    MvHensel.Irred p ↔ Irreducible (φ p) := by
  have hu := exists_mul_eq_one_iff φ h1 hmul
  rw [irreducible_iff, MvHensel.Irred, hu]
  refine and_congr Iff.rfl ⟨fun h a b hab => ?_, fun h g k hgk => ?_⟩
  · have := h (φ.symm a) (φ.symm b) (φ.injective (by
      rw [hmul, φ.apply_symm_apply, φ.apply_symm_apply, hab]))
    rwa [hu, hu, φ.apply_symm_apply, φ.apply_symm_apply] at this
  · rw [hu, hu]
    exact h (show φ p = φ g * φ k by rw [hgk, hmul])

end Generic

/-- Mathlib-free irreducibility of an executable multivariate integer
polynomial is Mathlib's irreducibility of its image. -/
theorem irred_iff {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (p : MvPoly n Int cmp) :
    MvHensel.Irred p ↔ Irreducible (HexMvPolyTheory.equiv p) :=
  irred_iff_of_equiv HexMvPolyTheory.equiv.toEquiv
    (map_one HexMvPolyTheory.equiv) (map_mul HexMvPolyTheory.equiv) p

/-- Mathlib-free irreducibility of a dense integer polynomial is Mathlib's
irreducibility of its image in `Polynomial ℤ`. -/
theorem irred_iff_zpoly (F : ZPoly) :
    MvHensel.Irred F ↔ Irreducible (HexPolyZTheory.equiv F) :=
  irred_iff_of_equiv HexPolyZTheory.equiv.toEquiv
    HexPolyZTheory.toPolynomial_one (map_mul HexPolyZTheory.equiv) F

end HexMvHenselTheory
