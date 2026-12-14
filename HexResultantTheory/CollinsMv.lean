/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexResultantTheory.Collins
public import HexMvPolyTheory.Recursive
public import TauCeti.Geometry.RealAlgebraic.SignInvariant

public section

/-!
The Collins projection of multivariate integer families.

For a list `P` of executable `MvPoly (n + 1) ℤ` polynomials, view each member
as a polynomial in its first variable over the remaining `n` variables
(`toUnivariate 0`) and run the executable Collins projection. Its image under
`toMvPolynomial` is, up to the sign of each member, Tau Ceti's
`Finset.collinsProjection` of the family
`P.map (MvPolynomial.finSuccEquiv ℤ n ∘ toMvPolynomial)`, which is the family
of Tau Ceti's delineability theorem with `A = ℤ`
(`exists_mem_collinsProjection_finSuccEquiv`).

**Coordinate convention.** Like Tau Ceti's `MvPolynomial.finSuccEquiv` and
`Fin.cons`, the distinguished variable is coordinate `0`, and the base
coordinates `1, …, n` are renumbered `0, …, n - 1`. A caller whose new variable
is the last coordinate (`Fin.snoc`) must first rename the variables, and supply
the corresponding identification of the base points.

**Stored representatives.** A checker may store, in place of each computed
projection member `q`, a representative `q'` with a checked identity
`C c * q = q'` for a nonzero integer `c`, or a checked `q = 0`.
Sign-invariance of every stored representative then gives the
sign-invariance hypothesis of Tau Ceti's delineability theorem for the whole
projection (`signInvariant_collinsProjection_of_scaled`).
-/

namespace Hex

open HexPolyTheory (toPolynomial)
open HexMvPolyTheory
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp']

namespace DensePoly

open Subresultant

/-- The recursive view at the first variable, mapped to `MvPolynomial`
coefficients, is Mathlib's `MvPolynomial.finSuccEquiv`. -/
private theorem map_toPolynomial_toUnivariate (p : MvPoly (n + 1) Int cmp) :
    (toPolynomial (toUnivariate 0 cmp' p)).map (equiv (cmp := cmp')).toRingHom =
      MvPolynomial.finSuccEquiv Int n (toMvPolynomial p) := by
  apply Polynomial.ext
  intro e
  apply MvPolynomial.ext
  intro d
  rcases (monoEquiv (n := n)).surjective d with ⟨m, rfl⟩
  simp [toUnivariate_coeff, MvPolynomial.finSuccEquiv_coeff_coeff]
  rw [← monoEquiv_insertZero, coeff_toMvPolynomial]

/-- **The multivariate Collins projection.** For a lawful determinant `det` on
`MvPoly n ℤ`, every member of Tau Ceti's Collins projection of the family
`P.map (MvPolynomial.finSuccEquiv ℤ n ∘ toMvPolynomial)` is, up to sign, the
`toMvPolynomial`-image of a member of the executable projection of `P`, viewed
in its first variable. -/
theorem exists_mem_collinsProjection_finSuccEquiv
    {det : ∀ {k : Nat}, SubresultantMinor.Square (MvPoly n Int cmp') k →
      MvPoly n Int cmp'}
    (hdet : LawfulDet det) (P : List (MvPoly (n + 1) Int cmp))
    {a : MvPolynomial (Fin n) Int}
    (ha : open scoped Classical in
      a ∈ Finset.collinsProjection
        (P.map fun p => MvPolynomial.finSuccEquiv Int n (toMvPolynomial p)).toFinset) :
    ∃ q ∈ collinsProjectionWith det (P.map (toUnivariate 0 cmp')),
      a = toMvPolynomial q ∨ a = -toMvPolynomial q := by
  classical
  have hP : (P.map fun p => MvPolynomial.finSuccEquiv Int n (toMvPolynomial p)) =
      (P.map (toUnivariate 0 cmp')).map fun p =>
        (toPolynomial p).map (equiv (cmp := cmp')).toRingHom := by
    simp only [List.map_map]
    congr 1
    funext p
    exact (map_toPolynomial_toUnivariate p).symm
  rw [hP] at ha
  obtain ⟨q, hq, h⟩ := exists_mem_collinsProjection_map (R := MvPoly n Int cmp')
    (φ := (equiv (cmp := cmp') (R := Int)).toRingHom)
    (by exact (equiv (cmp := cmp') (R := Int)).injective) hdet
    (P.map (toUnivariate 0 cmp')) (a := a) (by convert ha)
  exact ⟨q, hq, by simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, equiv_apply] using h⟩

end DensePoly

open DensePoly.Subresultant TauCeti

/-- Multiplying by a nonzero real constant does not change sign-invariance. -/
private theorem signInvariant_of_mul {α : Type*} {f : α → ℝ} {S : Set α}
    {c : ℝ} (hc : c ≠ 0) (h : SignInvariant (fun x => c * f x) S) :
    SignInvariant f S := by
  rw [signInvariant_def] at h ⊢
  intro x hx y hy
  have hxy := h x hx y hy
  simp only [sign_mul] at hxy
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [sign_neg hneg] at hxy
    simpa using hxy
  · rw [sign_pos hpos] at hxy
    simpa using hxy

/-- **Sign-invariance of the Collins projection from stored representatives.**
Suppose every member `q` of the executable projection of `P` is zero, or has a
stored representative `q'` with `C c * q = q'` for a nonzero integer `c`. If
every stored representative is sign-invariant on `S`, then every member of Tau
Ceti's Collins projection of the family
`P.map (MvPolynomial.finSuccEquiv ℤ n ∘ toMvPolynomial)` is sign-invariant on
`S`. This is the projection hypothesis of
`nonempty_delineation_of_signInvariant_collinsProjection` at
`φ = Int.castRingHom ℝ`. -/
theorem signInvariant_collinsProjection_of_scaled
    {det : ∀ {k : Nat}, SubresultantMinor.Square (MvPoly n Int cmp') k →
      MvPoly n Int cmp'}
    (hdet : LawfulDet det) (P : List (MvPoly (n + 1) Int cmp))
    (S : Set (Fin n → ℝ)) (stored : List (MvPoly n Int cmp'))
    (hcover : ∀ q ∈ DensePoly.collinsProjectionWith det (P.map (toUnivariate 0 cmp')),
      q = 0 ∨ ∃ c : Int, c ≠ 0 ∧ MvPoly.C c * q ∈ stored)
    (hsign : ∀ q' ∈ stored,
      SignInvariant (fun x => MvPolynomial.eval₂ (Int.castRingHom ℝ) x
        (toMvPolynomial q')) S) :
    open scoped Classical in
    ∀ q ∈ Finset.collinsProjection
        (P.map fun p => MvPolynomial.finSuccEquiv Int n (toMvPolynomial p)).toFinset,
      SignInvariant (fun x => MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S := by
  intro a ha
  obtain ⟨q, hq, hpm⟩ := DensePoly.exists_mem_collinsProjection_finSuccEquiv hdet P ha
  suffices h : SignInvariant (fun x => MvPolynomial.eval₂ (Int.castRingHom ℝ) x
      (toMvPolynomial q)) S by
    rcases hpm with rfl | rfl
    · exact h
    · refine signInvariant_of_mul (c := -1) (by norm_num) ?_
      simpa only [MvPolynomial.eval₂_neg, neg_one_mul, _root_.neg_neg] using h
  rcases hcover q hq with rfl | ⟨c, hc, hmem⟩
  · simp [toMvPolynomial_zero]
  · refine signInvariant_of_mul (c := (c : ℝ)) (Int.cast_ne_zero.2 hc) ?_
    have h := hsign _ hmem
    simp only [toMvPolynomial_mul, toMvPolynomial_C, MvPolynomial.eval₂_mul,
      eq_intCast] at h
    convert h using 2 with x
    congr 1
    exact (map_intCast (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) c).symm

/-! Trust-surface regression check for the multivariate projection glue. -/

/--
info: 'Hex.signInvariant_collinsProjection_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms signInvariant_collinsProjection_of_scaled

end Hex
