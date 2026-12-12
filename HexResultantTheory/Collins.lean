/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexResultantTheory.Sylvester
public import TauCeti.Geometry.RealAlgebraic.Projection.Collins

public section

/-!
The executable Collins projection is Tau Ceti's.

`DensePoly.collinsProjectionWith det F` lists exactly the members of Tau
Ceti's `Finset.collinsProjection` of the converted family, for any determinant
algorithm `det` that agrees with the dependency-free Laplace determinant
(`mem_collinsProjectionWith`). Along an injective coefficient map `φ`, the
projection of the mapped family is the `φ`-image of the executable list
(`mem_collinsProjection_map`); this is the form used for multivariate
coefficients, where `φ` is the bridge to `MvPolynomial`.

The pieces are: reducta are truncations (`toPolynomial_reductum`,
`mem_reducta_toPolynomial`), the derivative commutes with conversion, degrees
are preserved, and each `pscWith` entry is Tau Ceti's `psc` at the same
formal degrees (`coeffMinorAt_eq_psc`).
-/

namespace Hex

universe u v

variable {R : Type u}

open HexPolyTheory (toPolynomial)

namespace DensePoly

section

variable [CommRing R] [DecidableEq R]

/-- Executable reducta are Tau Ceti's reducta. -/
theorem toPolynomial_reductum (p : DensePoly R) (k : Nat) :
    toPolynomial (p.reductum k) = (toPolynomial p).reductum k := by
  ext i
  rw [HexPolyTheory.coeff_toPolynomial, coeff_reductum, Polynomial.coeff_reductum,
    HexPolyTheory.coeff_toPolynomial]
  rfl

/-- The reducta of a converted polynomial are the conversions of its executable
reducta. -/
theorem mem_reducta_toPolynomial {p : DensePoly R} {r : Polynomial R} :
    r ∈ (toPolynomial p).reducta ↔ ∃ s ∈ p.reducta, toPolynomial s = r := by
  rw [Polynomial.mem_reducta]
  simp only [reducta, List.mem_map, List.mem_range]
  constructor
  · -- Tau Ceti's reducta range over every cutoff; those past the degree
    -- repeat the reductum at `natDegree + 1`.
    rintro ⟨k, rfl⟩
    refine ⟨p.reductum (min k (p.natDegree + 1)), ⟨_, by omega, rfl⟩, ?_⟩
    rw [toPolynomial_reductum, ← HexPolyTheory.natDegree_toPolynomial,
      ← Polynomial.reductum_reductum, Polynomial.reductum_natDegree_add_one]
  · rintro ⟨_, ⟨k, -, rfl⟩, rfl⟩
    exact ⟨k, (toPolynomial_reductum p k).symm⟩

namespace Subresultant

/-- A determinant algorithm is lawful when it agrees with the dependency-free
Laplace determinant. -/
def LawfulDet (det : ∀ {k : Nat}, SubresultantMinor.Square R k → R) : Prop :=
  ∀ {k : Nat} (M : SubresultantMinor.Square R k), det M = SubresultantMinor.det M

omit [DecidableEq R] in
/-- The Laplace determinant is lawful. -/
theorem lawfulDet_det : LawfulDet (R := R) SubresultantMinor.det := fun _ => rfl

variable {det : ∀ {k : Nat}, SubresultantMinor.Square R k → R}

/-- Each executable principal subresultant coefficient at the actual degrees is
Tau Ceti's `psc` at the same degrees. -/
theorem pscWith_eq_psc (hdet : LawfulDet det) (f g : DensePoly R) {j : Nat}
    (hj : j ≤ min f.natDegree g.natDegree) :
    pscWith det f.natDegree g.natDegree j f g =
      Polynomial.psc (toPolynomial f) (toPolynomial g)
        (toPolynomial f).natDegree (toPolynomial g).natDegree j := by
  unfold pscWith
  refine (hdet _).trans ?_
  rw [HexPolyTheory.natDegree_toPolynomial, HexPolyTheory.natDegree_toPolynomial]
  exact coeffMinorAt_eq_psc _ _ j f g (by rw [natDegree_eq_size_sub_one]; omega)
    (by rw [natDegree_eq_size_sub_one]; omega) hj

/-- The members of `pscsWith det f g` are Tau Ceti's principal subresultant
coefficients at the actual degrees. -/
theorem mem_pscsWith (hdet : LawfulDet det) (f g : DensePoly R) (a : R) :
    a ∈ pscsWith det f g ↔
      ∃ j ≤ min (toPolynomial f).natDegree (toPolynomial g).natDegree,
        Polynomial.psc (toPolynomial f) (toPolynomial g)
          (toPolynomial f).natDegree (toPolynomial g).natDegree j = a := by
  simp only [pscsWith, List.mem_map, List.mem_range, Nat.lt_succ_iff,
    HexPolyTheory.natDegree_toPolynomial]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [pscWith_eq_psc hdet f g hj, HexPolyTheory.natDegree_toPolynomial,
      HexPolyTheory.natDegree_toPolynomial]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [pscWith_eq_psc hdet f g hj, HexPolyTheory.natDegree_toPolynomial,
      HexPolyTheory.natDegree_toPolynomial]

end Subresultant

open Subresultant

/-- The coefficient entries of one executable reductum. -/
private theorem mem_coeffs (r : DensePoly R) (a : R) :
    a ∈ (List.range (r.natDegree + 1)).map r.coeff ↔
      ∃ i ≤ (toPolynomial r).natDegree, (toPolynomial r).coeff i = a := by
  simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff,
    HexPolyTheory.natDegree_toPolynomial, HexPolyTheory.coeff_toPolynomial]

open scoped Classical in
/-- Quantifying over the reducta of the converted family is quantifying over the
executable reducta. -/
private theorem exists_reducta_iff (F : List (DensePoly R))
    (Q : Polynomial R → Prop) :
    (∃ p ∈ (F.map toPolynomial).toFinset, ∃ r ∈ p.reducta, Q r) ↔
      ∃ r, (∃ p ∈ F, r ∈ p.reducta) ∧ Q (toPolynomial r) := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, r, hr, hQ⟩
    obtain ⟨s, hs, rfl⟩ := mem_reducta_toPolynomial.1 hr
    exact ⟨s, ⟨p, hp, hs⟩, hQ⟩
  · rintro ⟨s, ⟨p, hp, hs⟩, hQ⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, mem_reducta_toPolynomial.2 ⟨s, hs, rfl⟩, hQ⟩

variable {det : ∀ {k : Nat}, SubresultantMinor.Square R k → R}

open scoped Classical in
/-- **The executable Collins projection is Tau Ceti's.** For a lawful
determinant, the members of `collinsProjectionWith det F` are exactly the
members of `Finset.collinsProjection` of the converted family. -/
theorem mem_collinsProjectionWith (hdet : LawfulDet det)
    (F : List (DensePoly R)) (a : R) :
    a ∈ collinsProjectionWith det F ↔
      a ∈ (F.map toPolynomial).toFinset.collinsProjection := by
  rw [Finset.mem_collinsProjection]
  simp only [collinsProjectionWith, List.mem_append, List.mem_flatMap, List.mem_eraseDups,
    or_assoc]
  have hderiv (r : DensePoly R) :
      toPolynomial r.derivative = (toPolynomial r).derivative :=
    HexPolyTheory.toPolynomial_derivative r
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [exists_reducta_iff F fun r => ∃ i ≤ r.natDegree, r.coeff i = a]
    simp only [mem_coeffs]
  · rw [exists_reducta_iff F fun r =>
      ∃ j ≤ min r.natDegree r.derivative.natDegree,
        Polynomial.psc r r.derivative r.natDegree r.derivative.natDegree j = a]
    simp only [mem_pscsWith hdet, hderiv]
  · rw [exists_reducta_iff F fun r => ∃ q ∈ (F.map toPolynomial).toFinset,
      ∃ s ∈ q.reducta, ∃ j ≤ min r.natDegree s.natDegree,
        Polynomial.psc r s r.natDegree s.natDegree j = a]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [exists_reducta_iff F fun s => ∃ j ≤ min (toPolynomial r).natDegree s.natDegree,
      Polynomial.psc (toPolynomial r) s (toPolynomial r).natDegree s.natDegree j = a]
    simp only [mem_pscsWith hdet]

/-- The default executable Collins projection, with the Laplace determinant, is
Tau Ceti's. -/
theorem mem_collinsProjection (F : List (DensePoly R)) (a : R) :
    a ∈ collinsProjection F ↔
      a ∈ (F.map toPolynomial).toFinset.collinsProjection := by
  classical
  exact mem_collinsProjectionWith lawfulDet_det F a

end

open Subresultant

open scoped Classical in
/-- **Collins projection along an injective coefficient map.** If
`φ : R →+* A` is injective, the Collins projection of the family
`F.map (fun p => (toPolynomial p).map φ)` consists exactly of the `φ`-images
of the executable projection list. Injectivity keeps every formal degree
fixed. -/
theorem mem_collinsProjection_map [CommRing R] [DecidableEq R] {A : Type v}
    [CommRing A] {φ : R →+* A} (hφ : Function.Injective φ)
    {det : ∀ {k : Nat}, SubresultantMinor.Square R k → R} (hdet : LawfulDet det)
    (F : List (DensePoly R)) (a : A) :
    a ∈ (F.map fun p => (toPolynomial p).map φ).toFinset.collinsProjection ↔
      ∃ q ∈ collinsProjectionWith det F, φ q = a := by
  have hfam : (F.map fun p => (toPolynomial p).map φ).toFinset =
      (F.map toPolynomial).toFinset.image (Polynomial.map φ) := by
    ext q
    simp
  rw [hfam, Finset.collinsProjection_image_map hφ, Finset.mem_image]
  simp only [mem_collinsProjectionWith hdet]

end DensePoly
end Hex
