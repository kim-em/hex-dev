/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.FractionRing

public section

/-!
# Primitive polynomials with nonzero resultants

Over a domain, a nonzero resultant certifies that two primitive polynomials are relatively prime,
and a nonzero resultant of a primitive polynomial with its derivative certifies that it is
squarefree: over the fraction field the polynomials are coprime, so a common factor, or a
repeated one, is a constant, and constant factors of a primitive polynomial are units. Neither
needs unique factorization.

These are the basis conditions of McCallum's projection, which the certificate checker of
`HexCAD` verifies by computing resultants.
-/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- A polynomial with a unit coefficient is primitive. -/
theorem isPrimitive_of_isUnit_coeff {p : R[X]} {i : ℕ} (h : IsUnit (p.coeff i)) :
    p.IsPrimitive := by
  rintro r ⟨q, rfl⟩
  exact isUnit_of_dvd_unit ⟨q.coeff i, by rw [coeff_C_mul]⟩ h

variable [IsDomain R]

/-- Over a domain, a polynomial whose image over the fraction field is a unit, and whose
constant divisors are units, is a unit. -/
theorem isUnit_of_isUnit_map_fractionRing {f q : R[X]} (hf : f.IsPrimitive) (hq : q ∣ f)
    (hu : IsUnit (q.map (algebraMap R (FractionRing R)))) : IsUnit q := by
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hdeg : q.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg] at hq ⊢
  exact isUnit_C.mpr (hf _ hq)

omit [IsDomain R] in
/-- The resultant at the actual degrees commutes with the inclusion into the fraction field. -/
theorem resultant_map_fractionRing (f g : R[X]) :
    resultant (f.map (algebraMap R (FractionRing R))) (g.map (algebraMap R (FractionRing R))) =
      algebraMap R (FractionRing R) (resultant f g) := by
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hf := natDegree_map_eq_of_injective hinj f
  have hg := natDegree_map_eq_of_injective hinj g
  calc resultant (f.map _) (g.map _)
      = resultant (f.map (algebraMap R (FractionRing R))) (g.map (algebraMap R (FractionRing R)))
          f.natDegree g.natDegree := by rw [hf, hg]
    _ = _ := resultant_map_map f g _ _ _

/-- Over a domain, a nonzero polynomial with a nonzero resultant against `g` is coprime to `g`
over the fraction field. -/
theorem isCoprime_map_fractionRing_of_resultant_ne_zero {f g : R[X]} (hf : f ≠ 0)
    (h : resultant f g ≠ 0) :
    IsCoprime (f.map (algebraMap R (FractionRing R))) (g.map (algebraMap R (FractionRing R))) := by
  have hinj := IsFractionRing.injective R (FractionRing R)
  by_contra hc
  apply h
  apply hinj
  rw [← resultant_map_fractionRing, map_zero, resultant_eq_zero_iff]
  exact ⟨Or.inl ((Polynomial.map_ne_zero_iff hinj).mpr hf), hc⟩

/-- Over a domain, a common divisor of a nonzero polynomial and one with which its resultant is
nonzero has degree zero. -/
theorem natDegree_eq_zero_of_resultant_ne_zero {f g d : R[X]} (hf : f ≠ 0)
    (h : resultant f g ≠ 0) (hdf : d ∣ f) (hdg : d ∣ g) : d.natDegree = 0 := by
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R))]
  exact natDegree_eq_zero_of_isUnit
    ((isCoprime_map_fractionRing_of_resultant_ne_zero hf h).isUnit_of_dvd'
      (Polynomial.map_dvd _ hdf) (Polynomial.map_dvd _ hdg))

/-- Two primitive polynomials over a domain with a nonzero resultant are relatively prime. -/
theorem IsPrimitive.isRelPrime_of_resultant_ne_zero {f g : R[X]} (hf : f.IsPrimitive)
    (h : resultant f g ≠ 0) : IsRelPrime f g := by
  intro d hdf hdg
  refine isUnit_of_isUnit_map_fractionRing hf hdf ?_
  exact (isCoprime_map_fractionRing_of_resultant_ne_zero hf.ne_zero h).isUnit_of_dvd'
    (Polynomial.map_dvd _ hdf) (Polynomial.map_dvd _ hdg)

/-- A primitive polynomial over a domain whose resultant with its derivative is nonzero is
squarefree. -/
theorem IsPrimitive.squarefree_of_resultant_derivative_ne_zero {f : R[X]} (hf : f.IsPrimitive)
    (h : resultant f (derivative f) ≠ 0) : Squarefree f := by
  intro q hq
  have hsep : (f.map (algebraMap R (FractionRing R))).Separable := by
    rw [Separable, derivative_map]
    exact isCoprime_map_fractionRing_of_resultant_ne_zero hf.ne_zero h
  refine isUnit_of_isUnit_map_fractionRing hf (dvd_trans (dvd_mul_right q q) hq) ?_
  exact hsep.squarefree _ (by rw [← Polynomial.map_mul]; exact Polynomial.map_dvd _ hq)

end Polynomial
