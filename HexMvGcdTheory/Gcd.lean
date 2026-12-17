/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcd
public import HexMvPolyTheory

public section

/-!
Transport of the checked multivariate gcd, content, and exact-division API to
Mathlib's `MvPolynomial (Fin n) R`.

Mathlib has no `NormalizedGCDMonoid` (indeed no `NormalizationMonoid`) on
`MvPolynomial`, so the gcd statements stay in terms of divisibility and the
`Associated` form that follows from them.  Maximality is proved in the
Mathlib-free core and merely mapped through `e`.
-/

namespace HexMvGcdTheory

open Hex
open Hex.MvPoly

universe u

noncomputable section

section Dvd

open scoped HexMvPolyTheory

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  [CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]

/-- Divisibility in `MvPoly` (quotient on the left) is Mathlib divisibility
after transport. -/
theorem dvd_iff (d f : MvPoly n R cmp) :
    MvPoly.instDvd.dvd d f ↔ HexMvPolyTheory.equiv d ∣ HexMvPolyTheory.equiv f := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨HexMvPolyTheory.equiv q, by rw [map_mul, _root_.mul_comm]⟩
  · rintro ⟨c, hc⟩
    refine ⟨HexMvPolyTheory.equiv.symm c, HexMvPolyTheory.equiv.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, hc, _root_.mul_comm]

/-- Mathlib-free constancy is total degree zero after transport. -/
theorem isConst_iff (p : MvPoly n R cmp) :
    MvPoly.IsConst p ↔ (HexMvPolyTheory.equiv p).totalDegree = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C, ← MvPolynomial.vars_eq_empty_iff_eq_C,
    Finset.eq_empty_iff_forall_notMem, MvPoly.IsConst,
    List.eq_nil_iff_forall_not_mem]
  refine forall_congr' fun i => not_congr ?_
  rw [HexMvPolyTheory.mem_vars_iff_degreeOf, MvPolynomial.mem_vars_iff_degreeOf_ne_zero,
    HexMvPolyTheory.equiv_apply]

end Dvd

section Gcd

/-! The executable coefficient laws for `Int` are stated against Lean core's
`Lean.Grind.CommRing Int`, which is not definitionally Mathlib's, so the
statements below are made at `Int` outside the `HexMvPolyTheory` scope. -/

variable {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

local notation "e" => HexMvPolyTheory.equiv (R := Int) (cmp := cmp)

/-- The transported gcd divides the left input. -/
theorem gcd_dvd_left (f h : MvPoly n Int cmp) : e (gcd f h) ∣ e f :=
  (dvd_iff _ _).mp (MvPoly.gcd_dvd_left f h)

/-- The transported gcd divides the right input. -/
theorem gcd_dvd_right (f h : MvPoly n Int cmp) : e (gcd f h) ∣ e h :=
  (dvd_iff _ _).mp (MvPoly.gcd_dvd_right f h)

/-- Every common Mathlib divisor divides the transported gcd. -/
theorem dvd_gcd (f h : MvPoly n Int cmp) (d : MvPolynomial (Fin n) ℤ)
    (hf : d ∣ e f) (hh : d ∣ e h) : d ∣ e (gcd f h) := by
  have hd : e ((e).symm d) = d := RingEquiv.apply_symm_apply _ d
  rw [← hd] at hf hh ⊢
  exact (dvd_iff _ _).mp
    (MvPoly.dvd_gcd f h _ ((dvd_iff _ _).mpr hf) ((dvd_iff _ _).mpr hh))

/-- The transported gcd is associated to every greatest common divisor in
the Mathlib sense. -/
theorem gcd_associated (f h : MvPoly n Int cmp)
    (g : MvPolynomial (Fin n) ℤ) (hgf : g ∣ e f) (hgh : g ∣ e h)
    (hmax : ∀ d, d ∣ e f → d ∣ e h → d ∣ g) :
    Associated (e (gcd f h)) g :=
  associated_of_dvd_dvd (hmax _ (gcd_dvd_left f h) (gcd_dvd_right f h))
    (dvd_gcd f h g hgf hgh)

/-- The cofactors reconstruct both inputs from the gcd. -/
theorem cofactors_spec (f h : MvPoly n Int cmp) :
    e f = e (gcd f h) * e (cofactors f h).1 ∧
      e h = e (gcd f h) * e (cofactors f h).2 := by
  obtain ⟨hf, hh⟩ := MvPoly.cofactors_spec f h
  exact ⟨by rw [← map_mul, ← hf], by rw [← map_mul, ← hh]⟩

/-- The transported cofactors are relatively prime: every common Mathlib
divisor is a unit. -/
theorem cofactors_relPrime (f h : MvPoly n Int cmp) :
    IsRelPrime (e (cofactors f h).1) (e (cofactors f h).2) := by
  intro d hl hr
  have hd : e ((e).symm d) = d := RingEquiv.apply_symm_apply _ d
  rw [← hd] at hl hr ⊢
  obtain ⟨u, hu⟩ := (polyIsUnit_iff _).mp
    (MvPoly.cofactors_coprime f h _ ((dvd_iff _ _).mpr hl) ((dvd_iff _ _).mpr hr))
  exact IsUnit.of_mul_eq_one (e u) (by rw [← map_mul, hu, map_one])

/-- The multivariate gcd, in Mathlib's terms: `gcd f h` is a greatest common
divisor of `e f` and `e h`, it is its own canonical associate, and the cofactors
reconstruct both inputs and have no common non-unit divisor. -/
theorem gcd_spec (f h : MvPoly n Int cmp) :
    e (gcd f h) ∣ e f ∧ e (gcd f h) ∣ e h ∧
      (∀ d, d ∣ e f → d ∣ e h → d ∣ e (gcd f h)) ∧
      MvPoly.polyNormalize (gcd f h) = gcd f h ∧
      e f = e (gcd f h) * e (cofactors f h).1 ∧
      e h = e (gcd f h) * e (cofactors f h).2 ∧
      ∀ d, d ∣ e (cofactors f h).1 → d ∣ e (cofactors f h).2 → IsUnit d :=
  ⟨gcd_dvd_left f h, gcd_dvd_right f h, dvd_gcd f h, MvPoly.gcd_normalized f h,
    (cofactors_spec f h).1, (cofactors_spec f h).2, cofactors_relPrime f h⟩

/-- Checked exact division succeeds with quotient `q` exactly when
`e f = e q * e g`, for a nonzero divisor. -/
theorem divExact?_eq_some {f g q : MvPoly n Int cmp} (hg : g ≠ 0) :
    divExact? f g = some q ↔ e f = e q * e g := by
  rw [divExact?_eq hg, ← map_mul]
  exact (e).injective.eq_iff.symm

/-- Checked exact division succeeds exactly on Mathlib divisibility, for a
nonzero divisor. -/
theorem divExact?_isSome {f g : MvPoly n Int cmp} (hg : g ≠ 0) :
    (divExact? f g).isSome ↔ e g ∣ e f := by
  constructor
  · intro hs
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
    exact (dvd_iff _ _).mp ⟨q, eq_mul_of_divExact?_eq_some hq⟩
  · intro hd
    exact divExact?_isSome_of_dvd hg ((dvd_iff _ _).mpr hd)

end Gcd

section Content

variable {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  [IsMonomialOrder cmp]
  (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']

/-- Named-variable content divides every coefficient of the recursive view. -/
theorem contentIn_dvd_coeff (p : MvPoly (n + 1) Int cmp) (k : Nat) :
    HexMvPolyTheory.equiv (R := Int) (cmp := cmp') (contentIn i cmp' p) ∣
      HexMvPolyTheory.equiv (R := Int) (cmp := cmp') ((toUnivariate i cmp' p).coeff k) :=
  (dvd_iff _ _).mp (MvPoly.contentIn_dvd_coeff i cmp' p k)

/-- Every common Mathlib divisor of the recursive-view coefficients divides
the named-variable content. -/
theorem dvd_contentIn (p : MvPoly (n + 1) Int cmp) (d : MvPolynomial (Fin n) ℤ)
    (hd : ∀ k, d ∣ HexMvPolyTheory.equiv (R := Int) (cmp := cmp') ((toUnivariate i cmp' p).coeff k)) :
    d ∣ HexMvPolyTheory.equiv (R := Int) (cmp := cmp') (contentIn i cmp' p) := by
  have hdd : HexMvPolyTheory.equiv (R := Int) (cmp := cmp')
      ((HexMvPolyTheory.equiv (R := Int) (cmp := cmp')).symm d) = d :=
    RingEquiv.apply_symm_apply _ d
  rw [← hdd] at hd ⊢
  exact (dvd_iff _ _).mp
    (MvPoly.dvd_contentIn i cmp' p _ fun k => (dvd_iff _ _).mpr (hd k))

/-- The named-variable primitive part of a nonzero polynomial is primitive:
every common Mathlib divisor of its recursive-view coefficients is a unit. -/
theorem primPartIn_primitive {p : MvPoly (n + 1) Int cmp} (hp : p ≠ 0)
    (d : MvPolynomial (Fin n) ℤ)
    (hd : ∀ k, d ∣ HexMvPolyTheory.equiv (R := Int) (cmp := cmp')
      ((toUnivariate i cmp' (primPartIn i cmp' p)).coeff k)) :
    IsUnit d := by
  have h := dvd_contentIn i cmp' (primPartIn i cmp' p) d hd
  rw [MvPoly.primPartIn_content i cmp' hp, map_one] at h
  exact isUnit_of_dvd_one h

/-- The content, embedded as a constant in the named variable, times the
primitive part reconstructs the input. -/
theorem contentIn_mul_primPartIn (p : MvPoly (n + 1) Int cmp) :
    HexMvPolyTheory.equiv (R := Int) (cmp := cmp) (constIn i cmp' (contentIn i cmp' p)) *
        HexMvPolyTheory.equiv (R := Int) (cmp := cmp) (primPartIn i cmp' p) =
      HexMvPolyTheory.equiv (R := Int) (cmp := cmp) p := by
  rw [← map_mul, MvPoly.contentIn_mul_primPartIn]

end Content

end

end HexMvGcdTheory
