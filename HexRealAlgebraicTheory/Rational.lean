/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealAlgebraicTheory.Algebraic
public import HexNumberFieldTheory.Interval
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

public section

/-! Exact rational recognition from the canonical minimal polynomial. -/

namespace Hex.RealAlgebraicNumber

/-- Rational construction is injective. -/
theorem ofRat_injective : Function.Injective ofRat := by
  intro p q h
  have hr := congrArg toReal h
  simpa only [ofRat_toReal, Rat.cast_inj] using hr

/-- A linear stored polynomial determines the rational value by its two coefficients. -/
theorem eq_of_degree_one (a : RealAlgebraicNumber) (hd : a.toAlgebraic.p.natDegree = 1) :
    a = ofRat (-(a.toAlgebraic.p.coeff 0 : Rat) / (a.toAlgebraic.p.coeff 1 : Rat)) := by
  let p := HexRootsTheory.toPolyℂ a.toAlgebraic.p
  have hdeg : p.natDegree = 1 := (HexRootsTheory.natDegree_toPolyℂ _).trans hd
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hc : p.coeff 1 ≠ 0 := by
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have hz : p.eval a.toAlgebraic.toComplex = 0 :=
    AlgebraicRoot.toComplex_isRoot a.toAlgebraic.toRoot
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg)] at hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hz
  apply ext
  apply AlgebraicNumber.toComplex_injective
  rw [ofRat_toAlgebraic, AlgebraicNumber.ofRat_toComplex]
  push_cast
  rw [← HexRootsTheory.coeff_toPolyℂ a.toAlgebraic.p 0,
    ← HexRootsTheory.coeff_toPolyℂ a.toAlgebraic.p 1]
  apply (eq_div_iff hc).mpr
  linear_combination hz

/-- A rational canonical value has a linear stored minimal polynomial. -/
theorem ofRat_degree (q : Rat) : (ofRat q).toAlgebraic.p.natDegree = 1 := by
  rw [ofRat_toAlgebraic]
  let a := AlgebraicNumber.ofRat q
  have hlc : (a.p.leadingCoeff : Rat) ≠ 0 := by exact_mod_cast ne_of_gt a.pos_lc
  have h := congrArg Polynomial.natDegree (AlgebraicNumber.p_eq_minpoly a)
  rw [Polynomial.natDegree_smul _ (inv_ne_zero hlc)] at h
  have hq : a.toComplex = algebraMap Rat ℂ q := AlgebraicNumber.ofRat_toComplex q
  rw [hq, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at h
  rw [HexPolyZTheory.toPolyℚ,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
    HexPolyTheory.natDegree_toPolynomial] at h
  exact h

/-- Rational recognition is sound and complete, including at zero. -/
theorem toRat?_eq_some (a : RealAlgebraicNumber) (q : Rat) :
    a.toRat? = some q ↔ a = ofRat q := by
  constructor
  · intro h
    rw [toRat?_formula] at h
    split at h
    · rename_i hd
      have heq := Option.some.inj h
      rw [← heq]
      exact eq_of_degree_one a hd
    · cases h
  · intro h
    subst a
    have hd := ofRat_degree q
    have heq := eq_of_degree_one (ofRat q) hd
    have hq := ofRat_injective heq
    rw [toRat?_formula]
    rw [ite_eq_left hd]
    exact congrArg some hq.symm

/-- An excluding real interval certifies the order of the isolated root
against `q`. -/
theorem squareOrder?_sound {p : ZPoly} (a : RefinedIsolation p) {q : Rat} {o : Ordering}
    (h : squareOrder? a.1.square q = some o) : Ord.compare a.root.re (q : ℝ) = o := by
  have hb := (Interval.bounds a).1
  simp only [HexRootsTheory.Dyadic.toReal] at hb
  unfold squareOrder? at h
  split at h
  · rename_i hlt
    have : a.root.re < q := lt_of_le_of_lt hb.2 (by exact_mod_cast hlt)
    exact (compare_lt_iff_lt.mpr this).trans (Option.some.inj h)
  · split at h
    · rename_i hgt
      have : (q : ℝ) < a.root.re := lt_of_lt_of_le (by exact_mod_cast hgt) hb.1
      exact (compare_gt_iff_gt.mpr this).trans (Option.some.inj h)
    · contradiction

/-- Refinement along any schedule keeps the isolated root, so a decided
search certifies its order against `q`. -/
theorem searchRat_sound {p : ZPoly} (q : Rat) (targets : List Int) (a : RefinedIsolation p)
    {o : Ordering} (h : searchRat q targets a = some o) : Ord.compare a.root.re (q : ℝ) = o := by
  induction targets generalizing a with
  | nil =>
    cases hp : squareOrder? a.1.square q with
    | none => simp [searchRat, hp] at h
    | some w =>
      have hw : w = o := by simpa [searchRat, hp] using h
      subst hw
      exact squareOrder?_sound a hp
  | cons t ts ih =>
    rw [searchRat] at h
    cases hp : squareOrder? a.1.square q with
    | some w =>
      have hw : w = o := by simpa [hp] using h
      subst hw
      exact squareOrder?_sound a hp
    | none =>
      simp only [hp] at h
      obtain ⟨ar, har, h⟩ := Option.bind_eq_some_iff.mp h
      have hra : ar.1.root = a.root :=
        HexRootsTheory.RefinedIsolation.refineTo_root a t .nkThenPellet har
      have hout := ih ar.1 h
      rwa [hra] at hout

/-- Comparison with a rational is comparison with its canonical embedding. -/
theorem compareRat_eq (a : RealAlgebraicNumber) (q : Rat) :
    a.compareRat q = compare a (ofRat q) := by
  rw [compare_eq, ofRat_toReal]
  have hre : a.toReal = a.toAlgebraic.rep.root.re := rfl
  unfold compareRat
  split
  · rename_i r hr
    rw [(toRat?_eq_some a r).mp hr, ofRat_toReal]
    split
    · rename_i h
      exact (compare_lt_iff_lt.mpr (by exact_mod_cast h)).symm
    · split
      · rename_i h
        subst h
        exact (compare_eq_iff_eq.mpr rfl).symm
      · rename_i h1 h2
        have : q < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        exact (compare_gt_iff_gt.mpr (by exact_mod_cast this)).symm
  · dsimp only
    split
    · rename_i o ho
      rw [hre]
      exact (squareOrder?_sound _ ho).symm
    · split
      · rename_i o ho
        rw [hre]
        exact (searchRat_sound q _ _ ho).symm
      · rw [compare_eq, ofRat_toReal]

/-- `ltRat` is strict order against the canonical embedding of `q`. -/
theorem ltRat_iff (a : RealAlgebraicNumber) (q : Rat) : a.ltRat q = true ↔ a < ofRat q := by
  simp only [ltRat, beq_iff_eq, compareRat_eq]
  rfl

/-- `gtRat` is strict order of the canonical embedding of `q` against `a`. -/
theorem gtRat_iff (a : RealAlgebraicNumber) (q : Rat) : a.gtRat q = true ↔ ofRat q < a := by
  simp only [gtRat, beq_iff_eq, compareRat_eq, compare_eq, lt_iff, compare_gt_iff_gt]

end Hex.RealAlgebraicNumber
