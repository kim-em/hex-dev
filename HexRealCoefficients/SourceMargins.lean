/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.CommonPresentation

public section

/-!
Strict enclosure margins for selected source roots.

Both atom certificate forms place the selected root in an open region: the
Newton-Kantorovich form in the open square and the Pellet form in the open
circumscribed disc. The open square lies in the open disc, so the selected root
of every refined isolation lies strictly inside its circumscribed disc. For a
real root `x` of a square with centre `(re, im)` and half-width `w`, this is the
strict squared-radius margin `0 < 2w² - im² - (x - re)²` evaluated by
`CommonPresentation.discSlack`.
-/

namespace HexRootsTheory

namespace DyadicSquare

/-- The open square lies in the open circumscribed disc. -/
theorem openSquare_subset_disc (s : Hex.DyadicSquare) : openSquare s ⊆ disc s := by
  intro z hz
  have hmax : max |(z - center s).re| |(z - center s).im| < halfWidth s := hz
  have hre : |(z - center s).re| < halfWidth s := lt_of_le_of_lt (le_max_left _ _) hmax
  have him : |(z - center s).im| < halfWidth s := lt_of_le_of_lt (le_max_right _ _) hmax
  have hw : 0 < halfWidth s := by rw [halfWidth_eq]; positivity
  have hsq : ‖z - center s‖ ^ 2 < (halfWidth s * √2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (z - center s).re * (z - center s).re < halfWidth s ^ 2 := by
      rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (z - center s).re]
    have h2 : (z - center s).im * (z - center s).im < halfWidth s ^ 2 := by
      rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (z - center s).im]
    linarith
  have hr : 0 ≤ halfWidth s * √2 := by positivity
  have hlt : ‖z - center s‖ < halfWidth s * √2 :=
    lt_of_pow_lt_pow_left₀ 2 hr hsq
  rw [disc, Metric.mem_ball, dist_eq_norm]
  simpa [radius_eq, halfWidth_eq] using hlt

end DyadicSquare

/-- The selected root of an atom lies in the open circumscribed disc of its
stored square. -/
theorem DyadicRootIsolation.root_mem_disc {p : Hex.ZPoly}
    (iso : Hex.DyadicRootIsolation p) :
    DyadicRootIsolation.root iso ∈ DyadicSquare.disc iso.square := by
  have h := (DyadicRootIsolation.root_spec iso).2.1
  rw [DyadicRootIsolation.openRegion] at h
  split at h
  · exact DyadicSquare.openSquare_subset_disc iso.square h
  · exact h

/-- The selected root of a refined isolation lies in the open circumscribed disc
of its stored square. -/
theorem RefinedIsolation.root_mem_disc {p : Hex.ZPoly} (i : Hex.RefinedIsolation p) :
    RefinedIsolation.root i ∈ DyadicSquare.disc i.1.square := by
  have h := (RefinedIsolation.root_spec i).2.1
  rw [DyadicRootIsolation.openRegion] at h
  split at h
  · exact DyadicSquare.openSquare_subset_disc i.1.square h
  · exact h

end HexRootsTheory

namespace Hex.RCF.RealCoefficients.CommonPresentation

/-- A real point of a square's open circumscribed disc has a strictly positive
squared-radius margin. This is the converse of `mem_disc` for the open disc. -/
theorem slack_pos (sourceSquare : DyadicSquare) (x : ℝ)
    (hx : (x : ℂ) ∈ HexRootsTheory.DyadicSquare.disc sourceSquare) :
    0 < 2 * (sourceSquare.halfWidth.toRat : ℝ) ^ 2 -
      (sourceSquare.im.toRat : ℝ) ^ 2 -
      (x - (sourceSquare.re.toRat : ℝ)) ^ 2 := by
  let z : ℂ := (x : ℂ) - HexRootsTheory.DyadicSquare.center sourceSquare
  have hre : z.re = x - (sourceSquare.re.toRat : ℝ) := by
    simp [z, HexRootsTheory.DyadicSquare.center_eq,
      Hex.DyadicSquare.center, HexRootsTheory.Dyadic.toReal]
  have him : z.im = -(sourceSquare.im.toRat : ℝ) := by
    simp [z, HexRootsTheory.DyadicSquare.center_eq,
      Hex.DyadicSquare.center, HexRootsTheory.Dyadic.toReal]
  have hwidth : (sourceSquare.halfWidth.toRat : ℝ) =
      HexRootsTheory.DyadicSquare.halfWidth sourceSquare := by
    change HexRootsTheory.Dyadic.toReal sourceSquare.halfWidth = _
    simp [Hex.DyadicSquare.halfWidth]
  have hradius : HexRootsTheory.DyadicSquare.radius sourceSquare =
      (sourceSquare.halfWidth.toRat : ℝ) * Real.sqrt 2 := by
    rw [HexRootsTheory.DyadicSquare.radius_eq,
      ← HexRootsTheory.DyadicSquare.halfWidth_eq, ← hwidth]
  have hdist : ‖z‖ < HexRootsTheory.DyadicSquare.radius sourceSquare := by
    have := Metric.mem_ball.mp hx
    simpa only [dist_eq_norm] using this
  have hsq : ‖z‖ ^ 2 < HexRootsTheory.DyadicSquare.radius sourceSquare ^ 2 :=
    pow_lt_pow_left₀ hdist (norm_nonneg z) (by norm_num)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hradius,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith

/-- The value of a real algebraic number has a strictly positive
squared-radius margin in its stored isolating square: the `margins` premise of
`build_complete` for a source coordinate denoting `a.toReal`. -/
theorem source_slack_pos (a : RealAlgebraicNumber) :
    0 < 2 * (a.toAlgebraic.rep.1.square.halfWidth.toRat : ℝ) ^ 2 -
      (a.toAlgebraic.rep.1.square.im.toRat : ℝ) ^ 2 -
      (a.toReal - (a.toAlgebraic.rep.1.square.re.toRat : ℝ)) ^ 2 := by
  apply slack_pos
  rw [RealAlgebraicNumber.ofReal_toReal]
  exact HexRootsTheory.RefinedIsolation.root_mem_disc a.toAlgebraic.rep

/-- The executable margin `discSlack` is positive at any common-field
coordinate whose value is a real algebraic number's value, measured against
that number's stored isolating square. -/
theorem discSlack_pos {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (a : RealAlgebraicNumber)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (hv : Field.value (Field.literalRep p s hw hp) v = a.toReal) :
    0 < Field.value (Field.literalRep p s hw hp)
      (discSlack a.toAlgebraic.rep.1.square v) := by
  rw [discSlack_value hw hp hreal, hv]
  exact source_slack_pos a

end Hex.RCF.RealCoefficients.CommonPresentation

/--
info: 'HexRootsTheory.DyadicSquare.openSquare_subset_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HexRootsTheory.DyadicSquare.openSquare_subset_disc

/--
info: 'HexRootsTheory.RefinedIsolation.root_mem_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HexRootsTheory.RefinedIsolation.root_mem_disc

/--
info: 'Hex.RCF.RealCoefficients.CommonPresentation.source_slack_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.RealCoefficients.CommonPresentation.source_slack_pos

/--
info: 'Hex.RCF.RealCoefficients.CommonPresentation.discSlack_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.RealCoefficients.CommonPresentation.discSlack_pos
