/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoveringsTheory.Tactic

/-! `nra` on representative goals: a universal goal refuted with McCallum's
projection, one with local hypotheses, one whose refutation falls back to
Collins' projection, and existential goals with irrational algebraic models. -/

public section
namespace Hex.Coverings.ProofProbe

/-- Two variables, one quadratic atom. -/
theorem amGm : ∀ x y : ℝ, x * x + y * y ≥ 2 * x * y := by nra

/-- A hypothesis cutting out the unit circle. -/
theorem circleProduct : ∀ x y : ℝ, x * x + y * y = 1 → x * y ≤ 1 := by nra

/-- Hypotheses from the local context. -/
theorem squares (x y : ℝ) (hx : 1 < x) (hy : x < y) : x * x < y * y := by nra

/-- `x z + y` vanishes identically over `x = y = 0`, so the refutation uses Collins'
projection. -/
theorem nullified : ∀ x y z : ℝ, x = 0 → y = 0 → z < 1 → x * z + y ≤ 0 := by nra

/-- A degree-twelve projection factor without real roots. -/
theorem quartic : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by nra

/-- A model at a degree-two point. -/
theorem twoCircles : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by
  nra

/-- A model at the real root of a quintic. -/
theorem quintic : ∃ x : ℝ, x ^ 5 - x - 1 = 0 := by nra

/--
info: 'Hex.Coverings.ProofProbe.nullified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nullified

end Hex.Coverings.ProofProbe
