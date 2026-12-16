/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCADTheory.Tactic

/-! `cad` on representative goals: an alternating sentence, a quantifier elimination with a
free parameter under each projection operator, a nullified factor under Lazard's operator,
an algebraic sample of degree five, and a sentence with two existential coordinates. -/

public section
namespace HexCADTheory.ProofProbe

/-- An alternating sentence: every nonnegative real has a square root. -/
theorem sqrtExists : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by cad

/-- A quantifier elimination with a free parameter, under the default operator (Lazard's). -/
theorem boundedLazard (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by cad

/-- The same elimination under McCallum's operator. -/
theorem boundedMcCallum (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad (operator := .mcCallum)

/-- The same elimination under Collins' operator. -/
theorem boundedCollins (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad (operator := .collins)

/-- `x * z ^ 2 + y` is nullified over `x = y = 0`, where Lazard's operator replays its Lazard
evaluation. -/
theorem nullified (x y : ℝ) : (∃ z : ℝ, x * z ^ 2 + y = 0) ↔ (x ≠ 0 ∧ x * y ≤ 0 ∨ y = 0) := by
  cad

/-- A sample coordinate of degree five. -/
theorem fifthRoot : ∃ x : ℝ, x ^ 5 = 2 := by cad

/-- Collins' circle and parabola meet. -/
theorem circleParabola : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ y = x ^ 2 := by cad

end HexCADTheory.ProofProbe
