/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealCoefficients

/-! `rcf` on representative goals with closed real coefficients: from the examples of the
HexRealCoefficients SPEC, a rational power and a nested square root (each an algebraic
coefficient) and three goals over `π`, which the shipped `HexRealCoefficients.Pi`
registration encloses; and, from the conformance suite, a goal with the guarded divisor
`√2`. -/

public section
namespace HexRealCoefficients.ProofProbe

/-- An algebraic coefficient given as a rational power. -/
theorem rationalPower : ∀ x : ℝ, x ^ 2 + (5 / 3 : ℝ) ^ (1 / 4 : ℝ) > 0 := by rcf

/-- A nested square root as the witness. -/
theorem nestedRoot : ∃ x : ℝ, x = Real.sqrt (3 + Real.sqrt 2) ∧ 2 < x ∧ x < 3 := by rcf

/-- The original divisor `√2` is guarded. -/
theorem guardedDivisor : ∀ x : ℝ, x ^ 2 + 1 / Real.sqrt 2 > 0 := by rcf

/-- A witness defined by `π`. -/
theorem piRoot : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf

/-- The same witness in a bounded quantifier. -/
theorem piRootIoc : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = Real.pi := by rcf

/-- A square over `π`. -/
theorem piSquare : ∀ x : ℝ, (x ^ 2 - Real.pi) ^ 2 ≥ 0 := by rcf

/-- info: 'HexRealCoefficients.ProofProbe.rationalPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rationalPower

/-- info: 'HexRealCoefficients.ProofProbe.piRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piRoot

end HexRealCoefficients.ProofProbe
