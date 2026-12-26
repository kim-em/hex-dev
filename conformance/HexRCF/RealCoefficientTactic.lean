/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import HexRealCoefficients.Basic
import HexRealCoefficients.Fixtures
meta import HexRealCoefficients.Fixtures

private abbrev cubicGenerator : Hex.AlgebraicNumber :=
  Hex.RCF.RealCoefficients.CubeTwo.realAlgebraic.toAlgebraic

private abbrev fieldCoordinate : Hex.QAdjoin cubicGenerator :=
  1 + cubicGenerator.toQAdjoin

private abbrev fieldCoefficient : Hex.RealAlgebraicNumber :=
  Hex.RCF.RealCoefficients.Coefficients.ofField
    Hex.RCF.RealCoefficients.CubeTwo.realAlgebraic fieldCoordinate

private abbrev literalCubic : Hex.RealAlgebraicNumber :=
  Hex.RCF.RealCoefficients.Selected.real
    Hex.RCF.RealCoefficients.CubeTwo.polynomial
    Hex.RCF.RealCoefficients.CubeTwo.square
    (by decide) (by decide) (by rfl) (by decide) (by decide)
    Hex.RCF.RealCoefficients.CubeTwo.checked
    Hex.RCF.RealCoefficients.CubeTwo.squarefree (by decide)

private abbrev literalSquare : Hex.RealAlgebraicNumber :=
  Hex.RCF.RealCoefficients.Selected.real
    Hex.RCF.RealCoefficients.SquareTwo.polynomial
    Hex.RCF.RealCoefficients.SquareTwo.square
    (by decide) (by decide) (by rfl) (by decide) (by decide)
    Hex.RCF.RealCoefficients.SquareTwo.checked
    Hex.RCF.RealCoefficients.SquareTwo.squarefree (by decide)

private abbrev genericGenerator : Hex.AlgebraicNumber := literalCubic.toAlgebraic

private abbrev genericCoordinate : Hex.QAdjoin genericGenerator :=
  (genericGenerator.toQAdjoin * genericGenerator.toQAdjoin + 1) / 2

private abbrev genericCoefficient : Hex.RealAlgebraicNumber :=
  Hex.RCF.RealCoefficients.Selected.field
    Hex.RCF.RealCoefficients.CubeTwo.polynomial
    Hex.RCF.RealCoefficients.CubeTwo.square
    (by decide) (by decide) (by rfl) (by decide) (by decide)
    Hex.RCF.RealCoefficients.CubeTwo.checked
    Hex.RCF.RealCoefficients.CubeTwo.squarefree (by decide) genericCoordinate

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

-- The optional import leaves rational `rcf` behavior intact.
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  rcf

-- Each algebraic goal starts with ordinary user notation and reaches the
-- selected-root identity, fixed-field sign certificates and kernel checker.
example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + literalSquare.toReal > 0 := by
  rcf

example : ∃ x : ℝ, Real.sqrt 2 < x ∧ x < (3 : ℝ) / 2 := by
  rcf

theorem cubicRootDemo : ∀ x : ℝ, x ^ 2 + (2 : ℝ) ^ (1 / 3 : ℝ) > 0 := by
  rcf

/-- info: '_private.HexRCF.RealCoefficientTactic.0.cubicRootDemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubicRootDemo

example : ∀ x : ℝ,
    x ^ 2 + Hex.RCF.RealCoefficients.CubeTwo.realAlgebraic.toReal > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + literalCubic.toReal > 0 := by
  rcf

theorem algebraicWitnessDemo : ∃ x : ℝ, x ^ 2 = literalCubic.toReal := by
  rcf

/-- info: '_private.HexRCF.RealCoefficientTactic.0.algebraicWitnessDemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms algebraicWitnessDemo

theorem cubicIntervalDemo : ∃ x : ℝ,
    x ^ 2 = literalCubic.toReal ∧
    1 < x ∧ x < literalCubic.toReal := by
  rcf

/-- info: '_private.HexRCF.RealCoefficientTactic.0.cubicIntervalDemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubicIntervalDemo

/-- Simultaneous signs at the positive square root of a cubic coefficient. -/
theorem cubic_signs : ∃ x : ℝ,
    x ^ 2 = (2 : ℝ) ^ (1 / 3 : ℝ) ∧
    1 < x ∧ x < (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rcf

/-- Two different polynomials have a common root, repeated in the first. -/
theorem cubic_common_root : ∃ x : ℝ,
    (x - (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = 0 ∧
    x ^ 3 = 2 ∧ 1 < x ∧ x < 3 / 2 := by
  rcf

/-- The repeated root uses a coordinate computed in the cubic number field. -/
theorem field_repeated_root : ∀ x : ℝ,
    (x - genericCoefficient.toReal) ^ 2 = 0 → 1 < x ∧ x < 3 / 2 := by
  rcf

/-- Existence prevents a missed even-multiplicity root from passing vacuously. -/
theorem field_repeated_witness : ∃ x : ℝ,
    (x - genericCoefficient.toReal) ^ 2 = 0 ∧ 1 < x ∧ x < 3 / 2 := by
  rcf

/-- error: rcf: the universal sentence is false on the prepared cells -/
#guard_msgs in
example : ∀ x : ℝ, (x - genericCoefficient.toReal) ^ 2 = 0 → x < 1 := by
  rcf

/-- info: '_private.HexRCF.RealCoefficientTactic.0.cubic_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_signs

/-- info: '_private.HexRCF.RealCoefficientTactic.0.cubic_common_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_common_root

/-- info: '_private.HexRCF.RealCoefficientTactic.0.field_repeated_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms field_repeated_root

/-- info: '_private.HexRCF.RealCoefficientTactic.0.field_repeated_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms field_repeated_witness

example : ∀ x : ℝ, x ^ 2 + genericCoefficient.toReal > 0 := by
  rcf

example : ∀ x : ℝ,
    x ^ 2 + Hex.RCF.RealCoefficients.CubeTwo.shifted.toReal > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + fieldCoefficient.toReal > 0 := by
  rcf

example : True := by
  fail_if_success
    have : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 < 0 := by rcf
  trivial

example : True := by
  fail_if_success
    have : ∀ x : ℝ, Real.sin x = 0 := by rcf
  trivial

set_option maxHeartbeats 5000000 in
theorem rcf_two_square_roots :
    ∀ x : ℝ, x ^ 2 + Real.sqrt 3 - Real.sqrt 2 > 0 := by
  rcf

/-- info: '_private.HexRCF.RealCoefficientTactic.0.rcf_two_square_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rcf_two_square_roots

/-- info: 'Hex.RCF.RealCoefficients.SquareRoot.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.RealCoefficients.SquareRoot.selected

set_option maxHeartbeats 5000000 in
theorem rcf_between_square_roots :
    ∃ x : ℝ, Real.sqrt 2 < x ∧ x < Real.sqrt 3 := by
  rcf

/-- info: '_private.HexRCF.RealCoefficientTactic.0.rcf_between_square_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rcf_between_square_roots

/-- error: rcf: the universal sentence is false on the prepared cells -/
#guard_msgs in
set_option maxHeartbeats 5000000 in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt 3 - Real.sqrt 2 < 0 := by rcf

/-- error: rcf: the existential sentence is false on the prepared cells -/
#guard_msgs in
set_option maxHeartbeats 5000000 in
example : ∃ x : ℝ, x ^ 2 + Real.sqrt 3 - Real.sqrt 2 < 0 := by rcf

-- Twenty bounds on `x * √2`: the fixed-field certificate needs 93421 sign keys, and the
-- handler stops by name after building the cells, before the quadratic sign-table work.
/--
error: rcf: the fixed-field certificate needs 93421 sign keys at sign-table construction, above rcf.algebraic.maxSignKeys (1000); building and checking its sign table grows quadratically in the key count. To allow it, write `set_option rcf.algebraic.maxSignKeys 93421 in` before the declaration (it may also need more maxHeartbeats).
-/
#guard_msgs in
set_option rcf.algebraic.maxSignKeys 1000 in
example : ∀ x : ℝ, 0 < x → x < 1 →
    x * Real.sqrt 2 < 2 ∧ x * Real.sqrt 2 < 3 ∧ x * Real.sqrt 2 < 4 ∧ x * Real.sqrt 2 < 5 ∧
    x * Real.sqrt 2 < 6 ∧ x * Real.sqrt 2 < 7 ∧ x * Real.sqrt 2 < 8 ∧ x * Real.sqrt 2 < 9 ∧
    x * Real.sqrt 2 < 10 ∧ x * Real.sqrt 2 < 11 ∧ x * Real.sqrt 2 < 12 ∧ x * Real.sqrt 2 < 13 ∧
    x * Real.sqrt 2 < 14 ∧ x * Real.sqrt 2 < 15 ∧ x * Real.sqrt 2 < 16 ∧ x * Real.sqrt 2 < 17 ∧
    x * Real.sqrt 2 < 18 ∧ x * Real.sqrt 2 < 19 ∧ x * Real.sqrt 2 < 20 ∧ x * Real.sqrt 2 < 21 := by
  rcf
