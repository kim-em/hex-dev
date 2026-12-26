/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
public import HexRealCoefficients.Pi
public meta import HexRealCoefficients.Pi
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import HexRCF.Tactic
meta import HexRealCoefficients.Registration

public section

/-! `rcf` with the shipped registration of `π` from `HexRealCoefficients.Pi`. -/

namespace Hex.RealTactic.Pi

set_option rcf.times false

-- `HexRealCoefficients.Basic` with `HexRealCoefficients.Pi` registers the handlers and constants
-- of the umbrella; `conformance/HexRealTactic/MathlibImport.lean` makes the same checks there.
run_meta do
  let handlers ← Hex.RCF.handlerNames
  unless handlers == #[``Hex.RCF.RealCoefficients.CommonTactic.dispatch,
      ``Hex.RCF.RealCoefficients.Tactic.supplied] do
    throwError "unexpected rcf handlers under HexRealCoefficients.Pi: {handlers}"
  let constants ← Hex.RCF.RealCoefficients.Registration.names
  unless constants == #[``Hex.RCF.RealCoefficients.pi] do
    throwError "unexpected rcf constants under HexRealCoefficients.Pi: {constants}"

@[expose] def expBounds (_ : Rat) : Hex.OrderedFn.Oracle.Bounds :=
  ⟨mkRat 5 2, mkRat 11 4, by norm_num⟩

@[rcf_constant, expose] def expRegistration : Hex.RCF.RealCoefficients.Registration (Real.exp 1) where
  version := 1
  approximation := expBounds
  containment δ _ := by
    norm_num [Hex.OrderedFn.Oracle.Contains, expBounds]
    constructor
    · linarith [Real.exp_one_gt_d9]
    · linarith [Real.exp_one_lt_d9]

run_meta do
  let constants ← Hex.RCF.RealCoefficients.Registration.names
  unless constants == #[``Hex.RCF.RealCoefficients.pi, ``expRegistration] do
    throwError "unexpected rcf constants after registering `Real.exp 1`: {constants}"

example : ∀ x : ℝ, x ^ 2 + Real.exp 1 > 2 := by rcf

public theorem square : ∀ x : ℝ, x ^ 2 + Real.pi > 0 := by rcf
example : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (Real.pi - 3) > 0 := by rcf
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf

-- The discriminant `π ^ 2 - 12` is negative. Direct bounds would need the
-- square `(x - π / 2) ^ 2`, so the extended pass decides this single quadratic
-- atom by cells.
public theorem quadratic : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 := by rcf
example : ∀ x : ℝ, Real.pi * x ^ 2 - 2 * x + 1 > 0 := by rcf

-- A root near `10 ^ 10 * π`, beyond the `2 ^ 31` doubling bracket.
example : ∃ x : ℝ, 31415926535 < x ∧ x ^ 2 - 10000000000 * Real.pi * x + 1 < 0 := by rcf

-- Here `π ^ 2 / 4 > 2`, so the goal is false at `x = π / 2`.
/--
error: rcf: the goal is false, so no further method was tried.
  univariate  real-coefficient statement is false
Counterexample (checked by norm_num and rcf): x = 1
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 2 > 0 := by rcf

-- Beside a second atom the quadratic keeps direct bounds, which do not find the
-- square; without purification the failed search is this method's diagnostic.
-- Purification makes `π` a variable with `3.14 < ρ₁ < 3.15`, which proves it.
-- The atoms are joined by `∨`: a universal conjunction is split, and each conjunct
-- is then alone.
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 ∨ x ^ 2 + 1 < 0 := by rcf

/--
error: rcf: no method proved the goal.
  univariate     supplied bounds did not establish the goal
  psatz          not applicable: the goal is not polynomial: it contains Real.pi
  virtual_subst  not applicable: the goal is not polynomial: it contains Real.pi
  nra            not applicable: the goal is not polynomial: it contains Real.pi
  cad            not applicable: the goal is not polynomial: it contains Real.pi
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 ∨ x ^ 2 + 1 < 0 := by rcf (purify := false)

-- Split, the quadratic is alone in its conjunct, and the method proves it without
-- purification.
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 ∧ x ^ 2 + 1 > 0 := by rcf (purify := false)

-- Closed comparisons are separated by a rational: `π < 3.15 < √10`, and the false
-- `√2 + √3 < π` through `π < 3.143 < √2 + √3`.
example : Real.pi < √10 := by rcf

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the closed comparison is false: it proves Real.pi < √2 + √3
Its negation is proved (checked by norm_num and rcf).
-/
#guard_msgs in
example : √2 + √3 < Real.pi := by rcf

-- The literal is Mathlib's twenty-digit lower bound, an endpoint of the coarse
-- enclosure; the finest request refines past it.
public theorem digits : (3.14159265358979323846 : ℝ) < Real.pi := by rcf
example : Real.pi < 3.14159265358979323847 := by rcf

-- Below the ladder, the term count grows with the request: nine pairs at `2⁻⁷²`, and the
-- width is within the request.
example : Hex.RCF.RealCoefficients.piTerms (1 / 2 ^ 72) = 9 := by decide +kernel
example : (Hex.RCF.RealCoefficients.piBounds (1 / 2 ^ 72)).upper -
    (Hex.RCF.RealCoefficients.piBounds (1 / 2 ^ 72)).lower ≤ 1 / 2 ^ 72 := by decide +kernel

/-- info: 'Hex.RealTactic.Pi.digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits

/-- info: 'Hex.RealTactic.Pi.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quadratic

end Hex.RealTactic.Pi
