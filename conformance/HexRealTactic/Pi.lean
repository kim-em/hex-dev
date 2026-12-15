/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
public import HexRCF.RealCoefficients.Pi
public meta import HexRCF.RealCoefficients.Pi

public section

/-! `rcf` with the shipped registration of `π` from `HexRCF.RealCoefficients.Pi`. -/

namespace Hex.RealTactic.Pi

public theorem square : ∀ x : ℝ, x ^ 2 + Real.pi > 0 := by rcf
example : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (Real.pi - 3) > 0 := by rcf
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf

-- The discriminant `π ^ 2 - 12` is negative. Direct bounds would need the
-- square `(x - π / 2) ^ 2`, so the extended pass decides this single quadratic
-- atom by cells.
public theorem quadratic : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 := by rcf
example : ∀ x : ℝ, Real.pi * x ^ 2 - 2 * x + 1 > 0 := by rcf

-- Here `π ^ 2 / 4 > 2`, so the goal is false at `x = π / 2`.
/-- error: rcf: no method proved the goal.
rcf: failed: rcf: real-coefficient statement is false
psatz: not applicable: the goal is not polynomial: it contains Real.pi
virtual_subst: not applicable: the goal is not polynomial: it contains Real.pi
nra: not applicable: the goal is not polynomial: it contains Real.pi
cad: not applicable: the goal is not polynomial: it contains Real.pi
purified: ρ₁ := Real.pi (opaque terms generalized)
virtual_subst after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal
nra after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal
cad after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 2 > 0 := by rcf

-- Beside a second atom the quadratic keeps direct bounds, which do not find the
-- square; without purification the failed search is this method's diagnostic.
-- Purification makes `π` a variable with `3.14 < ρ₁ < 3.15`, which proves it.
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 ∧ x ^ 2 + 1 > 0 := by rcf

/-- error: rcf: no method proved the goal.
rcf: failed: rcf: supplied bounds did not establish the goal
psatz: not applicable: the goal is not polynomial: it contains Real.pi
virtual_subst: not applicable: the goal is not polynomial: it contains Real.pi
nra: not applicable: the goal is not polynomial: it contains Real.pi
cad: not applicable: the goal is not polynomial: it contains Real.pi -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 ∧ x ^ 2 + 1 > 0 := by rcf (purify := false)

-- Closed comparisons are separated by a rational: `π < 3.15 < √10`, and the false
-- `√2 + √3 < π` through `π < 3.143 < √2 + √3`.
example : Real.pi < √10 := by rcf

/-- error: rcf: the goal is false, so no other method was tried.
rcf: failed: rcf: the closed comparison is false: it proves Real.pi < √2 + √3 -/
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
