/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
public import HexRealCoefficients.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

public section

/-! The `rcf` front-end on goals with closed real coefficients. The univariate method reads them,
through the handlers of `HexRealCoefficients.Basic`; the polynomial methods see them only after
purification, as variables. -/

namespace Hex.RealTactic.Coefficients

open Hex.RCF.RealCoefficients Hex.OrderedFn.Oracle

example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 > 0 := by rcf
example : ∀ x : ℝ, (x - Real.sqrt 2) ^ 2 ≥ 0 := by rcf

/-- A caller-supplied enclosure of `π`, as in `conformance/HexRCF/NamedConstants.lean`. -/
@[expose] def piBounds (_ : Rat) : Bounds := ⟨3, mkRat 63 20, by norm_num⟩

@[rcf_constant, expose] def piRegistration : Registration Real.pi where
  version := 1
  approximation := piBounds
  containment δ _ := by
    norm_num [Contains, piBounds]
    constructor
    · exact Real.pi_gt_three.le
    · linarith [Real.pi_lt_d2]

public theorem pi_square : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (4 - Real.pi) > 0 := by rcf

/-- error: rcf: no method proved the goal.
rcf: not applicable: it needs exactly one quantified real variable, and the goal has 2
psatz: not applicable: the goal is not polynomial: it contains Real.pi
virtual_subst: not applicable: the goal is not polynomial: it contains Real.pi
nra: not applicable: the goal is not polynomial: it contains Real.pi
cad: not applicable: the goal is not polynomial: it contains Real.pi
purified: ρ₁ := Real.pi (opaque terms generalized)
virtual_subst after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal
nra after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal
cad after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal -/
#guard_msgs in
example : ∀ x y : ℝ, x * Real.pi + y ^ 2 + 4 > 0 := by rcf

/-! Closed goals reach the univariate method under a dummy quantifier. -/

public theorem sqrt_two_lt : √2 < 1.4143 := by rcf
example : (1 + √5) / 2 < 2 := by rcf
example : ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 := by rcf
example : 3 < Real.pi := by rcf

/-! A closed comparison of two coordinates is separated by a rational, here `3.151`, so that
each side is decided alone instead of in their common field of degree 8. -/

public theorem sqrt_sum_lt : √2 + √3 < √10 := by rcf
example : √10 ≥ √2 + √3 := by rcf
example : √10 ≠ √2 + √3 := by rcf

/-- error: rcf: the goal is false, so no other method was tried.
rcf: failed: rcf: the closed comparison is false: it proves √2 + √3 < √10 -/
#guard_msgs in
example : √10 < √2 + √3 := by rcf

-- With a hypothesis the false verdict does not decide the goal, and the other methods run.
example (h : (1 : ℝ) = 2) : √10 < √2 + √3 := by rcf

/-! After purification `√2` is a variable `ρ` with `0 ≤ ρ` and `ρ ^ 2 = 2`. -/

example (x : ℝ) (h : x = Real.sqrt 2) : x ^ 2 = 2 := by rcf
example (x : ℝ) (h : x ^ 2 = 2) (hx : 0 < x) : x = Real.sqrt 2 := by rcf

/-- info: 'Hex.RealTactic.Coefficients.sqrt_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_two_lt

/-- info: 'Hex.RealTactic.Coefficients.sqrt_sum_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_sum_lt

/-- info: 'Hex.RealTactic.Coefficients.pi_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pi_square

end Hex.RealTactic.Coefficients
