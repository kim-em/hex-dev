/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
public import HexRCF.RealCoefficients
public import Mathlib.Analysis.Real.Pi.Bounds

public section

/-! The `rcf` front-end on goals with closed real coefficients. Only the univariate method
reads them, through the handlers of `HexRCF.RealCoefficients`; the polynomial methods are
skipped. -/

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
virtual_subst: not applicable: the goal is not polynomial: it contains Real.pi
nra: not applicable: the goal is not polynomial: it contains Real.pi
cad: not applicable: the goal is not polynomial: it contains Real.pi -/
#guard_msgs in
example : ∀ x y : ℝ, x * Real.pi + y ^ 2 + 4 > 0 := by rcf

/-- info: 'Hex.RealTactic.Coefficients.pi_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pi_square

end Hex.RealTactic.Coefficients
