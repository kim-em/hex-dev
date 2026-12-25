/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
meta import HexRCF.Tactic
meta import HexRealCoefficients.Registration

public section
namespace Hex.RCF.NamedConstants
open RealCoefficients Hex.OrderedFn.Oracle
set_option Elab.async false

-- Caller-supplied fixed bounds from existing theorems. These callbacks do
-- not promise the requested width, convergence or transcendence evidence.
@[expose] def piBounds (_ : Rat) : Bounds := ⟨3, mkRat 63 20, by norm_num⟩
@[expose] def expBounds (_ : Rat) : Bounds :=
  ⟨mkRat 5 2, mkRat 11 4, by norm_num⟩

@[rcf_constant, expose] def piRegistration : Registration Real.pi where
  version := 1
  approximation := piBounds
  containment δ _ := by
    norm_num [Contains, piBounds]
    constructor
    · exact Real.pi_gt_three.le
    · linarith [Real.pi_lt_d2]

@[rcf_constant, expose] def expRegistration : Registration (Real.exp 1) where
  version := 1
  approximation := expBounds
  containment δ _ := by
    norm_num [Contains, expBounds]
    constructor
    · linarith [Real.exp_one_gt_d9]
    · linarith [Real.exp_one_lt_d9]

-- `HexRealCoefficients.Basic` registers exactly the two coefficient handlers of the
-- umbrella and no constant, so a caller's registrations are the only ones.
-- `conformance/HexRealTactic/MathlibImport.lean` checks the umbrella with the built-in `π`.
run_meta do
  let handlers ← Hex.RCF.handlerNames
  unless handlers == #[``CommonTactic.dispatch, ``Tactic.supplied] do
    throwError "unexpected rcf handlers under HexRealCoefficients.Basic: {handlers}"
  let constants ← Registration.names
  unless constants == #[``expRegistration, ``piRegistration] do
    throwError "unexpected rcf constants under HexRealCoefficients.Basic: {constants}"

theorem pi_square : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf
theorem exp_square : ∀ x : ℝ, x ^ 2 + Real.exp 1 > 2 := by rcf
theorem exp_witness : ∃ x : ℝ, x = Real.exp 1 ∧ 2 < x ∧ x < 3 := by rcf
theorem pi_inverse : ∀ x : ℝ, x ^ 2 + 1 / (4 - Real.pi) > 0 := by rcf

-- With the fixed bounds of `π`, the cells of these universal quadratics leave a sign key
-- such as `16 (√π - 7/5) ^ 2` unresolved, and `(π - π) ^ (1/3)` gives a repeated root;
-- direct containment proves them from the coordinate bounds.
theorem sqrt_pi_shift : ∀ x : ℝ, x ^ 2 + Real.sqrt Real.pi - 7 / 5 > 0 := by rcf
theorem sqrt_pi_reordered : ∀ x : ℝ, x ^ 2 - 7 / 5 + Real.sqrt Real.pi > 0 := by rcf
theorem cbrt_pi_shift : ∀ x : ℝ, x ^ 2 + Real.pi ^ (1 / 3 : ℝ) - 36 / 25 > 0 := by rcf
theorem zero_cbrt : ∀ x : ℝ, x ^ 2 + (Real.pi - Real.pi) ^ (1 / 3 : ℝ) ≥ 0 := by rcf

-- False at `x = 0`, since `√π < 2`: both passes fail, and both failures are reported.
/--
error: rcf: no selected-field environment
  √Real.pi
rcf: the extended pass failed: rcf: polynomial query production remains unresolved
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt Real.pi - 2 > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 0 / (Real.pi - Real.pi) ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + (Real.pi - Real.pi) / (Real.pi - Real.pi) ≥ 0 := by rcf

-- A zero divisor is refused, however it is zero: as a ring identity in `π`, through an exact
-- algebraic value, in a real exponent, as an inverse, or as a cast rational beside `π`.
/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / (Real.pi - (Real.pi + 1) + 1) ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / (Real.sqrt 2 * Real.sqrt 2 - 2) ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi / (Real.sqrt 2 * Real.sqrt 2 - 2) ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (2 : ℝ) ^ ((1 : ℝ) / 0) ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (Real.pi - Real.pi)⁻¹ ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi / ((1 / 0 : ℚ) : ℝ) ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi + (0 : ℝ)⁻¹ ≥ 0 := by rcf

-- A divisor containing the variable is not closed, and gets the polynomial diagnostic.
/--
error: rcf: division by an expression containing the variable is not polynomial. Clear denominators by hand
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + x / (x - x) ≥ 0 := by rcf

-- A zero-containing enclosure supplies neither a strict sign nor equality.
@[irreducible] noncomputable def unknown : ℝ := Real.pi
@[expose] def unknownBounds (_ : Rat) : Bounds := ⟨-4, 4, by decide⟩
@[rcf_constant, expose] def unknownRegistration : Registration unknown where
  version := 1
  approximation := unknownBounds
  containment δ _ := by
    norm_num only [Contains, unknownBounds, unknown, Rat.cast_neg, Rat.cast_ofNat]
    constructor
    · linarith [Real.pi_pos]
    · exact Real.pi_lt_four.le

-- An unresolved divisor does not hide a later zero one.
/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / unknown + 1 / (Real.pi - Real.pi) ≥ 0 := by rcf

-- A zero that only its provider certifies, after an unresolved divisor and after a divisor
-- whose enclosure fails.
@[irreducible] noncomputable def zed : ℝ := 0
@[expose] def zedBounds (_ : Rat) : Bounds := ⟨0, 0, by decide⟩
@[rcf_constant, expose] def zedRegistration : Registration zed where
  version := 1
  approximation := zedBounds
  containment δ _ := by
    unfold zed
    norm_num [Contains, zedBounds]

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / unknown + 1 / zed ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / Real.sqrt Real.pi + 1 / zed ≥ 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / zed + 1 / Real.sqrt Real.pi ≥ 0 := by rcf

-- A division over a reducible alias of `ℝ`.
abbrev AliasReal := ℝ

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((1 : AliasReal) / (0 : AliasReal)) ≥ 0 := by rcf

example : True := by
  fail_if_success
    have : ∀ x : ℝ, x ^ 2 + unknown > 0 := by rcf
  trivial

/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 0 / unknown ≥ 0 := by rcf

-- A kept zero power of a registered subject is enclosed through its base, so a
-- base without an enclosure declines, and a zero divisor under it is refused. A real
-- root of the negative base `-π` has no enclosure.
/-- error: rcf: no selected-field environment
  (-Real.pi) ^ (1 / 3) -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + (((-Real.pi) ^ (1 / 3 : ℝ)) / Real.pi) ^ (0 : ℕ) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.pi + (1 / (Real.pi - Real.pi)) ^ (0 : ℕ) > 0 := by rcf

end Hex.RCF.NamedConstants

/-- info: 'Hex.RCF.NamedConstants.pi_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.pi_square
/-- info: 'Hex.RCF.NamedConstants.exp_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.exp_square
/-- info: 'Hex.RCF.NamedConstants.exp_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.exp_witness
/-- info: 'Hex.RCF.NamedConstants.pi_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.pi_inverse
/-- info: 'Hex.RCF.NamedConstants.sqrt_pi_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.sqrt_pi_shift
/-- info: 'Hex.RCF.NamedConstants.sqrt_pi_reordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.sqrt_pi_reordered
/-- info: 'Hex.RCF.NamedConstants.cbrt_pi_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.cbrt_pi_shift
/-- info: 'Hex.RCF.NamedConstants.zero_cbrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.NamedConstants.zero_cbrt
