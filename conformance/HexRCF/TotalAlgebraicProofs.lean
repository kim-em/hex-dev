/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Basic
public meta import HexRealCoefficients.Basic

namespace Hex.RCF.TotalAlgebraicProofs

open Lean Elab Tactic

-- Assert the diagnostic without adding a failed theorem declaration or an admission.
elab "expect_rcf_error " message:str : tactic => do
  let saved ← saveState
  let observed ← try
    evalTactic (← `(tactic| rcf))
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  saved.restore
  unless observed == some message.getString do
    throwError "unexpected rcf result: {observed}"
  evalTactic (← `(tactic| exact False.elim (by assumption)))

-- Assert that `rcf` fails with a message containing every given text, including
-- a heartbeat exception. `rcf` alone runs under the given heartbeat limit, so
-- the assertion itself is not stopped.
elab "expect_rcf_failure " heartbeats:num messages:str+ : tactic => do
  let saved ← saveState
  let observed ← tryCatchRuntimeEx
    (withTheReader Core.Context
        (fun ctx => { ctx with maxHeartbeats := heartbeats.getNat * 1000 })
      (withCurrHeartbeats do evalTactic (← `(tactic| rcf)); pure none))
    fun error => do pure (some (← error.toMessageData.toString))
  saved.restore
  let some text := observed | throwError "rcf unexpectedly succeeded"
  for message in messages do
    unless (text.splitOn message.getString).length > 1 do
      throwError "unexpected rcf error: {text}"
  evalTactic (← `(tactic| exact False.elim (by assumption)))

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

-- A source goal with two carrier roots closer than the old bounded direct
-- bisection depth. The prepared-sign producer can separate them directly;
-- fixed-field fallback is forced below; IsolationProgress also tests conversion.
theorem close_sections : ∃ x : ℝ,
    x = Real.sqrt 2 ∧ x < Real.sqrt 2 + 1 / (5444517870735015415413993718908291383296 : ℝ) := by
  rcf

theorem further_section : ∃ x : ℝ, x ^ 2 = Real.sqrt 2 ∧ 1 < x ∧ x < 2 := by rcf

theorem repeated_nonnegative : ∀ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 2 * x + 2 ≥ 0 := by rcf

theorem closed_power : ∀ x : ℝ, x ^ 2 + (Real.sqrt 2) ^ 3 > 0 := by rcf

theorem closed_guard : ∀ x : ℝ,
    x / (Real.sqrt 2 + 2) = (1 / (Real.sqrt 2 + 2)) * x := by rcf


example (_impossible : False) : ∀ x : ℝ, x ^ 2 < Real.sqrt 2 := by
  expect_rcf_error "rcf: the universal sentence is false on the prepared cells"

-- Lean defines division by zero, but this extension rejects every original zero divisor.
example (_impossible : False) : ∀ _x : ℝ, 0 / (Real.sqrt 2 - Real.sqrt 2) = 0 := by
  expect_rcf_error "rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf"

-- Original divisors are checked before any coefficient is compiled, so the
-- oversized coefficient's bits guard does not mask the zero divisor.
example (_impossible : False) : ∀ x : ℝ,
    x ^ 2 + (1 / (Real.sqrt 2 - Real.sqrt 2)) ^ 0 +
      ((((Real.sqrt 2 ^ 64) ^ 64) ^ 64) ^ 64) ^ 64 > 0 := by
  expect_rcf_error "rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf"

-- A quoted proof through the same prepared-sign fallback used by the tactic.
set_option rcf.algebraic.directDepth 0 in
theorem fallback_sections : ∃ x : ℝ, x = Real.sqrt 2 ∧ x ≠ 0 := by rcf

set_option rcf.algebraic.directDepth 0 in
theorem fallback_close_sections : ∃ x : ℝ, x = Real.sqrt 2 ∧
    x < Real.sqrt 2 + 1 / (5444517870735015415413993718908291383296 : ℝ) := by rcf

-- Eight attempts stop at precision 128, which cannot separate these sections;
-- the tactic retries with doubled budgets until it can.
set_option rcf.algebraic.directDepth 0 in
set_option rcf.algebraic.maxDoublings 8 in
theorem retried_close_sections : ∃ x : ℝ, x = Real.sqrt 2 ∧
    x < Real.sqrt 2 + 1 / (5444517870735015415413993718908291383296 : ℝ) := by rcf

-- A zero budget is retried too.
set_option rcf.algebraic.directDepth 0 in
set_option rcf.algebraic.maxDoublings 0 in
theorem retried_sections : ∃ x : ℝ, x = Real.sqrt 2 ∧ x ≠ 0 := by rcf

-- A zero power skips evaluating its base, but the divisor inside the base is
-- still an original guard.
example (_impossible : False) : ∀ x : ℝ,
    x ^ 2 + (1 / (Real.sqrt 2 - Real.sqrt 2)) ^ 0 > 0 := by
  expect_rcf_error "rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf"

-- When heartbeats stop the retried search, the error names them.
set_option rcf.algebraic.directDepth 0 in
set_option rcf.algebraic.maxDoublings 0 in
example (_impossible : False) : ∃ x : ℝ, x = Real.sqrt 2 ∧
    x < Real.sqrt 2 + 1 / (5444517870735015415413993718908291383296 : ℝ) := by
  expect_rcf_failure 20000 "rcf algebraic interval refinement" "maximum number of heartbeats"

-- An opaque real algebraic number shows the kernel no polynomial, so it is not
-- an algebraic coefficient.
example (_impossible : False) (a : RealAlgebraicNumber) : ∀ x : ℝ, x ^ 2 + a.toReal ^ 2 ≥ 0 := by
  expect_rcf_failure 1600000 "rcf: symbolic or non-rational coefficient"

end Hex.RCF.TotalAlgebraicProofs

/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.close_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.close_sections
/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.further_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.further_section
/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.repeated_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.repeated_nonnegative
/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.closed_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.closed_power
/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.closed_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.closed_guard

/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.fallback_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.fallback_sections

/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.fallback_close_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.fallback_close_sections

/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.retried_close_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.retried_close_sections

/-- info: '_private.HexRCF.TotalAlgebraicProofs.0.Hex.RCF.TotalAlgebraicProofs.retried_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.TotalAlgebraicProofs.retried_sections
