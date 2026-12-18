/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import HexRealCoefficients.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public section

/-!
Resource limits and failed invariants at the retries of the registered-constant
handler. The recursion-depth window depends on what earlier examples elaborated, so
the first example measures it in a file of its own.
-/

set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Hex.RCF.RetryLimits
open Lean Meta RealCoefficients Hex.OrderedFn.Oracle

/-- Caller-supplied fixed bounds; no requested-width or convergence claim. -/
@[expose] def bounds : Bounds :=
  ⟨mkRat 314159265358979323846 100000000000000000000,
    mkRat 314159265358979323847 100000000000000000000, by decide⟩

/-- A fixed-bounds registration of `π`. -/
@[expose] def registration : Registration Real.pi where
  version := 1
  approximation _ := bounds
  containment _ _ := by
    have lower := Real.pi_gt_d20.le
    have upper := Real.pi_lt_d20.le
    norm_num at lower upper
    norm_num [Contains, bounds, mkRat]
    exact ⟨lower, upper⟩

attribute [rcf_constant] registration

-- Checks that the reported failure names the depth for a reduced-target retry: the
-- original target fails its requests and the reduced target's cells reach the limit.
-- -- In a file of its own, probed depths 72 to 96 give this note, 64 stops earlier with
-- Lean's own depth error, and 100 and up refute the goal.
/-- rcf: a reduced-target retry reached the maximum recursion depth -/
#guard_msgs (substring := true) in
set_option maxRecDepth 80 in
example : ∀ x : ℝ, x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 > 0 := by rcf

-- A step that wraps exhaustion of the caller's heartbeat counter in an ordinary error
-- still stops with that exhaustion: the poll of the retry wrapper reports it.
/-- timeout at `rcf` -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 1000 in
run_meta Retry.replayed do
  tryCatchRuntimeEx (do IO.addHeartbeats 10000000000; Core.checkMaxHeartbeats "step")
    fun error => throwError m!"wrapped: {error.toMessageData}"

-- A failed invariant inside a retried step stands, with context prepended too; Lean's
-- depth errors in the forms the kernel and instance synthesis report become depth
-- failures naming the limit; any other failure fails only the request.
run_meta do
  let tagged (action : MetaM Unit) : MetaM Exception :=
    tryCatchRuntimeEx (Retry.replayed action *> throwError "no failure") pure
  let invariant := Hex.RCF.throwInvariant m!"rcf: an invariant"
  let stands (error : Exception) :=
    Hex.RCF.invariant error && !Retry.taggedWith Retry.retryTag error
  unless stands (← tagged invariant) do
    throwError "a failed invariant was retried"
  unless stands (← tagged (Core.prependError m!"context:\n" invariant)) do
    throwError "a failed invariant with context was retried"
  let depth (action : MetaM Unit) : MetaM Bool := do
    let error ← tagged action
    return Retry.taggedWith Retry.depthTag error &&
      ((← error.toMessageData.toString).splitOn "maximum recursion depth").length > 1
  unless ← depth (throwError "(kernel) deep recursion detected") do
    throwError "a kernel depth error was not named"
  unless ← depth (throwError m!"failed to synthesize\n{MessageData.tagged `runtime.maxRecDepth
      "maximum recursion depth has been reached"}") do
    throwError "an instance-synthesis depth error was retried"
  unless Retry.taggedWith Retry.retryTag (← tagged (throwError "rcf: a search")) do
    throwError "an ordinary failure was not retried"

-- A final verdict stays final through the retry wrapper, and a zero divisor through the
-- handler's retries: each keeps its text, untagged as a request failure. In the second goal
-- the outer divisor's enclosure fails, as its inner divisor's bounds do not separate it
-- from zero, and that held failure yields to the exact zero check.
run_elab do
  let zero := Hex.RCF.Reify.zeroDivisor
  let request (error : Exception) : Bool :=
    Retry.taggedWith Retry.retryTag error || Retry.depthError error ||
      Retry.taggedWith `Hex.RCF.RealCoefficients.Finite.separation error
  for verdict in [zero, Retry.falseVerdict] do
    let wrapped ← tryCatchRuntimeEx
      (Retry.replayed (throwError verdict : MetaM Unit) *> throwError "no failure") pure
    unless (← wrapped.toMessageData.toString) == verdict do
      throwError m!"the retry wrapper changed the text of {verdict}"
    if request wrapped then
      throwError m!"the retry wrapper classified {verdict} as a request failure"
  for goal in [← `(∀ x : ℝ, x ^ 2 + 1 / (Real.pi - (Real.pi + 1) + 1) ≥ 0),
      ← `(∀ x : ℝ, x ^ 2 +
        1 / ((Real.pi - (Real.pi + 1) + 1) / (Real.pi - (Real.pi + 1) + 1)) ≥ 0)] do
    let target ← instantiateMVars
      (← Elab.Term.elabTermAndSynthesize goal (some (mkSort levelZero)))
    let error ← tryCatchRuntimeEx (do
        discard <| Finite.handle target
        throwError "no failure") pure
    unless (← error.toMessageData.toString) == zero do
      throwError m!"a zero divisor reported {error.toMessageData}"
    if request error then
      throwError "a zero divisor was reported as a request failure"

end Hex.RCF.RetryLimits
