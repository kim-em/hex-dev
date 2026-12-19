/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRCF.Tactic
public meta section
/-! Classification of the failures of the registered-constant handler's steps: which
fail only a provider request and are retried, which reach a resource limit, and
which stand. -/

namespace Hex.RCF.RealCoefficients.Retry
open Lean Meta

/-- Marks the failure of one provider request of the registered-constant handler:
an unresolved sign or guard, a failed proof search, construction or replay. A
finer request may succeed, so the handler retries it. -/
meta def retryTag : Name := `rcfRetry

/-- Marks a failure of one provider request caused by the maximum recursion depth.
The handler retries it and names the limit when it reports a failure it stopped. -/
meta def depthTag : Name := `rcfDepth

/-- Whether `error` carries `tag` at its root. -/
meta def taggedWith (tag : Name) : Exception → Bool
  | .error _ message => message.kind == tag
  | _ => false

/-- Fail the current provider request with `message` (`retryTag`). -/
meta def throwRetry (message : MessageData) : MetaM α := do
  throw <| .error (← getRef) (.tagged retryTag message)

/-- Fail the current provider request with `message`, caused by the maximum recursion
depth (`depthTag`). -/
meta def throwDepth (message : MessageData) : MetaM α := do
  throw <| .error (← getRef) (.tagged depthTag message)

/-- Whether `error` is the maximum recursion depth, raw or as `depthTag`. -/
meta def depthError (error : Exception) : Bool :=
  error.isMaxRecDepth || taggedWith depthTag error

/-- The tag of the failure that one of Lean's resource limits other than the caller's
heartbeat counter causes: the maximum recursion depth, Lean's or the kernel's
(`depthTag`), and a timeout of a fresh allowance, instance synthesis or the kernel's
(`retryTag`). Lean reports the last three as ordinary errors. -/
meta def limit? (error : Exception) : MetaM (Option Name) := do
  let .error _ message := error | return none
  if depthError error then return some depthTag
  -- Instance synthesis reports either limit inside its own message.
  if message.hasTag (·.components.getLast? == some `maxRecDepth) then
    return some depthTag
  if message.hasTag (· == `runtime.maxHeartbeats) then return some retryTag
  let text ← message.toString
  if (text.splitOn "(kernel) deep recursion").length > 1 then return some depthTag
  if (text.splitOn "(kernel) deterministic timeout").length > 1 then return some retryTag
  return none

/-- `message`, noting the maximum recursion depth unless it already names it, as
Lean's own depth error does and the kernel's does not. -/
meta def namingDepth (message : MessageData) : MetaM MessageData := do
  if ((← message.toString).splitOn "maximum recursion depth").length > 1 then return message
  return m!"{message}\nrcf: a step reached the maximum recursion depth"

/-- Whether the caller's heartbeat counter is exhausted, by `error` itself or by a poll.
Every stage of the handler shares that counter, so no later step could run. A
timeout of a fresh allowance, such as instance synthesis or the kernel's, leaves the
counter unexhausted. -/
meta def spent (error : Exception) : MetaM Bool := do
  if error.isMaxHeartbeat then return true
  tryCatchRuntimeEx (do Core.checkMaxHeartbeats "rcf"; pure false) fun poll =>
    pure poll.isMaxHeartbeat

/-- The diagnostic for a replayed false verdict. Finer bounds cannot change it. -/
meta def falseVerdict : String := "rcf: real-coefficient statement is false"

/-- Whether `error` is a final verdict: a replayed false verdict (`falseVerdict`) or an
exactly zero original divisor (`Hex.RCF.Reify.zeroDivisor`). Finer bounds, another pass
or a reduced target cannot change it, so no catch retries it. Both are raised as plain
text, also outside this library, so they are recognized by it. -/
meta def final (error : Exception) : MetaM Bool := do
  return #[falseVerdict, Hex.RCF.Reify.zeroDivisor].contains (← error.toMessageData.toString)

/-- The first step of every catch that retries, falls back or replaces an error: an
interruption propagates, and so does exhaustion of the caller's heartbeat counter,
with its own error, however the step wrapped it (`spent`). -/
meta def recover (error : Exception) : MetaM Unit := do
  if error.isInterrupt || error.isMaxHeartbeat then throw error
  Core.checkMaxHeartbeats "rcf"

/-- Run a search or replay step whose every ordinary failure fails only the current
provider request (`retryTag`); the maximum recursion depth becomes `depthTag`
(`limit?`). A failed validation or invariant (`Hex.RCF.invariantTag`), a final verdict
(`final`) and an error `keep` accepts propagate unchanged, after `recover`. -/
meta def tagging (keep : Exception → MetaM Bool) (action : MetaM α) : MetaM α :=
  tryCatchRuntimeEx action fun error => do
    recover error
    if Hex.RCF.invariant error || (← final error) || (← keep error) then throw error
    let .error _ message := error | throw error
    if (← limit? error) == some depthTag then throwDepth (← namingDepth message)
    throwRetry message

/-- `tagging` that keeps errors already tagged `retryTag` or `depthTag`. -/
meta def replayed (action : MetaM α) : MetaM α :=
  tagging (fun error => pure (taggedWith retryTag error || taggedWith depthTag error)) action

end Hex.RCF.RealCoefficients.Retry
