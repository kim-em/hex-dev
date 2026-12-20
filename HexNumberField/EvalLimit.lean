/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public section

/-!
Limits on compiled fixed-field arithmetic.

Compiled code cannot poll `maxHeartbeats` or cancellation, so a caller that evaluates
untrusted code natively (a tactic evaluating a user's `QAdjoin` coordinates, say) can
install a `Limit` for the current thread with `withLimit`. While it is installed, every
exponent halving, squaring and product of a compiled `PolyQuot` power, and every
compiled inverse, calls `allow` first: the call polls the limit's heartbeat deadline and
cancellation token, and declines an operation whose estimated size exceeds the work
limit. Once a check declines, the limit records why, and every later check on the thread
declines too, so the operations return a substitute without doing their work:
`PolyQuot.substitute`, the all-ones vector `1 + x + ⋯ + x^(d - 1)`, for a power of a
nonzero element or an inverse, and `0` for a power of `0`. The evaluation's value is
then meaningless, and `withLimit` reports the stop so that the caller discards it.

Pure compiled code cannot be aborted, so the substitute exists for the rest of the
stopped evaluation, and every piece of code that evaluation runs, library code included,
sees it from the moment it is returned. It keeps the invariants code can rely on without
proof: it is zero exactly when the true result is, in a field, so a branch on a proof
that a result is (non)zero still takes a case its proof allows, and it has `d`
coordinates, as a generic element does. What remains is the boundary: code that relies
on a proof about the exact number of a result's coordinates, or about their values, can
find that proof false of the substitute, and an algorithm handed a substitute computes a
wrong value and may do more work than it would have, within its own bounds: a division
whose leading coefficient's inverse was refused does not clear that coefficient, say. A
shared `Thunk`, memo cache or once-initialized cell that the evaluation forces or fills
keeps the substitute for later readers, outside the evaluation too; so does a cell the
compiler generates for a closed term, such as a power of a constant, first forced during
a stopped evaluation. `allow` itself is `@[never_extract]`, so its own calls are neither
hoisted nor shared. Apart from such caches, code outside the evaluation sees no
substitute, since the caller discards the evaluation's value. In a presentation that is
not a field, a high enough power of a nilpotent element is zero while its substitute is
not.

The checks cover exponent halvings, squarings and odd-exponent products of compiled
powers and inverses of nonzero elements, on the installing thread. A standalone product
is not checked, so that ordinary arithmetic pays nothing for the limit, and neither is
code run by native module initialization, which does not run under a limit.

A limit applies to the thread that installed it, for the duration of `withLimit`: work
in a task spawned from it is not limited, and a nested `withLimit` replaces the outer
limit until it returns, reporting its own stop.

Logically `allow` is `true`, so this changes no statement: it acts only through
`implemented_by` on compiled code.
-/

namespace Hex.EvalLimit

/-- Why a limited evaluation stopped. -/
inductive Stop where
  /-- An operation's estimated size `requested` exceeded the work limit `limit`. -/
  | work (limit requested : Nat)
  /-- The heartbeat deadline passed or the cancellation token was set. -/
  | interrupted
deriving Repr, BEq

/-- A limit on the compiled fixed-field arithmetic of one thread. -/
structure Limit where
  /-- The largest estimated size of one operation. -/
  work : Nat
  /-- The `IO.getNumHeartbeats` count after which operations stop, if any. -/
  deadline : Option Nat := none
  /-- A cancellation token that stops operations once set. -/
  cancel : Option IO.CancelToken := none
  /-- Why a check declined, once one has. -/
  stopped : Option Stop := none

/-- The installed limits, one per thread id. Usually empty, so an unlimited operation
reads one reference and stops. -/
initialize limits : IO.Ref (Array (UInt64 × Limit)) ← IO.mkRef #[]

private def find? (entries : Array (UInt64 × Limit)) (tid : UInt64) : Option Limit :=
  (entries.find? (·.1 == tid)).map (·.2)

private def update (entries : Array (UInt64 × Limit)) (tid : UInt64)
    (limit : Option Limit) : Array (UInt64 × Limit) :=
  let rest := entries.filter (·.1 != tid)
  match limit with
  | some limit => rest.push (tid, limit)
  | none => rest

/-- Decide whether an operation of estimated size `requested ()` may run under the
current thread's limit, recording the stop when it may not. -/
def check (requested : Unit → Nat) : BaseIO Bool := do
  let entries ← limits.get
  if entries.isEmpty then return true
  let tid ← IO.getTID
  let some limit := find? entries tid | return true
  if limit.stopped.isSome then return false
  let mut stopped : Option Stop := none
  if let some deadline := limit.deadline then
    if (← IO.getNumHeartbeats) > deadline then stopped := some .interrupted
  if stopped.isNone then
    if let some token := limit.cancel then
      if ← token.isSet then stopped := some .interrupted
  if stopped.isNone then
    let n := requested ()
    if n > limit.work then stopped := some (.work limit.work n)
  let some reason := stopped | return true
  limits.modify fun entries => update entries tid (some { limit with stopped := some reason })
  return false

/-- The compiled implementation of `allow`. -/
@[never_extract]
unsafe def allowImpl (requested : Unit → Nat) : Bool :=
  match unsafeBaseIO (check requested) with
  | b => b

/-- Whether a compiled operation of estimated size `requested ()` may run. Logically
`true`; compiled code checks the current thread's `Limit`, computing `requested` only
when one is installed. Its calls are never extracted or shared, so each runs where it is
written. -/
@[never_extract, expose, implemented_by allowImpl]
def allow (_requested : Unit → Nat) : Bool := true

/-- Run `act` under `limit` on the current thread, restoring the thread's previous limit
afterwards, and report why the limit stopped it, if it did. A stopped result is
meaningless. -/
def withLimit {m : Type → Type} {α : Type} [Monad m] [MonadFinally m] [MonadLiftT BaseIO m]
    (limit : Limit) (act : m α) : m (α × Option Stop) := do
  let tid ← (IO.getTID : BaseIO UInt64)
  let previous := find? (← (limits.get : BaseIO _)) tid
  (limits.modify fun entries => update entries tid (some { limit with stopped := none }) :
    BaseIO Unit)
  tryFinally
    (do
      let a ← act
      let stopped := (find? (← (limits.get : BaseIO _)) tid).bind (·.stopped)
      pure (a, stopped))
    (limits.modify fun entries => update entries tid previous : BaseIO Unit)

end Hex.EvalLimit
