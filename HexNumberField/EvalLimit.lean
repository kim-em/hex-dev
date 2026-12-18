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
squaring and product of a compiled `PolyQuot` power, and every compiled inverse, calls
`allow` first: the call polls the limit's heartbeat deadline and cancellation token, and
declines an operation whose worst-case size exceeds the work limit. Once a check declines, the limit records why, and every later
check on the thread declines too, so the operations return a substitute without doing
their work: `1` for a power of a nonzero element or an inverse, and `0` for a power of
`0`. The evaluation's value is then meaningless, and `withLimit` reports the stop so that
the caller discards it.

Pure compiled code cannot be aborted, so the substitute exists for the rest of the stopped
evaluation. It is zero exactly when the true result is, in a field, so a branch on a proof
that a result is (non)zero still takes a case its proof allows. Only code running inside
the evaluation can observe the substitute itself: a shared `Thunk` or memo cache it forces
or fills then keeps the substitute for later readers. Other code sees nothing, since the
caller never uses the result. In a presentation that is not a field, a nilpotent element's
power is zero while its substitute is `1`.

A limit applies to the thread that installed it, for the duration of `withLimit`: work in
a task spawned from it is not limited, and a nested `withLimit` replaces the outer limit
until it returns, reporting its own stop.

Logically `allow` is `true`, so this changes no statement: it acts only through
`implemented_by` on compiled code.
-/

namespace Hex.EvalLimit

/-- Why a limited evaluation stopped. -/
inductive Stop where
  /-- An operation's worst-case size `requested` exceeded the work limit `limit`. -/
  | work (limit requested : Nat)
  /-- The heartbeat deadline passed or the cancellation token was set. -/
  | interrupted
deriving Repr, BEq

/-- A limit on the compiled fixed-field arithmetic of one thread. -/
structure Limit where
  /-- The largest worst-case size of one operation. -/
  work : Nat
  /-- The `IO.getNumHeartbeats` count after which operations stop, if any. -/
  deadline : Option Nat := none
  /-- A cancellation token that stops operations once set. -/
  cancel : Option IO.CancelToken := none
  /-- Why a check declined, once one has. -/
  stop : Option Stop := none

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

/-- Decide whether an operation of worst-case size `requested ()` may run under the
current thread's limit, recording the stop when it may not. -/
def check (requested : Unit → Nat) : BaseIO Bool := do
  let entries ← limits.get
  if entries.isEmpty then return true
  let tid ← IO.getTID
  let some limit := find? entries tid | return true
  if limit.stop.isSome then return false
  let mut stop : Option Stop := none
  if let some deadline := limit.deadline then
    if (← IO.getNumHeartbeats) > deadline then stop := some .interrupted
  if stop.isNone then
    if let some token := limit.cancel then
      if ← token.isSet then stop := some .interrupted
  if stop.isNone then
    let n := requested ()
    if n > limit.work then stop := some (.work limit.work n)
  let some reason := stop | return true
  limits.modify fun entries => update entries tid (some { limit with stop := some reason })
  return false

/-- The compiled implementation of `allow`. -/
unsafe def allowImpl (requested : Unit → Nat) : Bool :=
  match unsafeBaseIO (check requested) with
  | b => b

/-- Whether a compiled operation of worst-case size `requested ()` may run. Logically
`true`; compiled code checks the current thread's `Limit`, computing `requested` only
when one is installed. -/
@[expose, implemented_by allowImpl]
def allow (_requested : Unit → Nat) : Bool := true

/-- Run `act` under `limit` on the current thread, restoring the thread's previous limit
afterwards, and report why the limit stopped it, if it did. A stopped result is
meaningless. -/
def withLimit {m : Type → Type} {α : Type} [Monad m] [MonadFinally m] [MonadLiftT BaseIO m]
    (limit : Limit) (act : m α) : m (α × Option Stop) := do
  let tid ← (IO.getTID : BaseIO UInt64)
  let previous := find? (← (limits.get : BaseIO _)) tid
  (limits.modify fun entries => update entries tid (some { limit with stop := none }) :
    BaseIO Unit)
  tryFinally
    (do
      let a ← act
      let stop := (find? (← (limits.get : BaseIO _)) tid).bind (·.stop)
      pure (a, stop))
    (limits.modify fun entries => update entries tid previous : BaseIO Unit)

end Hex.EvalLimit
