/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

/-!
# Elapsed time for reports

The only reads of a clock in `rcf`. The report of a failed call shows how long an attempt took,
and the `rcf.dispatch` trace times each attempt. The times are diagnostics only: no proof term
and no choice of method depends on them, and nothing here loops on the clock.
-/

public meta section

namespace Hex.RealTactic.Elapsed

/-- Run `act`, and return its result with the wall-clock time it took in milliseconds, read from
the monotonic clock before and after it. -/
def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (act : m α) :
    m (α × Float) := do
  let start ← IO.monoNanosNow
  let a ← act
  let ms := ((← IO.monoNanosNow) - start).toFloat / 1e6
  return (a, ms)

end Hex.RealTactic.Elapsed
