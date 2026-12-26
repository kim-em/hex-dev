/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexNumberField.EvalLimit
public meta import Lean

public meta section

/-! The fixed-field work limit, and `limited`, which runs native evaluations under it. -/

namespace Hex.RCF.RealCoefficients.FieldLimit

open Lean Meta

/-- The name reported when `fieldWorkLimit` declines. -/
def fieldWorkName : String := "field operation bits (uninterruptible-evaluation guard)"

/-- The largest estimated size of the numbers one native field operation builds. -/
def fieldWorkLimit : Nat := 2 ^ 23

/-- Run a native evaluation under a `Hex.EvalLimit.Limit`, so that the compiled
fixed-field powers and inverses it performs poll the elaboration's heartbeat limit and
cancellation and decline an operation above `fieldWorkLimit` before it runs.
`FieldRuntime.evalRatPoly`, which evaluates payload leaves as written, runs under it, and
so do both stages of fixed-field certificate production (`FieldLiteral.produceRefining`);
the other evaluators run library constructions of already bounded values and are not
limited. Only those powers and inverses poll: other native work, such as comparing sign
keys, polls nothing, so the limit does not bound it; the heartbeat counter counts only
small allocations, which such work makes few of. A
stopped evaluation's value is never used: an interruption is rethrown by
`Core.checkSystem`, and a declined operation is reported by name. The code the leaf runs,
library code included, sees the substitute a refused operation returns, and a cache it
fills keeps it, as `Hex.EvalLimit` describes. -/
def limited (act : MetaM α) : MetaM α := do
  let ctx ← readThe Core.Context
  let deadline := if ctx.maxHeartbeats == 0 then none
    else some (ctx.initHeartbeats + ctx.maxHeartbeats)
  let (a, stopped) ← Hex.EvalLimit.withLimit
    { work := fieldWorkLimit, deadline, cancel := ctx.cancelTk? } act
  match stopped with
  | none => return a
  | some .interrupted =>
    Core.checkSystem "rcf field evaluation"
    throwError "rcf: field evaluation was interrupted"
  | some (.work limit requested) =>
    throwError "rcf: {fieldWorkName} exceeded: limit {limit}, requested {requested}"

end Hex.RCF.RealCoefficients.FieldLimit
