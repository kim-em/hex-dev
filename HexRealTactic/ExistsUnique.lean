/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Basic.ExistsUnique
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Replace

/-!
# Unique existence in the goal

No method of `rcf` reads `∃! x, P x`. The front-end rewrites each occurrence in the goal by the
definition of `ExistsUnique`, to `∃ x, P x ∧ ∀ y, P y → y = x`, and the methods run on that.
The rewritten goal is definitionally equal to the stated one, so the proof closes the stated goal
with no further step. Hypotheses are not rewritten.
-/

public meta section

namespace Hex.RealTactic.ExistsUnique

open Lean Meta Elab Tactic

/-- The line that a failure on a rewritten goal carries below its first line. -/
def note : String :=
  "  ∃! was expanded by its definition: ∃! x, P x to ∃ x, P x ∧ ∀ y, P y → y = x."

/-- `e` with every `ExistsUnique α p` replaced by `∃ x, p x ∧ ∀ y, p y → y = x`, `p` applied by
β-reduction. Occurrences inside `p` are replaced too. -/
def expand (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let .const ``ExistsUnique [u] := e.getAppFn | return .continue
    let #[α, p] := e.getAppArgs | return .continue
    let n := match p.consumeMData with | .lam n .. => n | _ => `x
    let ex ← withLocalDeclD n α fun x => withLocalDeclD `y α fun y => do
      let unique ← mkForallFVars #[y] (← mkArrow (p.beta #[y]) (← mkEq y x))
      mkLambdaFVars #[x] (mkAnd (p.beta #[x]) unique)
    return .visit (mkApp2 (mkConst ``Exists [u]) α ex))

/-- Rewrite every `∃!` in the main goal's target by its definition, and return whether the
target had one. A target without `ExistsUnique` is left as it is. -/
def expandTarget : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if (target.find? (·.isConstOf ``ExistsUnique)).isNone then return false
  let expanded ← expand target
  if expanded == target then return false
  replaceMainGoal [← goal.change expanded]
  return true

/-- `e` with `note` inserted below the first line of its message. Interrupts and runtime
exceptions, such as heartbeat exhaustion, are returned unchanged. -/
def annotate (e : Exception) : MetaM Exception := do
  if e.isInterrupt || e.isRuntime then return e
  let .error ref msg := e | return e
  let text ← (← addMessageContext msg).toString
  let (first, rest) := match text.splitOn "\n" with
    | [] => ("", [])
    | l :: ls => (l, ls)
  return .error ref m!"{"\n".intercalate (first :: note :: rest)}"

end Hex.RealTactic.ExistsUnique
