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

/-- The head of `e` and its arguments, reading through metadata in the function position. -/
def spine : Expr → List Expr → Expr × List Expr
  | .app f a, args => spine f (a :: args)
  | .mdata _ f, args => spine f args
  | f, args => (f, args)

/-- `e` with every `ExistsUnique α p` replaced by `∃ x, p x ∧ ∀ y, p y → y = x`, `p` applied by
β-reduction. Metadata in the application is read through. Occurrences inside `α` and `p` are
replaced first, once, before `p` is applied to the two witnesses. As in the definition, `p`
appears twice in the result, so `k` nested occurrences whose innermost body mentions every
witness give `2 ^ k` copies of it. -/
partial def expand (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let (.const ``ExistsUnique [u], [α, p]) := spine e [] | return .continue
    Core.checkSystem "rcf ∃! expansion"
    let α ← expand α
    let p := (← expand p).consumeMData
    let n := match p with | .lam n .. => n | _ => `x
    let ex ← withLocalDeclD n α fun x => withLocalDeclD `y α fun y => do
      let unique ← mkForallFVars #[y] (← mkArrow (p.beta #[y]) (mkApp3 (mkConst ``Eq [u]) α y x))
      mkLambdaFVars #[x] (mkAnd (p.beta #[x]) unique)
    return .done (mkApp2 (mkConst ``Exists [u]) α ex))

/-- Rewrite every `∃!` in the main goal's target by its definition, and return whether the
target changed. A target without `ExistsUnique` is left as it is. -/
def expandTarget : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if (target.find? (·.isConstOf ``ExistsUnique)).isNone then return false
  let expanded ← expand target
  if expanded == target then return false
  -- The rewriting unfolds `ExistsUnique` only: check it at transparency `all`, so that neither
  -- `with_reducible` nor a local `irreducible` attribute rejects it.
  replaceMainGoal [← withTransparency .all (goal.change expanded)]
  return true

/-- The outermost tag of `msg`, such as the name of a named error, read through its context
wrappers. -/
def tag? : MessageData → Option Name
  | .tagged t _ => some t
  | .withContext _ m | .withNamingContext _ m => tag? m
  | _ => none

/-- `e` with `note` inserted below the first line of its message. Interrupts and runtime
exceptions, such as heartbeat exhaustion, are returned unchanged. The message is rendered as
text to find its first line, so expressions in it keep their text but not their hover
information; `dispatch`'s reports are text already. The outermost tag of the message is kept
(`tag?`). An error that mentions a synthetic `sorry` is returned unchanged. -/
def annotate (e : Exception) : MetaM Exception := do
  if e.isInterrupt || e.isRuntime then return e
  let .error ref msg := e | return e
  -- An error that mentions a synthetic `sorry` follows an earlier error, and Lean does not log
  -- it; rendering it as text would lose that mark.
  if msg.hasSyntheticSorry then return e
  -- The namespace and open declarations are those the message would be logged with.
  let naming := { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
  let text ← (← addMessageContext (.withNamingContext naming msg)).toString
  let (first, rest) := match text.splitOn "\n" with
    | [] => ("", [])
    | l :: ls => (l, ls)
  let out := m!"{"\n".intercalate (first :: note :: rest)}"
  return .error ref (match tag? msg with | some t => .tagged t out | none => out)

end Hex.RealTactic.ExistsUnique
