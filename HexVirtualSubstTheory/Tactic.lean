/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Soundness
public meta import HexVirtualSubstTheory.Soundness
public meta import HexRealFormulaTheory.Reify

public meta section

/-!
The `virtual_subst` tactic: exact reflection of a real-arithmetic goal.

The goal, with its free real locals and the explicitly selected hypotheses
universally closed, is reified by the shared `Hex.RealFormula` reifier. The
compiled eliminator first runs at elaboration time to select a route and
produce diagnostics. The nested route asks the kernel to reduce
`Kernel.decideTree` on the scoped formula, eliminating each quantified
subformula over the variables in scope there; the prenex route reduces
`Kernel.decide?` on the prenex form. `decideScoped_correct` or `decide_correct`
and the reifier's equivalence transport the result to the goal. A closed computation of `false` is reported
and leaves the goal open.
-/

namespace Hex.VirtualSubst.Tactic

open Lean Meta Elab Tactic
open Hex.RealFormula

/-- Proof routes. Only exact reflection is implemented. -/
inductive Mode where
  | reflect
  | certificate
  deriving DecidableEq, Repr

structure Config where
  mode : Mode := .reflect
  maxSteps : Nat := 100000
  maxNodes : Nat := 1000000
  maxTerms : Nat := 1000000
  /-- Certificate replay budget; unused until the certificate route exists. -/
  maxReplay : Nat := 1000000

declare_config_elab elabConfig Config

def Config.budget (cfg : Config) : Budget :=
  { maxSteps := cfg.maxSteps, maxNodes := cfg.maxNodes, maxTerms := cfg.maxTerms }

def quoteBudget (b : Budget) : Expr :=
  mkApp3 (mkConst ``Budget.mk) (mkNatLit b.maxSteps) (mkNatLit b.maxNodes) (mkNatLit b.maxTerms)

/-- The source binder of an output coordinate. -/
def coordinateName (r : Reify.Result) (i : Nat) : MessageData :=
  match r.prefixMap[i]? with
  | some (id, _) =>
    match r.binders.find? (·.id == id) with
    | some b => m!"`{b.name}`"
    | none => m!"coordinate {i}"
  | none => m!"coordinate {i}"

def describe (r : Reify.Result) (b : Budget) : Reason → MessageData
  | .degreeExceeded i d bound =>
      m!"degreeExceeded: {coordinateName r i} has degree {d}, above the quadratic bound {bound}"
  | .malformed => m!"malformed list-form input"
  | .stepBudget => m!"stepBudget: more than maxSteps = {b.maxSteps} test points"
  | .nodeBudget => m!"nodeBudget: eliminated formula exceeds maxNodes = {b.maxNodes}"
  | .termBudget => m!"termBudget: eliminated formula exceeds maxTerms = {b.maxTerms}"
  | reason => m!"{repr reason}"

/-- A nested-route decline. Its coordinates count the binders enclosing a
subformula, so a degree refusal names the depth of the eliminated binder. -/
def describeNested (r : Reify.Result) (b : Budget) : Reason → MessageData
  | .degreeExceeded i d bound =>
      m!"degreeExceeded: the binder at depth {i} has degree {d}, above the quadratic bound {bound}"
  | reason => describe r b reason

private unsafe def evalOutcomeUnsafe (e : Expr) : MetaM Kernel.Outcome :=
  evalExpr Kernel.Outcome (mkConst ``Kernel.Outcome) e

/-- Compiled evaluation of the prenex eliminator, to select the route. -/
@[implemented_by evalOutcomeUnsafe]
private opaque evalOutcome (e : Expr) : MetaM Kernel.Outcome

private unsafe def evalNestedUnsafe (e : Expr) : MetaM (ElimResult Formula) := do
  evalExpr (ElimResult Formula) (← mkAppM ``ElimResult #[mkConst ``Kernel.Body]) e

/-- Compiled evaluation of nested elimination, to select the route. -/
@[implemented_by evalNestedUnsafe]
private opaque evalNested (e : Expr) : MetaM (ElimResult Formula)

private unsafe def evalNatUnsafe (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e

/-- Compiled evaluation of a size, for the report. -/
@[implemented_by evalNatUnsafe]
private opaque evalNat (e : Expr) : MetaM Nat

/-- Add a closed proof as an auxiliary lemma, checked by the kernel exactly once. -/
def addClosedProof (target proof : Expr) : MetaM Expr := do
  if target.hasFVar || target.hasMVar || proof.hasFVar || proof.hasMVar then
    throwError "virtual_subst: open kernel obligation (implementation failure){indentExpr target}"
  let name ← withOptions (Lean.Elab.async.set · false) do
    mkAuxLemma [] target proof (cache := false)
  return mkConst name

/-- What a successful run reports. -/
structure Report where
  route : String
  parameters : Nat
  binders : Nat
  nodes : Nat
  kernelMs : Nat

/-- Real local constants occurring in the given expressions, in context order.
Local definitions are expected to have been unfolded. -/
def realParameters (es : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    unless ← isDefEq d.type (mkConst ``Real) do continue
    let x := d.toExpr
    if es.any (fun e => e.containsFVar d.fvarId) then out := out.push x
  return out

/-- Prove `target` from the selected hypotheses by exact reflection. -/
def prove (cfg : Config) (stx : Syntax) (target : Expr) (hyps : Array Expr) :
    MetaM (Expr × Report) := do
  if cfg.mode == .certificate then
    throwError "virtual_subst: backendUnavailable: the certificate route is not implemented; \
      use the default reflection route"
  let target ← zetaReduce (← instantiateMVars target)
  let hypTypes ← hyps.mapM fun h => do zetaReduce (← instantiateMVars (← inferType h))
  let params ← realParameters (hypTypes.push target)
  let body ← hypTypes.foldrM (fun t b => mkArrow t b) target
  let source ← mkForallFVars params body
  if source.hasFVar then
    throwError "virtual_subst: the goal depends on a non-real local or an unselected hypothesis"
  let r ← Reify.reify! source (config := { reference := stx })
  let budget := cfg.budget
  let ρ := mkApp (mkConst ``Fin.elim0 [1]) (mkConst ``Real)
  let rhs ← mkAppM ``Option.some #[mkConst ``Bool.true]
  let iff := mkApp r.proof ρ
  let finish (route : String) (lhs : Expr) (sentence : Expr → Expr) (size : Expr) := do
    let nodes ← evalNat size
    let t0 ← IO.monoMsNow
    let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let t1 ← IO.monoMsNow
    let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence hEq]) source
    return (mkAppN closed (params ++ hyps),
      ⟨route, params.size, r.binders.size, nodes, t1 - t0⟩)
  let falseVerdict : MetaM (Expr × Report) :=
    throwError "virtual_subst: the closed computation is false; the goal is not proved \
      (a false verdict is diagnostic only)"
  -- Nested route: eliminate each quantified subformula over the variables in scope.
  let tree ← mkAppM ``toTree #[r.scopedFormula]
  let nestedReason ← match ← evalNested (mkApp3 (mkConst ``Kernel.nested) (mkNatLit 0) tree
      (quoteBudget budget)) with
    | .success ψ =>
      unless Kernel.evalClosed ψ do return ← falseVerdict
      return ← finish "nested" (mkApp2 (mkConst ``Kernel.decideTree) tree (quoteBudget budget))
        (fun h => mkApp4 (mkConst ``decideScoped_correct) r.scopedFormula
          (quoteBudget budget) h ρ)
        (mkApp (mkConst ``Kernel.Tree.nodeCount) tree)
    | .declined reason => pure reason
  -- Prenex route, whose residuals name the source binder of a failing coordinate.
  let parts ← mkAppM ``kernelParts #[r.formula]
  let qs ← mkAppM ``Prod.fst #[parts]
  let φ ← mkAppM ``Prod.snd #[parts]
  let outcome ← evalOutcome (mkApp4 (mkConst ``Kernel.qe) (mkNatLit 0) qs φ (quoteBudget budget))
  match outcome with
  | .residual pre _ reason =>
    let pre := String.intercalate " " (pre.map fun | .existsReal => "∃" | .forallReal => "∀")
    throwError "virtual_subst: {describe r budget reason}; residual prefix `{pre}`. \
      The nested route also declined: {describeNested r budget nestedReason}. \
      No fallback backend is available for this residual."
  | .success ψ =>
    unless Kernel.evalClosed ψ do return ← falseVerdict
  let lhs := mkApp3 (mkConst ``Kernel.decide?) qs φ (quoteBudget budget)
  finish "prenex" lhs
    (fun h => mkApp4 (mkConst ``decide_correct) r.formula (quoteBudget budget) h ρ)
    (← mkAppM ``Formula.nodeCount #[φ])

/-- Prove a real-arithmetic goal by quadratic virtual substitution. Free real
locals are universally closed; hypotheses are used only when listed. -/
syntax (name := virtualSubst) "virtual_subst" optConfig (" [" term,* "]")? : tactic

/-- As `virtual_subst`, also reporting the route and sizes. -/
syntax (name := virtualSubstQ) "virtual_subst?" optConfig (" [" term,* "]")? : tactic

def run (stx : Syntax) (report : Bool) : TacticM Unit := withMainContext do
  let cfg ← elabConfig stx[1]
  let hyps ← if stx[2].isNone then pure #[] else
    stx[2][1].getSepArgs.mapM fun t => elabTerm t none
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let (proof, rep) ← prove cfg stx target hyps
  unless ← isDefEq (← inferType proof) target do
    throwError "virtual_subst: assembled proof has the wrong type (implementation failure)"
  goal.assign proof
  replaceMainGoal []
  if report then
    let plain := mkNode ``virtualSubst #[Lean.mkAtom "virtual_subst", stx[1], stx[2]]
    Meta.Tactic.TryThis.addSuggestion stx plain
    logInfo m!"route: reflect ({rep.route}); {rep.parameters} parameter(s) closed, \
      {rep.binders} binder(s), {rep.nodes} node(s), kernel check {rep.kernelMs} ms"

@[tactic virtualSubst] def evalVirtualSubst : Tactic := fun stx => run stx false
@[tactic virtualSubstQ] def evalVirtualSubstQ : Tactic := fun stx => run stx true

end Hex.VirtualSubst.Tactic
