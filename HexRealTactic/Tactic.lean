/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.Tactic
public import HexVirtualSubstTheory.Tactic
public import HexCoveringsTheory.Tactic
public import HexCADTheory.Tactic

/-!
# One real-arithmetic tactic

Importing this module makes `rcf` the single front-end for the real-arithmetic decision
procedures of Hex. It reads the shape of the goal, keeps the methods that can apply, and tries
them in order until one closes the goal:

* `rcf`: one quantified real variable and no real parameters, with the closed real coefficients
  that the `@[rcf_handler]` handlers in the environment read: those of the development adapter
  `HexRCF.RealCoefficients` read `Real.sqrt 2` and registered constants such as `Real.pi`;
* `virtual_subst`: virtual substitution, for goals of low degree in the quantified variables;
* `nra`: one block of quantifiers that are all `∀` or all `∃`, by cylindrical coverings;
* `cad`: any polynomial first-order goal, by cylindrical algebraic decomposition.

Every method closes the goal only through its own kernel-checked certificate; the front-end adds
no trusted step. A method that fails is rolled back and the next one runs. When every method
fails, the error lists each method with why it did not apply or how it failed.

The front-end syntax has higher parser priority than the univariate `rcf` of `HexRCF`, so a file
that does not import this module keeps the univariate tactic, and a file that does gets the
front-end, which still reaches the univariate method as `(method := .rcf)`.
-/

public meta section

namespace Hex.RealTactic

open Lean Meta Elab Tactic

initialize registerTraceClass `rcf.dispatch

/-- A decision procedure the front-end can dispatch to. `auto` lets the front-end choose. -/
inductive Method where
  | auto
  | rcf
  | virtualSubst
  | nra
  | cad
  deriving DecidableEq, Repr, Inhabited

/-- The methods in dispatch order. -/
def order : List Method := [.rcf, .virtualSubst, .nra, .cad]

/-- The tactic that runs a method on its own. -/
def Method.name : Method → String
  | .auto => "auto"
  | .rcf => "rcf"
  | .virtualSubst => "virtual_subst"
  | .nra => "nra"
  | .cad => "cad"

/-- Options of the front-end. -/
structure Config where
  /-- Run only this method, and report its own error if it fails. -/
  method : Method := .auto
  /-- The methods the front-end may try. -/
  methods : List Method := order
  /-- Cells budget of the coverings search of `nra`. -/
  cells : Nat := 2000

declare_config_elab elabConfig Config

/-! ## The shape of a goal -/

/-- What the dispatcher reads off a goal. -/
structure Shape where
  /-- Kinds of the leading block of real quantifiers, `true` for `∀`. Propositional antecedents
  between them do not end the block. -/
  block : Array Bool := #[]
  /-- A real quantifier occurs outside the leading block. -/
  nested : Bool := false
  /-- Real quantifiers in the goal. -/
  binders : Nat := 0
  /-- Real variables of the local context that occur in the goal. -/
  params : Nat := 0
  /-- A real term that is not a polynomial in the variables, such as `Real.pi` or `Real.sqrt x`. -/
  atom : Option Expr := none

/-- Heads of real terms that the polynomial reifier does not read: only the univariate method
handles them, through its coefficient handlers. -/
def opaqueHeads : List Name :=
  [``Real.pi, ``Real.sqrt, ``NNReal.sqrt, ``Real.exp, ``Real.log, ``Real.sin, ``Real.cos,
    ``Real.tan, ``Real.arctan, ``Real.rpow]

/-- A non-polynomial real term: a head in `opaqueHeads`, or a power with a real exponent. -/
def isOpaque (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ =>
      opaqueHeads.contains n ||
        (n == ``HPow.hPow && e.getAppNumArgs == 6 && (e.getArg! 1).isConstOf ``Real)
  | _ => false

/-- A real existential `∃ x : ℝ, p x`, with its body under the bound variable. -/
def realExists? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``Exists, #[ty, .lam _ _ body _]) => if ty.isConstOf ``Real then some body else none
  | _ => none

/-- Count the real quantifiers of `e`, every one of which lies outside the leading block. -/
partial def countNested (e : Expr) : StateM Shape Unit := do
  match e with
  | .forallE _ d b _ =>
      if d.isConstOf ``Real then
        modify fun s => { s with binders := s.binders + 1, nested := true }
      countNested d; countNested b
  | .lam _ d b _ => countNested d; countNested b
  | .mdata _ b => countNested b
  | .letE _ t v b _ => countNested t; countNested v; countNested b
  | .app .. =>
      if (realExists? e).isSome then
        modify fun s => { s with binders := s.binders + 1, nested := true }
      e.withApp fun f args => do countNested f; args.forM countNested
  | _ => pure ()

/-- Read the leading block of real quantifiers of `e`, then the rest. -/
partial def scanBlock (e : Expr) : StateM Shape Unit := do
  match e with
  | .mdata _ b => scanBlock b
  | .forallE _ d b _ =>
      if d.isConstOf ``Real then
        modify fun s => { s with block := s.block.push true, binders := s.binders + 1 }
        scanBlock b
      else if !b.hasLooseBVars then
        countNested d; scanBlock b
      else countNested e
  | _ =>
      match realExists? e with
      | some body =>
          modify fun s => { s with block := s.block.push false, binders := s.binders + 1 }
          scanBlock body
      | none => countNested e

/-- The shape of `target` in the current local context. -/
def shape (target : Expr) : MetaM Shape := do
  let target ← instantiateMVars target
  let ((), s) := (scanBlock target).run {}
  let mut params := 0
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if d.type.isConstOf ``Real && target.containsFVar d.fvarId then params := params + 1
  return { s with params, atom := target.find? isOpaque }

/-- Why `m` cannot prove a goal of shape `s`, if it cannot. -/
def notApplicable (s : Shape) : Method → Option MessageData
  | .rcf =>
      if s.binders != 1 then
        some m!"it needs exactly one quantified real variable, and the goal has {s.binders}"
      else if s.nested then some m!"the quantifier is not at the head of the goal"
      else if s.params != 0 then
        some m!"the goal mentions {s.params} real variable(s) of the local context"
      else none
  | .nra =>
      if let some e := s.atom then some m!"the goal is not polynomial: it contains {e}"
      else if s.nested || (s.block.any id && s.block.any (!·)) then
        some m!"it needs one block of quantifiers that are all `∀` or all `∃`"
      else if s.block.any (!·) && s.params != 0 then
        some m!"an existential goal may not mention real variables of the local context"
      else none
  | .virtualSubst | .cad =>
      if let some e := s.atom then some m!"the goal is not polynomial: it contains {e}"
      else none
  | .auto => some m!"internal error: `auto` is not a method"

/-! ## Running a method -/

/-- Run `m` on the main goal. -/
def run (m : Method) (cfg : Config) (stx : Syntax) (hints : Array Expr) : TacticM Unit := do
  match m with
  | .rcf =>
      let goal ← getMainGoal
      goal.withContext do
        goal.assign (← Hex.RCF.proveGoal (← instantiateMVars (← goal.getType)))
      replaceMainGoal []
  | .virtualSubst =>
      let goal ← getMainGoal
      goal.withContext do
        let target ← instantiateMVars (← goal.getType)
        let (proof, _) ← Hex.VirtualSubst.Tactic.prove {} stx target hints
        unless ← isDefEq (← inferType proof) target do
          throwError "virtual_subst: assembled proof has the wrong type (implementation failure)"
        goal.assign proof
      replaceMainGoal []
  | .nra =>
      -- TODO: pass `cfg.cells` once `nra` takes a cells budget.
      unless cfg.cells == ({} : Hex.Coverings.Budget).cells do
        throwError "nra: this version of `nra` has no cells option; only the default \
          {({} : Hex.Coverings.Budget).cells} is available"
      Hex.Coverings.Tactic.evalNra stx
  | .cad => Hex.CAD.Tactic.evalCad stx
  | .auto => throwError "rcf: internal error: `auto` is not a method"

/-- Run `m` with a fresh heartbeat budget, rolling back and returning its error if it fails.
Interrupts propagate. -/
def attempt (m : Method) (cfg : Config) (stx : Syntax) (hints : Array Expr) :
    TacticM (Option Exception) := do
  let saved ← saveState
  let start ← IO.monoNanosNow
  let result ← tryCatchRuntimeEx (withCurrHeartbeats (run m cfg stx hints) *> pure none)
    fun e => do
      if e.isInterrupt then throw e
      saved.restore (restoreInfo := true)
      pure (some e)
  let ms := ((← IO.monoNanosNow) - start).toFloat / 1e6
  if let some e := result then
    trace[rcf.dispatch] "{m.name}: failed in {ms} ms: {e.toMessageData}"
  else
    trace[rcf.dispatch] "{m.name}: proved in {ms} ms"
  return result

/-- Messages of the methods' checked false verdicts. A method that reports a goal false has
decided it under the hypotheses it used; when those are all the hypotheses of the context, no
other method can prove the goal, and dispatch stops. A verdict whose wording is not listed here
only costs the remaining attempts. -/
def falseVerdicts : List String :=
  ["rcf: the existential sentence is false", "rcf: the universal sentence is false",
    "virtual_subst: the closed computation is false", "nra: the goal is false",
    "cad: the goal is false", "cad: the stated answer disagrees with the elimination"]

/-- The hypotheses `virtual_subst` receives: the hints, or else the hypotheses of the local
context that reify quantifier-free over its real variables, which `nra` and `cad` use. -/
def hypotheses (hints : Option (Array Expr)) : TacticM (Array Expr) := withMainContext do
  match hints with
  | some hs => pure hs
  | none => Hex.CAD.Tactic.contextHyps (← Hex.Coverings.Tactic.localReals)

/-- The propositional hypotheses of the local context. -/
def propHyps : TacticM (Array Expr) := withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if ← isProp d.type then out := out.push d.toExpr
  return out

/-- The front-end: run the pinned method, or try the applicable allowed methods in order. -/
def dispatch (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) : TacticM Unit := do
  let hyps ← hypotheses hints
  if cfg.method != .auto then
    trace[rcf.dispatch] "{cfg.method.name}: pinned"
    return ← run cfg.method cfg stx hyps
  let s ← withMainContext do shape (← getMainTarget)
  let atom := match s.atom with | some e => m!"{e}" | none => m!"none"
  trace[rcf.dispatch] "shape: block {s.block}, nested {s.nested}, {s.binders} binder(s), \
    {s.params} parameter(s), non-polynomial term {atom}"
  -- A false verdict decides the goal only when the method saw every hypothesis.
  let all ← propHyps
  let context ← withMainContext do
    Hex.CAD.Tactic.contextHyps (← Hex.Coverings.Tactic.localReals)
  let used : Method → Array Expr
    | .virtualSubst => hyps
    | .nra | .cad => context
    | _ => #[]
  let unused (seen : Array Expr) := all.filter (!seen.contains ·)
  let mut report : Array MessageData := #[]
  for m in order do
    unless cfg.methods.contains m do
      report := report.push m!"{m.name}: not allowed by `methods`"
      continue
    if let some why := notApplicable s m then
      trace[rcf.dispatch] "{m.name}: not applicable: {why}"
      report := report.push m!"{m.name}: not applicable: {why}"
      continue
    match ← attempt m cfg stx hyps with
    | none => return
    | some e =>
        let msg ← e.toMessageData.toString
        report := report.push m!"{m.name}: failed: {msg}"
        if falseVerdicts.any (msg.contains ·) && (unused (used m)).isEmpty then
          throwError "rcf: the goal is false, so no other method was tried.\n\
            {MessageData.joinSep report.toList "\n"}"
  throwError "rcf: no method proved the goal.\n{MessageData.joinSep report.toList "\n"}"

/-- Prove a real-arithmetic goal with the cheapest decision procedure that applies: the
univariate `rcf`, `virtual_subst`, `nra` or `cad`, falling through to the next when one fails.
`(method := .cad)` runs one method only; `(methods := [.nra, .cad])` restricts the methods
tried; `(cells := n)` sets the cells budget of `nra`; `[h₁, …]` lists the hypotheses for
`virtual_subst`, which otherwise receives those that `nra` and `cad` use. `set_option trace.rcf.dispatch true` shows the methods tried and their times. -/
syntax (name := rcf) (priority := high) "rcf" optConfig (" [" term,* "]")? : tactic

@[tactic rcf] def evalRcf : Tactic := fun stx => withMainContext do
  let cfg ← elabConfig stx[1]
  let hints ← if stx[2].isNone then pure none else
    some <$> stx[2][1].getSepArgs.mapM fun t => elabTerm t none
  dispatch cfg stx hints

end Hex.RealTactic
