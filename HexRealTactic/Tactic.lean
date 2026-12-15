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
public import HexRealTactic.Purify
public import HexRealTactic.Separate

/-!
# One real-arithmetic tactic

Importing this module makes `rcf` the single front-end for the real-arithmetic decision
procedures of Hex. It reads the shape of the goal, keeps the methods that can apply, and tries
them in order until one closes the goal:

* `rcf`: one quantified real variable and no real parameters, with the closed real coefficients
  that the `@[rcf_handler]` handlers in the environment read: those of the development adapter
  `HexRCF.RealCoefficients` read `Real.sqrt 2` and registered constants such as `Real.pi`;
* `psatz`: a universal polynomial goal, by a Positivstellensatz certificate: the negated goal
  and the hypotheses are refuted by a nonnegative combination of their products and of squares,
  found by linear programming and checked by the kernel as one polynomial identity;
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
  | psatz
  | virtualSubst
  | nra
  | cad
  deriving DecidableEq, Repr, Inhabited

/-- The methods in dispatch order. -/
def order : List Method := [.rcf, .psatz, .virtualSubst, .nra, .cad]

/-- The tactic that runs a method on its own. -/
def Method.name : Method → String
  | .auto => "auto"
  | .rcf => "rcf"
  | .psatz => "psatz"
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
  /-- When no method proves the goal, purify its non-polynomial terms and try the polynomial
  methods again; and try the univariate method on a closed goal under a dummy quantifier. -/
  purify : Bool := true
  /-- Separate a closed comparison by a rational before giving it to the univariate method
  (`Separate.prove?`). -/
  separate : Bool := true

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

/-- `ℝ`, up to definitional unfolding of a closed type, as the methods' reifiers check it. A
type that mentions an enclosing binder is not read as `ℝ`. -/
def isReal (ty : Expr) : MetaM Bool := do
  if ty.isConstOf ``Real then return true
  if ty.hasLooseBVars || ty.hasMVar then return false
  withNewMCtxDepth <| isDefEq ty (mkConst ``Real)

/-- A real existential `∃ x : ℝ, p x`, with its body under the bound variable. -/
def realExists? (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFnArgs with
  | (``Exists, #[ty, .lam _ _ body _]) => return if ← isReal ty then some body else none
  | _ => return none

/-- The number of real quantifiers of `e`, counted in its unshared tree. Each distinct subterm
is visited once, so a goal built with sharing is read in time linear in its distinct subterms. -/
partial def nestedCount (e : Expr) : StateRefT (Std.HashMap Expr Nat) MetaM Nat := do
  if let some n := (← get)[e]? then return n
  Core.checkSystem "rcf"
  let n ← match e with
    | .forallE _ d b _ =>
        return (if ← isReal d then 1 else 0) + (← nestedCount d) + (← nestedCount b)
    | .lam _ d b _ => return (← nestedCount d) + (← nestedCount b)
    | .mdata _ b => nestedCount b
    | .letE _ t v b _ => return (← nestedCount t) + (← nestedCount v) + (← nestedCount b)
    | .app .. => do
        let own := if (← realExists? e).isSome then 1 else 0
        e.withApp fun f args => do
          args.foldlM (fun n a => return n + (← nestedCount a)) (own + (← nestedCount f))
    | _ => pure 0
  modify (·.insert e n)
  return n

/-- Count the real quantifiers of `e`, every one of which lies outside the leading block. -/
def countNested (e : Expr) : StateT Shape (StateRefT (Std.HashMap Expr Nat) MetaM) Unit := do
  let n ← nestedCount e
  if n != 0 then modify fun s => { s with binders := s.binders + n, nested := true }

/-- Read the leading block of real quantifiers of `e`, then the rest. An arrow whose body does
not use its proof is an antecedent and does not end the block. -/
partial def scanBlock (e : Expr) : StateT Shape (StateRefT (Std.HashMap Expr Nat) MetaM) Unit := do
  match e with
  | .mdata _ b => scanBlock b
  | .forallE _ d b _ =>
      if ← isReal d then
        modify fun s => { s with block := s.block.push true, binders := s.binders + 1 }
        scanBlock b
      else if !b.hasLooseBVar 0 then
        countNested d; scanBlock b
      else countNested e
  | _ =>
      match ← realExists? e with
      | some body =>
          modify fun s => { s with block := s.block.push false, binders := s.binders + 1 }
          scanBlock body
      | none => countNested e

/-- The shape of `target` in the current local context. Local definitions are unfolded first,
as the methods do. -/
def shape (target : Expr) : MetaM Shape := do
  let target ← zetaReduce (← instantiateMVars target)
  let (((), s), _) ← ((scanBlock target).run {}).run {}
  let fvars := (collectFVars {} target).fvarSet
  let mut params := 0
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet || (← isProp d.type) then continue
    if (← isReal d.type) && fvars.contains d.fvarId then params := params + 1
  return { s with params, atom := target.find? isOpaque }

/-- Why `m` cannot prove a goal of shape `s`, if it cannot. With `closed`, the univariate method
accepts a goal without real variables, which it proves under a dummy quantifier. -/
def notApplicable (s : Shape) (closed : Bool := false) : Method → Option MessageData
  | .rcf =>
      if closed && s.binders == 0 && s.params == 0 then none
      else if s.binders != 1 then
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
  | .psatz =>
      if let some e := s.atom then some m!"the goal is not polynomial: it contains {e}"
      else if s.nested || s.block.any (!·) then
        some m!"it needs one block of `∀` quantifiers"
      else none
  | .virtualSubst | .cad =>
      if let some e := s.atom then some m!"the goal is not polynomial: it contains {e}"
      else none
  | .auto => some m!"internal error: `auto` is not a method"

/-! ## Running a method -/

/-- The determinant budget of `nra` when dispatch tries it, below the coverings default of 8. A
search that projects a boundary of main-variable degree 4 (determinant size 8) can run for minutes
in compiled code, which neither heartbeats nor the cells budget interrupt, and then fail. With
this budget the measured case refuses in under a second and `cad` gets its turn; it is a measured
effect, not a wall-clock bound. Every goal of the
dispatch measurements that `nra` proves at the default is still proved
(HexRealTactic/SPEC/hex-real-tactic.md § Bounding `nra`). A pinned `(method := .nra)` keeps the
default. -/
def dispatchDetSize : Nat := 6

/-- The hypotheses of the local context that reify quantifier-free over its real variables:
those `nra` and `cad` use, and the dropped rest. -/
def contextHyps : TacticM (Array Expr × Array Hex.RealFormula.Reify.Dropped) :=
  withMainContext do Hex.RealFormula.Reify.contextHyps (← Hex.Coverings.Tactic.localReals)

/-- Prove the main goal by `virtual_subst` from the hypotheses `hyps`, the others being
`dropped?` (by default, every hypothesis not in `hyps`). -/
def runVirtualSubst (stx : Syntax) (hyps : Array Expr)
    (dropped? : Option (Array Hex.RealFormula.Reify.Dropped) := none) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let (proof, _) ← Hex.VirtualSubst.Tactic.prove {} stx target hyps dropped?
    unless ← isDefEq (← inferType proof) target do
      throwError "virtual_subst: assembled proof has the wrong type (implementation failure)"
    goal.assign proof
  replaceMainGoal []

/-- How the univariate method's checked false verdicts begin. -/
def univariateFalse : List String :=
  ["rcf: the existential sentence is false", "rcf: the universal sentence is false",
    "rcf: real-coefficient statement is false", "rcf: the prepared finite sentence is false"]

/-- Run `m` on the main goal. Without hints, `virtual_subst` receives the hypotheses that `nra`
and `cad` use, and if it fails with them it runs again with none, since a hypothesis can raise
the degree of a goal it does not need. The error reported is that of the first run. -/
def run (m : Method) (cfg : Config) (stx : Syntax) (hints : Option (Array Expr))
    (pinned : Bool := false) : TacticM Unit := do
  match m with
  | .psatz =>
      let goal ← getMainGoal
      goal.withContext do
        let target ← instantiateMVars (← goal.getType)
        let hyps ← match hints with | some hs => pure hs | none => pure (← contextHyps).1
        let proof ← Hex.VirtualSubst.Tactic.provePsatz stx target hyps
        unless ← isDefEq (← inferType proof) target do
          throwError "psatz: assembled proof has the wrong type (implementation failure)"
        goal.assign proof
      replaceMainGoal []
  | .rcf =>
      let goal ← getMainGoal
      goal.withContext do
        let target ← instantiateMVars (← goal.getType)
        -- A false verdict without the hypotheses is final only if there were none.
        let falsity (msg : String) (e : Exception) : MetaM Expr := do
          let dropped ← Hex.RealFormula.Reify.dropAll m!"the univariate method reads only the goal"
          let some undecided ← Hex.RealFormula.Reify.undecided? "rcf"
            m!"{String.ofList (msg.toList.drop "rcf: ".length)}" dropped
            | throw e
          throwError undecided
        let verdict (x : MetaM Expr) : MetaM Expr :=
          tryCatch x fun e => do
            let msg ← (← addMessageContext e.toMessageData).toString
            unless univariateFalse.any (msg.startsWith ·) do throw e
            falsity msg e
        -- A closed goal, under a dummy quantifier: the univariate method needs one.
        let closed (t : Expr) : MetaM Expr := do
          let proof ← Hex.RCF.proveGoal (.forallE `_x (mkConst ``Real) t .default)
          return mkApp proof (← mkNumeral (mkConst ``Real) 0)
        let s ← shape target
        if cfg.purify && s.binders == 0 && s.params == 0 then
          -- Separated by a rational, each side is a single coordinate.
          if cfg.separate then
            if let some proof ← Separate.prove? closed target then return ← goal.assign proof
            if let some fact ← Separate.refute? closed target then
              let msg := s!"rcf: the closed comparison is false: it proves {← ppExpr fact}"
              discard <| falsity msg (.error (← getRef) msg)
          -- A separation that ran out of heartbeats leaves the comparison a fresh allowance.
          let direct := verdict (closed target)
          goal.assign (← if cfg.separate then withCurrHeartbeats direct else direct)
        else goal.assign (← verdict (Hex.RCF.proveGoal target))
      replaceMainGoal []
  | .virtualSubst =>
      match hints with
      | some hs => runVirtualSubst stx hs
      | none =>
          let (hyps, dropped) ← contextHyps
          if hyps.isEmpty then return ← runVirtualSubst stx #[] dropped
          let saved ← saveState
          tryCatchRuntimeEx (runVirtualSubst stx hyps dropped) fun e => do
            if e.isInterrupt then throw e
            saved.restore (restoreInfo := true)
            tryCatchRuntimeEx (withCurrHeartbeats (runVirtualSubst stx #[])) fun e' => do
              if e'.isInterrupt then throw e'
              saved.restore (restoreInfo := true)
              throw e
  | .nra =>
      let budget : Hex.Coverings.Budget :=
        if pinned then { cells := cfg.cells } else { cells := cfg.cells, detSize := dispatchDetSize }
      Hex.Coverings.Tactic.nra (← getMainGoal) budget
      replaceMainGoal []
  | .cad => Hex.CAD.Tactic.evalCad stx
  | .auto => throwError "rcf: internal error: `auto` is not a method"

/-- Run `m` with a fresh heartbeat budget, rolling back and returning its error if it fails,
including a runtime error such as heartbeat exhaustion. Interrupts propagate. -/
def attempt (m : Method) (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) :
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

/-- How the methods' checked false verdicts begin. -/
def falseVerdicts : List String :=
  ["rcf: the existential sentence is false", "rcf: the universal sentence is false",
    "rcf: the closed comparison is false", "virtual_subst: the closed computation is false", "nra: the goal is false",
    "cad: the goal is false", "cad: the stated answer disagrees with the elimination"]

/-- Whether the local context has a propositional hypothesis, including a local definition or an
implementation detail. -/
def hasPropHyp : TacticM Bool := withMainContext do
  for d in ← getLCtx do
    if d.isAuxDecl then continue
    if ← isProp d.type then return true
  return false

/-- Try the polynomial methods on the purified main goal (`Purify.purify`). Returns `none` when
one proved it, and otherwise the report lines of the attempts, none when nothing was purified. A
failure on the purified goal never decides the original goal: the purified goal can generalize
opaque terms, and the methods may drop hypotheses, so a false verdict there is reported as
undecided. Hints are purified with the goal, and `virtual_subst` receives them together with the
constraints. -/
def purified (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) :
    TacticM (Option (Array MessageData)) := do
  let saved ← saveState
  let some r ← Purify.purify (← getMainGoal) hints | return some #[]
  replaceMainGoal [r.goal]
  let hints := r.hints.map (· ++ r.hyps.map Expr.fvar)
  let lines ← r.goal.withContext do
    let s ← shape (← r.goal.getType)
    let head := s!"purified: {", ".intercalate (r.entries.toList.map (·.shown))}\
      {if r.exact then "" else " (opaque terms generalized)"}"
    trace[rcf.dispatch] head
    let mut lines := #[m!"{head}"]
    for m in [Method.virtualSubst, .nra, .cad] do
      unless cfg.methods.contains m do continue
      if let some why := notApplicable s false m then
        trace[rcf.dispatch] "{m.name} after purification: not applicable: {why}"
        lines := lines.push m!"{m.name} after purification: not applicable: {why}"
        continue
      match ← attempt m cfg stx hints with
      | none => return none
      | some e =>
          let msg ← (← addMessageContext e.toMessageData).toString
          lines := lines.push <| if falseVerdicts.any (fun v => msg.startsWith v) then
            m!"{m.name} after purification: could not decide: the formula it read from the \
              purified goal is false, which does not decide the goal"
          else m!"{m.name} after purification: failed: {msg}"
    return some lines
  if lines.isSome then saved.restore (restoreInfo := true)
  return lines

/-- The front-end: run the pinned method, or try the applicable allowed methods in order.

A method's false verdict decides the goal under the hypotheses that method used, and the methods
use different hypotheses. Dispatch therefore stops at a false verdict only when there are no
hints and the local context has no propositional hypothesis, so that every method decides the
same sentence. -/
def dispatch (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) : TacticM Unit := do
  if cfg.method != .auto then
    trace[rcf.dispatch] "{cfg.method.name}: pinned"
    return ← run cfg.method cfg stx hints (pinned := true)
  let s ← withMainContext do shape (← getMainTarget)
  let atom := match s.atom with | some e => m!"{e}" | none => m!"none"
  trace[rcf.dispatch] "shape: block {s.block}, nested {s.nested}, {s.binders} binder(s), \
    {s.params} parameter(s), non-polynomial term {atom}"
  let decisive := hints.isNone && !(← hasPropHyp)
  let mut report : Array MessageData := #[]
  for m in order do
    unless cfg.methods.contains m do
      report := report.push m!"{m.name}: not allowed by `methods`"
      continue
    if let some why := notApplicable s cfg.purify m then
      trace[rcf.dispatch] "{m.name}: not applicable: {why}"
      report := report.push m!"{m.name}: not applicable: {why}"
      continue
    match ← attempt m cfg stx hints with
    | none => return
    | some e =>
        let msg ← (← addMessageContext e.toMessageData).toString
        let note :=
          if m == .nra && msg.startsWith "nra: failed: projection determinant budget exhausted" then
            m!" (dispatch limits `nra` to determinant size {dispatchDetSize}; \
              `(method := .nra)` runs it with the default determinant size)" else m!""
        report := report.push m!"{m.name}: failed: {msg}{note}"
        if decisive && falseVerdicts.any (fun v => msg.startsWith v) then
          throwError "rcf: the goal is false, so no other method was tried.\n\
            {MessageData.joinSep report.toList "\n"}"
  if cfg.purify then
    -- A fresh heartbeat budget, as for each attempt: the methods above may have used the
    -- tactic's whole budget before timing out.
    match ← withCurrHeartbeats (purified cfg stx hints) with
    | none => return
    | some lines => report := report ++ lines
  throwError "rcf: no method proved the goal.\n{MessageData.joinSep report.toList "\n"}"

/-- Prove a real-arithmetic goal with the cheapest decision procedure that applies: the
univariate `rcf`, `psatz`, `virtual_subst`, `nra` or `cad`, falling through to the next when one
fails. `(method := .cad)` runs one method only; `(methods := [.nra, .cad])` restricts the methods
tried; `(cells := n)` sets the cells budget of `nra`; `[h₁, …]` lists the hypotheses for
`psatz` and `virtual_subst`, which otherwise receive those that `nra` and `cad` use.
`set_option trace.rcf.dispatch true` shows the methods tried and their times.

This syntax has higher priority than the univariate `rcf` of `HexRCF`, so it takes over every
`rcf` parsed where this module is imported. Syntax quoted as `(tactic| rcf)` by a module that
does not import it keeps the univariate tactic. -/
syntax (name := rcf) (priority := high) "rcf" optConfig (" [" term,* "]")? : tactic

@[tactic rcf] def evalRcf : Tactic := fun stx => withMainContext do
  let cfg ← elabConfig stx[1]
  let hints ← if stx[2].isNone then pure none else
    some <$> stx[2][1].getSepArgs.mapM fun t => elabTerm t none
  dispatch cfg stx hints

end Hex.RealTactic
