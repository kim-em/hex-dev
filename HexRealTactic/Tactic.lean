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
public import HexRealTactic.Elapsed
public import HexRealTactic.Purify
public import HexRealTactic.Denominators
public import HexRealTactic.Separate
public import HexRealTactic.Gauss
public import HexRealTactic.Transfer
public import HexRealTactic.Refute
public import HexRealTactic.ExistsUnique

/-!
# One real-arithmetic tactic

Importing this module makes `rcf` the single front-end for the real-arithmetic decision
procedures of Hex. It reads the shape of the goal, keeps the methods that can apply, and tries
them in order until one closes the goal:

* `rcf`: one quantified real variable and no real parameters, with the closed real coefficients
  that the `@[rcf_handler]` handlers in the environment read: those of the library
  `HexRealCoefficients` read `Real.sqrt 2` and registered constants such as `Real.pi`;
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

/-- `set_option trace.rcf.limits true` shows whether each stage of dispatch runs under a
heartbeat limit. -/
initialize registerTraceClass `rcf.limits

/-- Trace whether `stage` runs under a heartbeat limit. -/
def traceLimit (stage : String) : CoreM Unit := do
  let limited := (← readThe Core.Context).maxHeartbeats != 0
  trace[rcf.limits] "{stage}: {if limited then "limited" else "unlimited"}"

/-- A decision procedure the front-end can dispatch to. `auto` lets the front-end choose. -/
inductive Method where
  | auto
  | rcf
  | psatz
  | virtualSubst
  | nra
  | cad
  deriving DecidableEq, Repr, Inhabited

attribute [nolint docBlameThm] Method.ofNat_ctorIdx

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
  /-- When no method proves the goal, purify its non-polynomial terms and try the polynomial
  methods again; and try the univariate method on a closed goal under a dummy quantifier. -/
  purify : Bool := true
  /-- Separate a closed comparison by a rational before giving it to the univariate method
  (`Separate.prove?`). -/
  separate : Bool := true
  /-- When no method proves the goal, clear the denominators whose sign the context gives
  (`Denominators.clear`) and try the methods on the cleared goal, before purification. -/
  denominators : Bool := true

/-- The elaborator of `rcf`'s options. -/
declare_config_elab elabConfig Config

/-! ## The shape of a goal -/

/-- What the dispatcher reads off a goal. -/
structure Shape where
  /-- Kinds of the leading block of real quantifiers, `true` for `∀`. Propositional antecedents
  between them do not end the block. -/
  block : Array Bool := #[]
  /-- A real quantifier occurs outside the leading block. -/
  nested : Bool := false
  /-- The leading block has a negated `∃`, which `nra` reads as the `∀` of the negated body. -/
  negated : Bool := false
  /-- Real quantifiers in the goal. -/
  binders : Nat := 0
  /-- Real variables of the local context that occur in the goal. -/
  params : Nat := 0
  /-- A hypothesis `t = c` or `c = t` with `c` closed, through which the univariate method may
  read a variable or local definition `t` as the coefficient `c`. -/
  aliased : Bool := false
  /-- A real term that is not a polynomial in the variables, such as `Real.pi` or `Real.sqrt x`. -/
  atom : Option Expr := none

/-- Heads of real terms that the polynomial reifier does not read: only the univariate method
handles them, through its coefficient handlers. -/
def opaqueHeads : List Name :=
  [``Real.pi, ``Real.sqrt, ``NNReal.sqrt, ``Real.exp, ``Real.log, ``Real.sin, ``Real.cos,
    ``Real.tan, ``Real.arctan, ``Real.rpow]

/-- `ℝ`, up to definitional unfolding of a closed type, as the methods' reifiers check it. A
type that mentions an enclosing binder is not read as `ℝ`. -/
def isReal (ty : Expr) : MetaM Bool := do
  if ty.isConstOf ``Real then return true
  if ty.hasLooseBVars || ty.hasMVar then return false
  withNewMCtxDepth <| isDefEq ty (mkConst ``Real)

/-- The arity of an arithmetic operation on real terms and the positions of its real operands,
which the shape pass searches for non-polynomial terms: the reifier's polynomial operations and
the operations that purification interprets. -/
def operands : List (Name × Nat × List Nat) :=
  [(``HAdd.hAdd, 6, [4, 5]), (``HSub.hSub, 6, [4, 5]), (``HMul.hMul, 6, [4, 5]),
    (``HDiv.hDiv, 6, [4, 5]), (``HPow.hPow, 6, [4]), (``Neg.neg, 3, [2]), (``Inv.inv, 3, [2]),
    (``abs, 4, [3]), (``Max.max, 4, [2, 3]), (``Min.min, 4, [2, 3])]

/-- What a scan of a subterm finds: its real quantifiers, counted in its unshared tree, and its
first non-polynomial real term. -/
structure Scan where
  /-- Real quantifiers. -/
  binders : Nat := 0
  /-- The first non-polynomial real term. -/
  atom : Option Expr := none

/-- Quantifier counts saturate here, so that a count costs constant space. -/
def maxBinders : Nat := 2 ^ 32

/-- One more real quantifier. -/
def Scan.bind (a : Scan) : Scan := { a with binders := min maxBinders (a.binders + 1) }

/-- Combine the scans of two subterms. -/
def Scan.add (a b : Scan) : Scan :=
  { binders := min maxBinders (a.binders + b.binders), atom := a.atom.or b.atom }

/-- The scans of the subterms read so far, terms and propositions apart, and the free
variables met as operands. -/
structure ScanCache where
  /-- The result of `termAtom` on each real term read: the first head in `opaqueHeads` or power
  with a real exponent on the operand paths it visits, or `none`. -/
  terms : Std.HashMap Sym.ExprPtr (Option Expr) := {}
  /-- The scan of each proposition read. -/
  props : Std.HashMap Sym.ExprPtr Scan := {}
  /-- The free variables met as operands or in a non-polynomial term. -/
  vars : Std.HashSet FVarId := {}
  /-- The subterms of non-polynomial terms whose free variables are recorded. -/
  visited : Std.HashSet Sym.ExprPtr := {}
  /-- Whether each type read is `ℝ`. -/
  reals : Std.HashMap Sym.ExprPtr Bool := {}

/-- A scan that remembers the subterms it has read. -/
abbrev ScanM := StateRefT ScanCache MetaM

/-- `isReal`, remembered for each type read and read through metadata one node at a time, so a
shared chain of metadata is read once. -/
partial def realType (ty : Expr) : ScanM Bool := do
  if let some b := (← get).reals[(⟨ty⟩ : Sym.ExprPtr)]? then return b
  let b ← if let .mdata _ t := ty then realType t else isReal ty
  modify fun c => { c with reals := c.reals.insert ⟨ty⟩ b }
  return b

/-- A non-polynomial real term: a head in `opaqueHeads`, or a power with a real exponent. -/
def isOpaque (e : Expr) : ScanM Bool := do
  match Purify.head? e with
  | some (n, args) =>
      if opaqueHeads.contains n then return true
      if n == ``HPow.hPow && args.size == 6 then realType args[1]! else return false
  | none => return false

/-- A real existential `∃ x : ℝ, p x`, with its body under the bound variable. -/
def realExists? (e : Expr) : ScanM (Option Expr) := do
  match Purify.head? e with
  | some (``Exists, #[ty, .lam _ _ body _]) => return if ← realType ty then some body else none
  | _ => return none

/-- Record every free variable of `e`. Each distinct subterm is read once. -/
partial def recordVars (e : Expr) : ScanM Unit := do
  unless e.hasFVar do return
  if (← get).visited.contains ⟨e⟩ then return
  modify fun c => { c with visited := c.visited.insert ⟨e⟩ }
  Core.checkSystem "rcf"
  match e with
  | .fvar x => modify fun c => { c with vars := c.vars.insert x }
  | .app f a => recordVars f; recordVars a
  | .lam _ d b _ | .forallE _ d b _ => recordVars d; recordVars b
  | .letE _ t v b _ => recordVars t; recordVars v; recordVars b
  | .mdata _ b | .proj _ _ b => recordVars b
  | _ => pure ()

/-- The first non-polynomial real term in the arithmetic of the real term `e`, read through the
operations in `operands`, recording the free variables met as operands and every free variable
of a non-polynomial term. Each distinct subterm is read once. -/
partial def termAtom (e : Expr) : ScanM (Option Expr) := do
  if let some r := (← get).terms[(⟨e⟩ : Sym.ExprPtr)]? then return r
  Core.checkSystem "rcf"
  let r ← do
    if let .mdata _ b := e then termAtom b
    else if let .fvar x := e then
      modify fun c => { c with vars := c.vars.insert x }
      pure none
    else if ← isOpaque e then
      recordVars e
      pure (some e)
    else
      match Purify.head? e with
      | some (n, args) =>
          match operands.find? (·.1 == n) with
          | some (_, arity, positions) =>
              if args.size != arity then pure none
              else positions.foldlM (fun r i => return r.or (← termAtom args[i]!)) none
          | none => pure none
      | none => pure none
  modify fun c => { c with terms := c.terms.insert ⟨e⟩ r }
  return r

/-- Scan the proposition `p` as the reifiers read it: through the connectives, implications, the
real quantifiers and the real comparisons. A binder whose domain is not `ℝ` is read as an
implication. Each distinct subterm is read once, and no type is inferred, so a goal built with
sharing is read with one visit per distinct subterm; checking a type against `ℝ` is a Lean
`isDefEq`, whose cost is its own. -/
partial def propScan (p : Expr) : ScanM Scan := do
  if let some r := (← get).props[(⟨p⟩ : Sym.ExprPtr)]? then return r
  Core.checkSystem "rcf"
  let atom (es : List Expr) : ScanM Scan := do
    return { atom := ← es.foldlM (fun r e => return r.or (← termAtom e)) none }
  let r ← match p with
    | .mdata _ b => propScan b
    | .forallE _ d b _ => do
        let body ← propScan b
        if ← realType d then pure body.bind
        else pure ((← propScan d).add body)
    | .letE _ _ _ b _ => propScan b
    | _ =>
        match (Purify.head? p).getD (.anonymous, #[]) with
        | (``Exists, #[ty, .lam _ _ body _]) => do
            let r ← propScan body
            pure (if ← realType ty then r.bind else r)
        | (``Not, #[a]) => propScan a
        | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) => do
            pure ((← propScan a).add (← propScan b))
        | (``Eq, #[ty, a, b]) | (``Ne, #[ty, a, b])
        | (``LT.lt, #[ty, _, a, b]) | (``LE.le, #[ty, _, a, b])
        | (``GT.gt, #[ty, _, a, b]) | (``GE.ge, #[ty, _, a, b]) => do
            if ← realType ty then atom [a, b] else pure {}
        | _ => pure {}
  modify fun c => { c with props := c.props.insert ⟨p⟩ r }
  return r

/-- Scan `e`, every real quantifier of which lies outside the leading block. -/
def scanRest (e : Expr) : StateT Shape ScanM Unit := do
  let r ← propScan e
  let nested := r.binders != 0
  modify fun s =>
    { s with binders := min maxBinders (s.binders + r.binders), nested := s.nested || nested,
             atom := s.atom.or r.atom }

/-- Read the leading block of real quantifiers of `e`, then the rest. A binder whose domain is
not `ℝ`, such as an antecedent `x > 0 →`, does not end the block. -/
partial def scanBlock (e : Expr) : StateT Shape ScanM Unit := do
  Core.checkSystem "rcf"
  match e with
  | .mdata _ b => scanBlock b
  | .forallE _ d b _ =>
      if ← realType d then
        modify fun s =>
          { s with block := s.block.push true, binders := min maxBinders (s.binders + 1) }
      else scanRest d
      scanBlock b
  | _ =>
      match ← realExists? e with
      | some body =>
          modify fun s =>
            { s with block := s.block.push false, binders := min maxBinders (s.binders + 1) }
          scanBlock body
      | none =>
          match Purify.head? e with
          | some (``Not, #[a]) =>
              match ← realExists? a.consumeMData with
              | some body =>
                  modify fun s =>
                    { s with block := s.block.push true, negated := true,
                             binders := min maxBinders (s.binders + 1) }
                  scanBlock (mkNot body)
              | none => scanRest e
          | _ => scanRest e

/-- The local that the hypothesis type `ty` equates with a closed real value, if `ty` is `y = c`
or `c = y`: a coefficient alias the univariate method may read `y` through. The metadata around
the equation and its sides is removed without a memo, so hypotheses whose sides share a long
metadata chain each read it (#11771). -/
def alias? (ty : Expr) : MetaM (Option FVarId) := do
  let closed (e : Expr) := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
  let some (t, a, b) := ty.consumeMData.eq? | return none
  let a := a.consumeMData
  let b := b.consumeMData
  let y? := if a.isFVar && closed b then some a.fvarId!
    else if b.isFVar && closed a then some b.fvarId! else none
  let some y := y? | return none
  return if ← isReal t then some y else none

/-- The hypotheses the univariate method reads as coefficient aliases of the variables of
`target`: for each local `y` that the shape scan finds in a real term of `target`, not in a binder
type or a proof, the first hypothesis `y = c` or `c = y` over a type defeq to `ℝ`
with `c` closed. This is the candidate rule of `Hex.RCF.Reify.closeCoefficient?`, which
substitutes that hypothesis after checking it: the equation is read without unfolding or removing
metadata, and `y` is compared structurally. The variables here are those of the shape scan, and
no substitution is checked. One pass over the local context finds every alias. -/
def usedAliases (target : Expr) : MetaM (Array FVarId) := withNewMCtxDepth do
  let real := mkConst ``Real
  let closed (e : Expr) := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
  let ((), cache) ← ((scanBlock target).run' {}).run {}
  let mut vars : Std.HashSet FVarId := {}
  for id in cache.vars.toArray do
    if ← isDefEq (← inferType (mkFVar id)) real then vars := vars.insert id
  let mut used := #[]
  for d in ← getLCtx do
    if vars.isEmpty then break
    let some (ty, lhs, rhs) := d.type.eq? | continue
    let y? := if lhs.isFVar && vars.contains lhs.fvarId! then
        if closed rhs then some lhs.fvarId! else none
      else if rhs.isFVar && vars.contains rhs.fvarId! && closed lhs then some rhs.fvarId!
      else none
    let some y := y? | continue
    unless ← isDefEq ty real do continue
    used := used.push d.fvarId
    vars := vars.erase y
  return used

/-- The shape of `target` in the current local context. Local definitions are unfolded first,
as the methods do. -/
def shape (target : Expr) : MetaM Shape := do
  traceLimit "shape scan"
  let target ← Hex.RealFormula.Reify.unfoldLets (← instantiateMVars target)
  let (((), s), cache) ← ((scanBlock target).run {}).run {}
  let mut aliased := false
  let mut params := 0
  for d in ← getLCtx do
    if (← alias? d.type).isSome then aliased := true
    if d.isImplementationDetail || d.isLet || (← isProp d.type) then continue
    if (← isReal d.type) && cache.vars.contains d.fvarId then params := params + 1
  return { s with params, aliased }

/-- A non-polynomial term as the report names it: whole when it is closed, and by its head when
it mentions a bound variable of the goal. -/
def shownAtom (e : Expr) : MessageData :=
  if e.hasLooseBVars then m!"{e.getAppFn}" else m!"{e}"

/-- Why `m` cannot prove a goal of shape `s`, if it cannot. With `closed`, the univariate method
accepts a goal without real quantifiers, which it proves under a dummy quantifier, when the goal
has no real variables or a hypothesis may let it read them as coefficients. -/
def notApplicable (s : Shape) (closed : Bool := false) : Method → Option MessageData
  | .rcf =>
      if closed && s.binders == 0 && (s.params == 0 || s.aliased) then none
      else if s.binders != 1 then
        some m!"it needs exactly one quantified real variable, and the goal has {s.binders}"
      else if s.nested || s.negated then some m!"the quantifier is not at the head of the goal"
      else if s.params != 0 && !s.aliased then
        some m!"the goal mentions {s.params} real variable(s) of the local context"
      else none
  | .nra =>
      if let some e := s.atom then
        some m!"the goal is not polynomial: it contains {shownAtom e}"
      else if s.nested || (s.block.any id && s.block.any (!·)) then
        some m!"it needs one block of quantifiers that are all `∀` or all `∃`"
      else if s.block.any (!·) && s.params != 0 then
        some m!"an existential goal may not mention real variables of the local context"
      else none
  | .psatz =>
      if let some e := s.atom then
        some m!"the goal is not polynomial: it contains {shownAtom e}"
      else if s.nested || s.negated || s.block.any (!·) then
        some m!"it needs one block of `∀` quantifiers"
      else none
  | .virtualSubst | .cad =>
      if let some e := s.atom then
        some m!"the goal is not polynomial: it contains {shownAtom e}"
      else none
  | .auto => some m!"internal error: `auto` is not a method"

/-! ## Running a method -/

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
    let some proof ← Hex.RealFormula.Reify.statedAs? proof target
      | throwError "virtual_subst: assembled proof has the wrong type (implementation failure)"
    goal.assign proof
  replaceMainGoal []

/-- How the univariate method's false verdicts begin. -/
def univariateFalse : List String :=
  ["rcf: the existential sentence is false", "rcf: the universal sentence is false",
    "rcf: real-coefficient statement is false", "rcf: the prepared finite sentence is false"]

/-- The heartbeats, in Core's units, that an `rcf` call under the limit `limit` keeps back from
its stages: a fiftieth of the limit, for its report and for the elaborator's steps after it. -/
def reserve (limit : Nat) : Nat := limit / 50

/-- The heartbeats, in Core's units, left of the current limit after `reserve`, or `none` under
`maxHeartbeats 0`. -/
def left? : CoreM (Option Nat) := do
  let ctx ← readThe Core.Context
  if ctx.maxHeartbeats == 0 then return none
  let used := (← IO.getNumHeartbeats) - ctx.initHeartbeats
  return some (ctx.maxHeartbeats - used - reserve ctx.maxHeartbeats)

/-- Whether the current limit is spent: less than a thousandth of it is left after `reserve`. -/
def spent : CoreM Bool := do
  let limit := (← readThe Core.Context).maxHeartbeats
  return match ← left? with
    | some n => n * 1000 < limit
    | none => false

/-- The heartbeats a conjunct of a split goal starts with (`splitDispatch`), or `none` if it may
not start. Under a nonzero limit, it starts with what is left after `reserve` (`left?`) when that
is at least the kernel's unit of `1000`, so that the conjunct's kernel option (`conjunctBudget`)
is nonzero, and the limit is not `spent` by the same reading. Under `maxHeartbeats 0` it always
starts, with `0`. -/
def startable? : CoreM (Option Nat) := do
  let limit := (← readThe Core.Context).maxHeartbeats
  return match ← left? with
    | some n => if n ≥ 1000 && n * 1000 ≥ limit then some n else none
    | none => some 0

/-- The row of a method that a spent limit kept from running. -/
def spentText : String := "not tried: this call's maxHeartbeats was spent before it"

/-- Lower the thread's heartbeat counter to the point where the current limit, less `reserve`, is
used up, if it is past that point, but never below `floor`; nothing under `maxHeartbeats 0`.
The kernel stops a check of an auxiliary declaration by its own count of steps, the
`maxHeartbeats` option, but its allocations count on the thread's counter, so a replay that a
method runs in the elaborator's thread can take that counter past the limit before the kernel
stops (`virtual_subst`'s replays do so by several times the limit). Past the limit, the
caller's next step after the call would fail with a bare heartbeat timeout, such as Lean's
`admitGoal` after logging the report, and the report would be lost. The counter is never set
below `floor`, its value when the settled work began, so no heartbeats spent before it are
refunded, and the limit itself is unchanged. -/
def settle (floor : Nat) : CoreM Unit := do
  let ctx ← readThe Core.Context
  if ctx.maxHeartbeats == 0 then return
  let target := max floor (ctx.initHeartbeats + ctx.maxHeartbeats - reserve ctx.maxHeartbeats)
  let now ← IO.getNumHeartbeats
  if now > target then
    trace[rcf.limits] "settled: allocations between heartbeat checks, such as a kernel \
      replay's, took the counter past the limit less the reserve; lowered it by \
      {now - target} heartbeats"
    IO.setNumHeartbeats target

/-- Run `x`, then `settle` the counter against the current limit, whether `x` succeeded or
failed, never below its value before `x`. An interrupt propagates without settling. -/
def settled {α : Type} (x : TacticM α) : TacticM α := do
  let floor ← IO.getNumHeartbeats
  let a ← tryCatchRuntimeEx x fun e => do settle floor; throw e
  settle floor
  return a

/-- Run `x`, a stage of one `rcf` call, on a fresh counter limited to what is left of the
current limit after `reserve`, so that the stages together stay within the caller's
`maxHeartbeats` and the call's report survives. If the limit is `spent`, `x` does not run, and
the stage fails with heartbeat exhaustion. The `maxHeartbeats` option, which the kernel reads
for each check of an auxiliary declaration, is kept: such a check can run outside the stage,
where a lowered limit would fail it uncaught. A kernel check that overran the limit leaves it
exactly spent (`settled`), so later stages do not run and the reserve is kept. Under
`maxHeartbeats 0` the counter is fresh and unlimited, and `bounded` decides the stage's
allowance. -/
def capped {α : Type} (x : TacticM α) : TacticM α := do
  match ← left? with
  | some n =>
      if ← spent then
        Core.throwMaxHeartbeat `rcf `maxHeartbeats (← readThe Core.Context).maxHeartbeats
      settled <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := n }) (withCurrHeartbeats x)
  | none => withCurrHeartbeats x

/-- Run `x`, work of an `rcf` call outside its methods' attempts such as a scan of the goal's
shape, within what is left of the caller's limit after `reserve` (`capped`). Heartbeat
exhaustion there becomes the call's report, which names `what`. Under `maxHeartbeats 0`, `x`
runs unchanged. Interrupts propagate. -/
def preamble {α : Type} (what : String) (x : TacticM α) : TacticM α := do
  let limit := (← readThe Core.Context).maxHeartbeats
  if limit == 0 then return ← x
  tryCatchRuntimeEx (capped x) fun e => do
    unless e.isMaxHeartbeat do throw e
    throwError "rcf: no method proved the goal; {what} ran out of heartbeats at maxHeartbeats \
      {limit / 1000}, before any method was tried."

/-- Run `x` with a fresh, finite heartbeat allowance when `maxHeartbeats` is `0`
(`Hex.Reflect.effectiveMaxHeartbeats`), for a stage that another stage follows; otherwise run
it unchanged. Both the elaborator's limit and the `maxHeartbeats` option, which the kernel
reads, are set. Under `0` only the last stage runs without a limit, so that no stage keeps a
later one from running, and the tactic still never gives up for lack of heartbeats. -/
def bounded {m : Type → Type} {α : Type} [Monad m] [MonadControlT CoreM m]
    [MonadReaderOf Core.Context m] [MonadWithReaderOf Core.Context m] [MonadWithOptions m]
    (x : m α) : m α := do
  if (← readThe Core.Context).maxHeartbeats != 0 then return ← x
  withOptions (maxHeartbeats.set · Hex.Reflect.defaultMaxHeartbeats) <|
    withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats := Hex.Reflect.effectiveMaxHeartbeats 0 }) <|
      withCurrHeartbeats x

/-- Run `x` unchanged as the final stage, or the purification before it, keeping the caller's
limit (unlimited only under `maxHeartbeats 0`); otherwise `bounded`. -/
def allowance {α : Type} (final : Bool) (x : TacticM α) : TacticM α :=
  if final then x else bounded x

/-- Run `first`, and if it fails, `retry` from the same state, with what is left of the call's
heartbeat budget (`capped`), finite even under `maxHeartbeats 0` (`bounded`). `first` keeps the
attempt's limit, so in the final or pinned attempt under `maxHeartbeats 0` it runs without one:
it is the complete run, and `retry` a heuristic that only a failure of `first` reaches. The
error reported is that of `first`, unless `retry` ran out of heartbeats under a nonzero
`maxHeartbeats`: then the report counts the attempt as one that ran out, so that raising the
limit is suggested (#12263). When the limit is `spent` before `retry`, it does not run, and the
error is that of `first`. Under `maxHeartbeats 0` it is that of `first` too, the complete run:
`retry` ran out of a fixed allowance that no option raises. Interrupts propagate. -/
def retryBounded {α : Type} (first retry : TacticM α) : TacticM α := do
  let saved ← saveState
  tryCatchRuntimeEx first fun e => do
    if e.isInterrupt then throw e
    saved.restore (restoreInfo := true)
    let limited := (← readThe Core.Context).maxHeartbeats != 0
    -- `capped` fails without running `retry` once the limit is spent; that is not its timeout.
    let started ← IO.mkRef false
    tryCatchRuntimeEx (capped (bounded do started.set true; retry)) fun e' => do
      if e'.isInterrupt then throw e'
      saved.restore (restoreInfo := true)
      throw <| if limited && (← started.get) && (← Gauss.isTimeout e') then e' else e

/-- Run `m` on the main goal as it is. Without hints, `virtual_subst` receives the hypotheses that
`nra` and `cad` use, and if it fails with them it runs again with none, since a hypothesis can
raise the degree of a goal it does not need (`retryBounded`). The error reported is that of the
first run, or the rerun's heartbeat timeout under a nonzero limit. -/
def runMethod (m : Method) (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) :
    TacticM Unit := do
  match m with
  | .psatz =>
      let goal ← getMainGoal
      goal.withContext do
        let target ← instantiateMVars (← goal.getType)
        let hyps ← match hints with | some hs => pure hs | none => pure (← contextHyps).1
        let proof ← Hex.VirtualSubst.Tactic.provePsatz stx target hyps
        let some proof ← Hex.RealFormula.Reify.statedAs? proof target
          | throwError "psatz: assembled proof has the wrong type (implementation failure)"
        goal.assign proof
      replaceMainGoal []
  | .rcf =>
      let goal ← getMainGoal
      goal.withContext do
        -- The goal's own `let`s are unfolded; local definitions of the context are kept, so that
        -- the method's coefficient aliases still see them.
        let target ← Hex.RealFormula.Reify.elimLets (← instantiateMVars (← goal.getType))
        -- A false verdict without the hypotheses is final only if there were none. A coefficient
        -- alias of a variable of the goal is not reported unused, since the method may read it.
        let falsity (msg : String) (e : Exception) (aliases := true) : MetaM Expr := do
          let aliases ← if aliases then usedAliases target else pure #[]
          let dropped ← Hex.RealFormula.Reify.dropAll
            m!"the univariate method reads only the goal and one coefficient alias of each of its \
              variables" aliases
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
        -- The scan precedes both proofs below, so it runs at the attempt's limit.
        let s ← shape target
        if cfg.purify && s.binders == 0 && (s.params == 0 || s.aliased) then
          -- Separated by a rational, each side is a single coordinate.
          if cfg.separate then
            if let some proof ← bounded (Separate.prove? closed target) then
              return ← goal.assign proof
            if let some fact ← bounded (Separate.refute? closed target) then
              let msg := s!"rcf: the closed comparison is false: it proves {← ppExpr fact}"
              -- The separated comparison is closed, so it read no alias.
              discard <| falsity msg (.error (← getRef) msg) (aliases := false)
          -- The comparison runs with what the separation left of the attempt's budget.
          let direct := verdict (closed target)
          goal.assign (← if cfg.separate then capped direct else direct)
        else goal.assign (← verdict (Hex.RCF.proveGoal target))
      replaceMainGoal []
  | .virtualSubst =>
      match hints with
      | some hs => runVirtualSubst stx hs
      | none =>
          let (hyps, dropped) ← contextHyps
          if hyps.isEmpty then return ← runVirtualSubst stx #[] dropped
          retryBounded (runVirtualSubst stx hyps dropped) (runVirtualSubst stx #[])
  | .nra =>
      Hex.Coverings.Tactic.nra (← getMainGoal)
      replaceMainGoal []
  | .cad => Hex.CAD.Tactic.run
  | .auto => throwError "rcf: internal error: `auto` is not a method"

/-- The first line of the error of a branch of a split goal, `failedRow` reads it back. -/
def branchHeader (conds : String) (i n : Nat) : String :=
  s!"branch {conds} ({i} of {n} {branchEnd}:"
where branchEnd := "branches proved before it)"

/-- Substitute the main goal's linear equations (`Gauss.substitute`) and run `m` on it, unless
that closed it. When `virtual_subst` fails on a goal the substitution changed, short of running
out of heartbeats, it runs on the goal as it was, with what is left of the attempt's heartbeats:
a substitution can remove the equation it would pivot on, or raise the degree of a variable that
its retry without hypotheses could eliminate. -/
def runSubstituted (m : Method) (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) :
    TacticM Unit := do
  let saved ← saveState
  let before ← getMainGoal
  if ← Gauss.substitute then return
  if m != .virtualSubst || (← getMainGoal) == before then
    return ← runMethod m cfg stx hints
  tryCatchRuntimeEx (runMethod m cfg stx hints) fun e => do
    if e.isInterrupt || (← Gauss.isTimeout e) then throw e
    saved.restore (restoreInfo := true)
    tryCatchRuntimeEx (runMethod m cfg stx hints) fun e' => do
      if e'.isInterrupt || (← Gauss.isTimeout e') then throw e'
      saved.restore (restoreInfo := true)
      throw e

/-- Run `m` on the main goal (`runMethod`). Without hints, `virtual_subst`, `nra` and `cad` see
the goal with its linear equations substituted (`Gauss.substitute`): their cost grows quickly
with the number of variables. A goal with at most `Gauss.maxSplit` hypotheses that are
disjunctions of equations, as the defining constraints of purified `|e|`, `max`, `min`,
quotients and inverses, is first split into one goal per choice of sides (`Gauss.split`), each
substituted and proved by `m` in turn, on the attempt's heartbeats. The first branch that fails
fails the attempt, with an error that names its conditions. The other methods see the goal as
stated: `psatz` can use an equation as a multiplier, and the univariate method reads
coefficient aliases of the goal's variables. -/
def run (m : Method) (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) :
    TacticM Unit := do
  unless hints.isNone && (m == .virtualSubst || m == .nra || m == .cad) do
    return ← runMethod m cfg stx hints
  let hs ← Gauss.disjunctions
  if hs.isEmpty || hs.size > Gauss.maxSplit then
    if hs.size > Gauss.maxSplit then
      trace[rcf.dispatch] "{m.name}: {hs.size} disjunctions of equations, more than \
        {Gauss.maxSplit}, are not split"
    return ← runSubstituted m cfg stx hints
  let rest := (← getGoals).tail
  let bs ← Gauss.split hs.size
  let labels ← bs.mapM fun (g, conds) => g.withContext do
    return ", ".intercalate (← conds.toList.mapM fun c => return toString (← ppExpr c))
  for ((g, _), i) in bs.zipIdx do
    setGoals [g]
    tryCatchRuntimeEx (runSubstituted m cfg stx hints) fun e => do
      if e.isInterrupt then throw e
      let msg := m!"{branchHeader labels[i]! i bs.size}\n" ++ e.toMessageData
      -- A heartbeat stop keeps its tag, so that it is still recognized as one.
      throw <| .error (← getRef) <| match e with
        | .error _ (.tagged t _) => .tagged t msg
        | _ => msg
  setGoals rest

/-- Run `m` with what is left of the call's heartbeat budget (`capped`), rolling back and
returning its error and its time in milliseconds if it fails, including a runtime error such as
heartbeat exhaustion. Interrupts propagate. Unless `final`, the budget is finite even under
`maxHeartbeats 0` (`bounded`). -/
def attempt (m : Method) (cfg : Config) (stx : Syntax) (hints : Option (Array Expr))
    (final : Bool) : TacticM (Option (Exception × Float)) := do
  let saved ← saveState
  let body := do traceLimit m.name; run m cfg stx hints
  let (result, ms) ← Elapsed.timed <| tryCatchRuntimeEx
      (capped (allowance final body) *> pure none)
    fun e => do
      if e.isInterrupt then throw e
      saved.restore (restoreInfo := true)
      pure (some e)
  if let some e := result then
    trace[rcf.dispatch] "{m.name}: failed in {ms} ms: {e.toMessageData}"
    return some (e, ms)
  trace[rcf.dispatch] "{m.name}: proved in {ms} ms"
  return none

/-- How the methods' false verdicts begin, the univariate method's included. Whatever its
source, a false verdict decides the goal only once `Refute.check` has proved the goal's negation
(`dispatch`). -/
def falseVerdicts : List String :=
  univariateFalse ++
    ["rcf: the closed comparison is false", "virtual_subst: the closed computation is false",
      "nra: the goal is false", "cad: the goal is false",
      "cad: the stated answer disagrees with the elimination"]

/-- Whether the local context may constrain the goal's variables: it has a propositional
hypothesis, including a local definition or an implementation detail, or a local whose type
mentions another local, such as `h : PLift (0 < x)`. -/
def constrained : TacticM Bool := withMainContext do
  for d in ← getLCtx do
    if d.isAuxDecl then continue
    if (← isProp d.type) || (← instantiateMVars d.type).hasFVar then return true
  return false

/-- The methods tried again on a purified goal, in this order. `psatz` comes first: a purified
goal often needs only a product of two hypotheses, as `|e| * t * √5 < 1` times `0 < t`, which
its low rungs find faster than the other methods' certificates check. -/
def purifiedMethods : List Method := [.psatz, .virtualSubst, .nra, .cad]

/-- The methods of `purifiedMethods` that, when they fail on the purified goal, run once more
without the hypotheses that only constrain purified variables the target does not need
(`Purify.Result.unrelated`). Such a hypothesis brings the constraints of its variables, which
can enlarge a search without helping it. -/
def refocused : List Method := [.psatz]

/-! ## The report -/

/-- Show the time of each attempt that took a second or more in the report of a failed
`rcf`. -/
register_option rcf.times : Bool := {
  defValue := true
  descr := "show the time of each attempt that took a second or more in the report of `rcf` \
    when no method proves the goal"
}

/-- The name of a method in the report. The univariate method, run by `rcf` itself, is named
for what it does. -/
def Method.label : Method → String
  | .rcf => "univariate"
  | m => m.name

/-- The constructor that pins a method, as written in `rcf (method := …)`. -/
def Method.pin : Method → String
  | .auto => ".auto"
  | .rcf => ".rcf"
  | .psatz => ".psatz"
  | .virtualSubst => ".virtualSubst"
  | .nra => ".nra"
  | .cad => ".cad"

/-- How a failed attempt ended. -/
inductive Ending where
  /-- A false verdict. -/
  | falsified
  /-- Heartbeat exhaustion. -/
  | heartbeats
  /-- A limit that no option raises (an uninterruptible-evaluation guard). -/
  | fixedLimit
  /-- The goal compares values that are not real. -/
  | notReal
  /-- Any other failure. -/
  | other
  deriving BEq, Inhabited

/-- One line of the report: a method, what happened, and the time of the attempt. -/
structure Row where
  /-- The method or stage shown in the report: a `Method.label`, or `"purification"`. -/
  label : String
  /-- The diagnostic shown for the attempt, or the reason it was skipped. -/
  text : String
  /-- How the attempt ended. -/
  ending : Ending := .other
  /-- The time of the attempt in milliseconds, if measured. -/
  ms : Option Float := none
  /-- The text leaves out detail that the pinned method reports. -/
  shortened : Bool := false
  /-- The header of the branch of a split goal that failed (`branchHeader`), or empty. -/
  branch : String := ""
  deriving Inhabited

/-- The text after the first occurrence of `pre` in `s`, if any. -/
def after? (s pre : String) : Option String :=
  match s.splitOn pre with
  | _ :: rest@(_ :: _) => some (pre.intercalate rest)
  | _ => none

/-- `s` without the prefix `pre`, if it has it. -/
def dropPrefix (s pre : String) : String :=
  if s.startsWith pre then String.ofList (s.toList.drop pre.length) else s

/-- `s` up to the first occurrence of `pre`, and whether it occurs. -/
def before (s pre : String) : String × Bool :=
  match s.splitOn pre with
  | a :: _ :: _ => (a, true)
  | _ => (s, false)

/-- The text of a method's error after the method's name and the `failed: ` and
`real-formula: ` heads that its own error and the shared reifier's put before the reason. -/
def reason (m : Method) (msg : String) : String :=
  dropPrefix (dropPrefix (dropPrefix msg s!"{m.name}: ") "failed: ") "real-formula: "

/-- The comparison a non-real-comparison reason names, after its first line. -/
def notRealComparison? (text : String) : Option String :=
  if text.startsWith "comparisons must have real operands" ||
      text.startsWith "comparison operand is not real" then
    some ((after? text "\n").getD "").trimAscii.toString
  else none

/-- The row of a failed attempt of `m` with error `e`, whose message is `msg`. A heartbeat stop
names `limit`, the call's limit in Core's units, by default the current one. The method's name,
repeated at the head of its own message, is dropped. A false verdict is recognized first,
by how it begins, so that nothing it quotes changes its category. A heartbeat stop is one
phrase; a typeclass-synthesis timeout, which has its own option, keeps Lean's message. A reason
whose first line says that a limit named as an uninterruptible-evaluation guard was exceeded or
exhausted is a fixed limit, unless it ends with `Hex.Reflect.denseRemedy`: that guard follows
`maxHeartbeats`, and the reason says how to raise it.
`virtual_subst` keeps only why its first route declined, and `psatz` drops its pointer to the
other methods. -/
def failedRowOf (m : Method) (e : Exception) (msg : String) (ms : Float)
    (limit : Option Nat := none) : CoreM Row := do
  let row : Row := { label := m.label, text := "", ms := some ms }
  if falseVerdicts.any (msg.startsWith ·) then
    -- The verdict's own note that it does not prove the goal is the report's to make.
    let text := (before (dropPrefix msg s!"{m.name}: ") "; the goal is not proved").1
    return { row with text, ending := .falsified }
  let mut text := reason m msg
  let timeout := text.startsWith "(deterministic) timeout" ||
    text.startsWith "(kernel) deterministic timeout"
  if (e.isMaxHeartbeat || timeout) && (msg.splitOn "synthInstance.maxHeartbeats").length == 1 then
    -- Under `maxHeartbeats 0`, an attempt that stops ran with a finite allowance (`bounded`).
    -- Otherwise the kernel reads the `maxHeartbeats` option, which a tactic-level `set_option`
    -- can set apart from the elaborator's limit.
    let option := maxHeartbeats.get (← getOptions)
    let current := limit.getD (← read).maxHeartbeats
    let max := if current == 0 then
        s!"its allowance of {Hex.Reflect.defaultMaxHeartbeats} under maxHeartbeats 0"
      else if text.startsWith "(kernel)" && option != 0 then s!"maxHeartbeats {option}"
      else s!"maxHeartbeats {current / 1000}"
    -- Where it stopped, as Lean's message names it: the stage that last polled for heartbeats.
    let stage := match after? text "timeout at `" with
      | some rest => match rest.splitOn "`" with
        | name :: _ :: _ => s!", in {name}"
        | _ => ""
      | none => ""
    let head := if text.startsWith "(kernel)" then "kernel check timed out at" else "stopped at"
    return { row with text := s!"{head} {max}{stage}", ending := .heartbeats }
  if (notRealComparison? text).isSome then
    return { row with text, ending := .notReal }
  let mut shortened := false
  if m == .virtualSubst then
    let (first, cut) := before text "; residual prefix"
    text := first
    shortened := cut
    -- The first route's reason opens with its constructor name, as in `degreeExceeded: `.
    if let some (tag :: rest@(_ :: _)) := some (text.splitOn ": ") then
      if tag.all Char.isAlpha then text := ": ".intercalate rest
  if m == .psatz then text := (before text "\nOther methods may still apply").1
  let guard := "(uninterruptible-evaluation guard)"
  let head := (text.splitOn "\n").headD ""
  if (head.splitOn guard).length > 1 && !head.endsWith Hex.Reflect.denseRemedy &&
      ((head.splitOn " exceeded").length > 1 || (head.splitOn " exhausted").length > 1) &&
      !text.startsWith "could not decide" then
    let fixed := "(fixed limit)".intercalate (text.splitOn guard)
    return { row with text := fixed, ending := .fixedLimit }
  return { row with text, shortened }

/-- The row of a failed attempt (`failedRowOf`). The error of a branch of a split goal gives the
row of its own error, after the branch's header (`branchHeader`). -/
def failedRow (m : Method) (e : Exception) (msg : String) (ms : Float)
    (limit : Option Nat := none) : CoreM Row := do
  if msg.startsWith "branch " then
    match msg.splitOn s!"{branchHeader.branchEnd}:\n" with
    | first :: rest@(_ :: _) =>
      let head := s!"{first}{branchHeader.branchEnd}:"
      let row ← failedRowOf m e (s!"{branchHeader.branchEnd}:\n".intercalate rest) ms limit
      -- A comparison that is not real is not the branch's: the summary reads it from the text.
      if row.ending == .notReal then return row
      return { row with text := s!"{head} {row.text}", branch := head }
    | _ => pure ()
  failedRowOf m e msg ms limit

/-- Seconds, to one decimal. -/
def seconds (ms : Float) : String :=
  let t := (ms / 100).round.toUInt64.toNat
  s!"{t / 10}.{t % 10} s"

/-- Render rows, method names aligned, continuation lines indented under the text. With
`times`, an attempt that took a second or more shows its time. -/
def renderRows (times : Bool) (rows : Array Row) : String :=
  let width := rows.foldl (fun w r => max w r.label.length) 0
  let pad := "".pushn ' ' (width + 4)
  "\n".intercalate <| rows.toList.map fun r =>
    let time := match r.ms with
      | some ms => if times && ms ≥ 1000 then s!" ({seconds ms})" else ""
      | none => ""
    let text := ("\n" ++ pad).intercalate (r.text.splitOn "\n")
    s!"  {r.label.pushn ' ' (width - r.label.length)}  {text}{time}"

/-- The advice for a report whose rows are `rows`: how to give one method more heartbeats, and
how to see a shortened message in full. -/
def advice (rows : Array Row) (methods : Array (Method × Row)) : CoreM (Array String) := do
  let mut lines := #[]
  if let some (m, _) := methods.reverse.find? (·.2.ending == .heartbeats) then
    let current := (← read).maxHeartbeats / 1000
    let max := Nat.max current (maxHeartbeats.get (← getOptions))
    lines := lines.push <| if current == 0 then
      s!"Try: under maxHeartbeats 0 all but one of the methods `rcf` tries get a finite \
        allowance. `rcf (method := {m.pin})` runs that method alone."
    else
      s!"Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To \
        give them more, write `set_option maxHeartbeats {10 * max} in` before the declaration; \
        `rcf (method := {m.pin})` then runs the method that stopped last alone."
  else if !rows.isEmpty && rows.all (·.ending == .fixedLimit) then
    lines := lines.push "No option raises a fixed limit; only a smaller statement of the goal \
      can fit under it."
  if let some (m, _) := methods.find? (·.2.shortened) then
    lines := lines.push s!"`rcf (method := {m.pin})` reports the full reason."
  return lines

/-- Try the polynomial methods on the purified main goal (`Purify.purify`). Returns `none` when
one proved it, and otherwise the head line naming the purified terms and the rows of the
attempts, or `some ("", #[])` when nothing was purified. A failure on the purified goal never
decides the original goal: the purified goal can generalize opaque terms, and the methods may
drop hypotheses, so a false verdict there is reported as undecided. Hints are purified with the
goal, and `psatz` and `virtual_subst` receive them together with the constraints. Under
`maxHeartbeats 0` the last attempt runs without a limit only if `finalAllowed`, that is, when no
method applied to the original goal. `limit`, by default the current one, is the call's
heartbeat limit, which the rows of stopped attempts name. A method left no heartbeats by the
earlier attempts is not tried (`spent`). -/
def purified (cfg : Config) (stx : Syntax) (hints : Option (Array Expr))
    (finalAllowed : Bool) (limit : Option Nat := none) :
    TacticM (Option (String × Array (Method × Row))) := do
  let saved ← saveState
  -- Purification and its shape scan come before the purified attempts. They are bounded
  -- unless the last of those attempts is the final one, which cannot run without them.
  -- A failure here propagates to `dispatch`, which reports it.
  let purifiedShape ← allowance finalAllowed do
    traceLimit "purification"
    let some r ← Purify.purify (← getMainGoal) hints | return none
    return some (r, ← r.goal.withContext do shape (← r.goal.getType))
  let some (r, s) := purifiedShape | return some ("", #[])
  replaceMainGoal [r.goal]
  let hints := r.hints.map (· ++ r.hyps.map Expr.fvar)
  let result ← r.goal.withContext do
    let head := s!"{", ".intercalate r.shown}\
      {r.generalized}"
    trace[rcf.dispatch] "purified: {head}"
    let mut rows := #[]
    let last := (purifiedMethods.filter fun m =>
      cfg.methods.contains m && (notApplicable s false m).isNone).getLast?
    for m in purifiedMethods do
      unless cfg.methods.contains m do continue
      if let some why := notApplicable s false m then
        trace[rcf.dispatch] "{m.name} after purification: not applicable: {why}"
        let why ← (← addMessageContext why).toString
        rows := rows.push (m, { label := m.label, text := s!"not applicable: {why}" })
        continue
      if ← spent then
        trace[rcf.dispatch] "{m.name} after purification: not tried: the heartbeats are spent"
        rows := rows.push (m, { label := m.label, text := spentText })
        continue
      match ← attempt m cfg stx hints (final := finalAllowed && last == some m) with
      | none => return none
      | some (e, ms) =>
          let mut ms := ms
          if refocused.contains m then
            let before ← saveState
            -- The scan and the clearing run with what is left of the call's budget (`capped`),
            -- finite even under `maxHeartbeats 0`; if they stop, the retry is skipped and the
            -- remaining methods still run.
            let cleared ← tryCatchRuntimeEx
                (capped (allowance false do
                  let u ← r.unrelated
                  if u.isEmpty then return none
                  let (g, cleared) ← r.goal.tryClearMany' u
                  Core.checkSystem "rcf purification"
                  return if cleared.isEmpty then none else some (g, cleared)))
              fun e => do
                if e.isInterrupt then throw e
                before.restore (restoreInfo := true)
                pure none
            if let some (g, cleared) := cleared then
              replaceMainGoal [g]
              let hints := hints.map (·.filter fun h => !(h.isFVar && cleared.contains h.fvarId!))
              trace[rcf.dispatch] "{m.name} after purification: again without \
                {cleared.size} local(s) that only constrain purified variables absent from the \
                target"
              match ← g.withContext do attempt m cfg stx hints (final := false) with
              | none => return none
              | some (_, ms') => ms := ms + ms'
            before.restore (restoreInfo := true)
          let msg ← (← addMessageContext e.toMessageData).toString
          let row ← failedRow m e msg ms limit
          rows := rows.push <| (m, if row.ending == .falsified then
            { row with text := s!"{row.branch}{if row.branch.isEmpty then "" else " "}the \
              formula it read from the purified goal is false, which does not decide the goal" }
          else row)
    return some (head, rows)
  if result.isSome then saved.restore (restoreInfo := true)
  return result

/-- Run `x`, a conjunct's dispatch or the attempts on a cleared goal, with `left` heartbeats (in
Core's units, at least `1000`): the counter starts afresh, the elaborator's limit is `left`, and
the `maxHeartbeats` option, which the kernel reads for the checks that methods run on auxiliary
declarations, is `left / 1000`, or the option's value if that is lower and nonzero. -/
def conjunctBudget {α : Type} (left : Nat) (x : TacticM α) : TacticM α := do
  let option := maxHeartbeats.get (← getOptions)
  let kernel := if option == 0 then left / 1000 else min option (left / 1000)
  withOptions (maxHeartbeats.set · kernel) <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := left }) (withCurrHeartbeats x)

/-- Try the methods on the main goal with its denominators cleared (`Denominators.clear`).
Returns `none` when one proved it, and otherwise the divisors cleared and the rows of the
attempts, or `some ("", #[])` when there was nothing to clear or the clearing declined, which
the trace names. With `decisive`, the attempts stop at a false verdict that `verified` confirms,
which ends dispatch. The
cleared goal is equivalent to the goal under the hypotheses that gave the signs, so a false
verdict on it from a method that read them is one on the goal; a method that did not reports the
goal undecided. Under `maxHeartbeats 0` the last attempt runs without a limit only if
`finalAllowed`. Under a nonzero limit, when purification follows (`purifies`), the attempts share
half of what is left of the call's budget, after `reserve`, above the point where it is `spent`
(`conjunctBudget`, which lowers the kernel's `maxHeartbeats` option to that half, or keeps a
lower nonzero option), so that purification runs with the rest; when that half is less than
`1000`, no attempt starts. Heartbeats are checked between steps, so an attempt can overrun its
half by what one step spends, which `capped` takes back when the attempt ends; the failure rows
cost a little outside the attempts, so near the end of the budget purification can still be
`spent`. `limit`
is the call's heartbeat limit, which the rows of stopped attempts name, or that half when the
attempts run with it. -/
def denominators (cfg : Config) (stx : Syntax) (hints : Option (Array Expr))
    (finalAllowed decisive : Bool) (limit : Option Nat := none) (purifies : Bool := false)
    (verified : TacticM Bool := pure false) :
    TacticM (Option (String × Array (Method × Row))) := do
  let saved ← saveState
  -- The clearing and the shape scan of the cleared goal run with a bounded allowance; when
  -- they fail or stop, dispatch goes on to purification.
  let cleared ← tryCatchRuntimeEx
      (capped (allowance false do
        unless Denominators.hasDivisor (← instantiateMVars (← getMainTarget)) do return none
        traceLimit "denominators"
        let some r ← Denominators.clear (← getMainGoal) | return none
        r.goal.withContext do
          let s ← shape (← r.goal.getType)
          if let some a := s.atom then
            throwError m!"denominators: the cleared goal is not polynomial: it contains \
              {shownAtom a}"
          return some (r, s)))
    fun e => do
      if e.isInterrupt then throw e
      saved.restore (restoreInfo := true)
      let msg ← (← addMessageContext e.toMessageData).toString
      trace[rcf.dispatch] "denominators: not cleared: {dropPrefix msg "denominators: "}"
      pure none
  let some (r, s) := cleared |
    saved.restore (restoreInfo := true)
    return some ("", #[])
  replaceMainGoal [r.goal]
  let head := ", ".intercalate r.divisors.toList
  trace[rcf.dispatch] "denominators: cleared by {head}"
  -- Under a nonzero limit, when purification follows, the attempts get half of what is left above
  -- the point where `spent` holds, so that they leave purification more than that point.
  let half : Option Nat ← match ← left? with
    | some n =>
        if purifies then pure (some ((n - (← readThe Core.Context).maxHeartbeats / 1000) / 2))
        else pure none
    | none => pure none
  -- A half below the kernel's unit of `1000` is spent: no attempt starts.
  let short := half.any (· < 1000)
  let limit := (half.filter (· ≥ 1000)) <|> limit
  let attempts := r.goal.withContext do
    let mut rows := #[]
    let last := (order.filter fun m =>
      cfg.methods.contains m && (notApplicable s cfg.purify m).isNone).getLast?
    for m in order do
      unless cfg.methods.contains m do continue
      if let some why := notApplicable s cfg.purify m then
        trace[rcf.dispatch] "{m.name} after clearing: not applicable: {why}"
        let why ← (← addMessageContext why).toString
        rows := rows.push (m, { label := m.label, text := s!"not applicable: {why}" })
        continue
      if short || (← spent) then
        trace[rcf.dispatch] "{m.name} after clearing: not tried: the heartbeats are spent"
        let text := if half.isSome then
            "not tried: the half of this call's maxHeartbeats left for the cleared goal was \
              spent before it"
          else spentText
        rows := rows.push (m, { label := m.label, text })
        continue
      match ← attempt m cfg stx hints (final := finalAllowed && last == some m) with
      | none => return none
      | some (e, ms) =>
          let msg ← (← addMessageContext e.toMessageData).toString
          let row ← failedRow m e msg ms limit
          rows := rows.push (m, row)
          -- A false verdict that ends dispatch, once verified, ends the attempts here too.
          -- `verified` runs only for a false verdict: a `←` inside the condition would run it first.
          if row.ending == .falsified && decisive then
            if ← verified then break
    return some (head, rows)
  let result ← match half with
    | some n => if short then attempts else conjunctBudget n attempts
    | none => attempts
  if result.isSome then saved.restore (restoreInfo := true)
  return result

/-- Check that `goal` is false (`Refute.check`), proving a residue by `prove`, with what is left
of the call's budget (`capped`), finite even under `maxHeartbeats 0` (`bounded`). A spent budget,
heartbeat exhaustion or an error leaves the verdict unverified. Interrupts propagate. -/
def refuted (goal : MVarId) (prove : MVarId → Bool → TacticM Bool) : TacticM Refute.Outcome := do
  if ← spent then
    trace[rcf.dispatch] "refute: not tried: the heartbeats are spent"
    return .unverified "this call's maxHeartbeats was spent before it was checked"
  let (o, ms) ← Elapsed.timed <| tryCatchRuntimeEx
      (capped (allowance false (Refute.check goal prove)))
    fun e => do
      if e.isInterrupt then throw e
      if e.isMaxHeartbeat || (← Gauss.isTimeout e) then
        return .unverified "the check ran out of heartbeats"
      return .unverified s!"the check failed: {← e.toMessageData.toString}"
  trace[rcf.dispatch] "refute: {if o.isVerified then "verified" else "not verified"} in \
    {ms} ms: {o.text}"
  return o

/-- Run the pinned method `m` with what is left of the call's budget after `reserve`
(`capped`), as dispatch runs each of its attempts, so that the heartbeats kept back for the
elaborator's steps after the call are not spent by the method. Under `maxHeartbeats 0` the
method runs without a limit. The elaborator's heartbeat exhaustion names the caller's limit
rather than the lower one `capped` set; the kernel's, which reads the kept `maxHeartbeats`
option, and a typeclass-synthesis timeout, which has its own option, propagate unchanged. -/
def pinned (m : Method) (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) :
    TacticM Unit := do
  let limit := (← readThe Core.Context).maxHeartbeats
  tryCatchRuntimeEx (capped (run m cfg stx hints)) fun e => do
    if limit == 0 || !e.isMaxHeartbeat then throw e
    -- Lean's timeout message ends the error; a split goal's branch header can precede it.
    let text ← (← addMessageContext e.toMessageData).toString
    let pre := "maximum number of heartbeats ("
    let parts := text.splitOn pre
    let some last := parts.getLast? | throw e
    if parts.length < 2 || (last.splitOn "synthInstance.maxHeartbeats").length > 1 then throw e
    let _ :: tail := last.splitOn ")" | throw e
    throw <| .error e.getRef <| .tagged `runtime.maxHeartbeats
      m!"{pre.intercalate parts.dropLast}{pre}{limit / 1000}){")".intercalate tail}"

/-- The front-end: run the pinned method, or try the applicable allowed methods in order.

A method's false verdict decides the goal under the hypotheses that method used, and the methods use
different hypotheses. Dispatch therefore stops at a false verdict only when there are no hints and
the local context does not constrain the goal's variables (`constrained`), so that every method
decides the same sentence, and only when the verdict is verified: `Refute.check` proves the goal's
negation from a counterexample, with a kernel-checked proof. An unverified false verdict is a
failure like any other. When no method proves the goal, the report says that the goal is false only
when it is verified. `Refute.check` runs at most once per call, and a residue that it leaves is
proved by dispatch itself, inside which no check runs (`Refute.asResidue`). A verified refutation is also stored in `refutation`, for a
split that proves the negation of the whole goal from a conjunct's (`splitDispatch`). -/
partial def dispatch (cfg : Config) (stx : Syntax) (hints : Option (Array Expr))
    (refutation : Option (IO.Ref (Option Expr)) := none) : TacticM Unit := do
  let goal ← getMainGoal
  -- A residue of the check is proved by dispatch on it, with what is left of the check's budget:
  -- with every method when a real quantifier is left, and otherwise, for a closed instance, with
  -- the univariate method, which reads closed real coefficients.
  let residue (g : MVarId) (quantified : Bool) : TacticM Bool := do
    trace[rcf.dispatch] "refute: the residue {← g.withContext do ppExpr (← g.getType)} is tried \
      by rcf{if quantified then "" else " with the univariate method"}, which checks no \
      counterexample inside it"
    let goals ← getGoals
    setGoals [g]
    -- A closed residue reaches the univariate method as a closed goal (`notApplicable`).
    let cfg' := if quantified then { cfg with method := .auto }
      else { cfg with method := .auto, methods := [.rcf], purify := true }
    -- Running out of heartbeats ends the check (`refuted`), which reports it as such; a method's
    -- timeout inside the residue's dispatch is one of its rows, and the residue is not proved.
    try
      tryCatchRuntimeEx
          (do Refute.asResidue (dispatch cfg' stx none); pure true)
        fun e => do
          if e.isInterrupt || e.isMaxHeartbeat then throw e
          pure false
    finally setGoals goals
  let outcome ← IO.mkRef (none : Option Refute.Outcome)
  let refute : TacticM Refute.Outcome := do
    if let some o ← outcome.get then return o
    let o ← refuted goal residue
    outcome.set (some o)
    if let (.verified _ proof, some r) := (o, refutation) then r.set (some proof)
    return o
  -- A pinned method's false verdict is verified as dispatch's is: the method's error is kept,
  -- with the evidence when it is verified, and under a header saying that it was not otherwise.
  if cfg.method != .auto then
    trace[rcf.dispatch] "{cfg.method.name}: pinned"
    let saved ← saveState
    return ← tryCatch (pinned cfg.method cfg stx hints) fun e => do
      let text ← (← addMessageContext e.toMessageData).toString
      -- A verdict may follow a header, such as a branch's (`runSubstituted`), and a coefficient
      -- handler's error, which is its own text, may say that the goal is false.
      let verdicts := "rcf: the goal is false" :: "the goal is false" :: falseVerdicts
      unless (text.splitOn "\n").any (fun l => verdicts.any (l.startsWith ·)) do throw e
      -- `virtual_subst`'s own error calls its verdict diagnostic; here it is verified or not.
      let tail := "; the goal is not proved (a false verdict is diagnostic only)"
      let parts := text.splitOn tail
      let report ← if parts.length > 1 then pure m!"{"".intercalate parts}"
        else addMessageContext e.toMessageData
      saved.restore
      match ← refute with
      | .verified line _ => throwErrorAt e.getRef m!"{report}\n{line}"
      | .unverified why => throwErrorAt e.getRef m!"rcf: {cfg.method.label} reports a false \
          verdict, which was not verified: {why}.{indentD report}"
  -- The shape scan precedes every attempt. Under `maxHeartbeats 0` it runs without a limit, as
  -- a bound here could end dispatch before the final attempt. A fixed limit reached by unfolding
  -- here is reported as `rcf`'s own.
  let (s, tied) ← preamble "the scan of the goal's shape" do
    let s ← withMainContext do
      tryCatch (shape (← getMainTarget)) fun e => do
        let msg ← e.toMessageData.toString
        unless msg.startsWith Hex.RealFormula.Reify.unfoldNodesName do throw e
        throwError "rcf: {"(fixed limit)".intercalate (msg.splitOn "(uninterruptible-evaluation guard)")}"
    return (s, ← constrained)
  let atom := match s.atom with | some e => m!"{e}" | none => m!"none"
  trace[rcf.dispatch] "shape: block {s.block}, nested {s.nested}, negated {s.negated}, \
    {s.binders} binder(s), \
    {s.params} parameter(s), non-polynomial term {atom}"
  let decisive := hints.isNone && !tied
  let times := rcf.times.get (← getOptions)
  -- The call's limit, which the rows of stopped attempts name, after purification too.
  let limit := (← readThe Core.Context).maxHeartbeats
  let mut tried : Array (Method × Row) := #[]
  let mut skipped : Array Row := #[]
  let mut disallowed : Array String := #[]
  -- Under `maxHeartbeats 0` only the last attempt runs without a limit: the last applicable
  -- method below, or, when none applies, the last on the purified goal.
  let applicable := order.filter fun m =>
    cfg.methods.contains m && (notApplicable s cfg.purify m).isNone
  let last := applicable.getLast?
  for m in order do
    unless cfg.methods.contains m do
      trace[rcf.dispatch] "{m.name}: not allowed by `methods`"
      disallowed := disallowed.push m.label
      continue
    if let some why := notApplicable s cfg.purify m then
      trace[rcf.dispatch] "{m.name}: not applicable: {why}"
      let why ← withMainContext do (← addMessageContext why).toString
      skipped := skipped.push { label := m.label, text := s!"not applicable: {why}" }
      continue
    if ← spent then
      trace[rcf.dispatch] "{m.name}: not tried: the heartbeats are spent"
      skipped := skipped.push { label := m.label, text := spentText }
      continue
    match ← attempt m cfg stx hints (final := last == some m) with
    | none => return
    | some (e, ms) =>
        let msg ← (← addMessageContext e.toMessageData).toString
        let row ← failedRow m e msg ms
        tried := tried.push (m, row)
        if row.ending == .falsified && decisive then
          let rows := renderRows times (tried.map (·.2))
          match ← refute with
          | .verified line _ =>
            throwError "rcf: the goal is false, so no further method was tried.\n{rows}\n{line}"
          | .unverified _ => pure ()
  let footer := if disallowed.isEmpty then "" else
    s!"\n  not allowed by `methods`: {", ".intercalate disallowed.toList}"
  let purifies := cfg.purify && purifiedMethods.any cfg.methods.contains
  -- Clearing denominators, when it applies, comes before purification, which still runs on the
  -- goal as stated if no method proves the cleared goal.
  let mut cleared : Option (String × Array (Method × Row)) := none
  if cfg.denominators && !(← spent) then
    match ← denominators cfg stx hints (finalAllowed := applicable.isEmpty && !purifies)
        decisive (some limit) purifies (return (← refute).isVerified) with
    | none => return
    | some (head, crows) =>
        if !crows.isEmpty then
          if decisive && crows.any (·.2.ending == .falsified) then
            if let .verified line _ := ← refute then
              throwError "rcf: the goal is false, so no further method was tried.\n\
                {renderRows times (tried.map (·.2))}\n\
                After clearing denominators (by {head}):\n\
                {renderRows times (crows.map (·.2))}\n{line}"
          cleared := some (head, crows)
  let mut after : Option (String × Array (Method × Row)) := none
  if cfg.purify && purifiedMethods.any cfg.methods.contains && (← spent) then
    trace[rcf.dispatch] "purification: not tried: the heartbeats are spent"
    after := some ("", #[(.auto, { label := "purification", text := spentText })])
  else if cfg.purify && purifiedMethods.any cfg.methods.contains then
    -- What is left of the call's budget, as for each attempt (`capped`). A failure of
    -- purification itself, heartbeat exhaustion included, keeps the report of the attempts
    -- above.
    let saved ← saveState
    let (outcome, ms) ← Elapsed.timed <| tryCatchRuntimeEx
        (Sum.inr <$> capped
          (purified cfg stx hints (finalAllowed := applicable.isEmpty) (some limit)))
        fun e => do
      if e.isInterrupt then throw e
      saved.restore (restoreInfo := true)
      let msg ← (← addMessageContext e.toMessageData).toString
      trace[rcf.dispatch] "purification: failed: {msg}"
      pure (Sum.inl (e, msg))
    let lines ← match outcome with
      | .inr lines => pure lines
      | .inl (e, msg) => do
        let row ← failedRow .auto e msg ms
        pure (some ("", #[(.auto, { row with label := "purification" })]))
    match lines with
    | none => return
    | some (head, rows) => if !rows.isEmpty then after := some (head, rows)
  -- A goal that no method reads as a comparison of reals, and on which purification tried no
  -- method.
  if after.isNone && cleared.isNone && !tried.isEmpty && tried.all (·.2.ending == .notReal) then
    -- The reifier's message names the whole comparison; the univariate method's, one operand.
    let reifier := tried.filter fun r =>
      (r.2.text.splitOn "comparisons must have real operands").length > 1
    let shown := ((reifier ++ tried).findSome? (notRealComparison? ·.2.text)).getD ""
    throwError "rcf: the goal has a comparison whose sides are not real numbers, which no \
      method reads:\
      {indentD shown}\nIf the hypotheses are contradictory, try `exfalso` and then `rcf`."
  let rows := tried.map (·.2)
  let stopped := (tried ++ (cleared.map (·.2)).getD #[] ++ (after.map (·.2)).getD #[]).filter
    (·.2.ending == .heartbeats)
  -- A false verdict on the goal or the cleared goal, or one on the purified goal, is verified
  -- when `Refute.check` proves the goal's negation.
  let falsified := (tried ++ (cleared.map (·.2)).getD #[]).filter (·.2.ending == .falsified)
  let purifiedFalse := ((after.map (·.2)).getD #[]).any (·.2.ending == .falsified)
  let verdict : Option Refute.Outcome ←
    if falsified.isEmpty && !purifiedFalse then pure none else some <$> refute
  let verified := verdict.any (·.isVerified)
  let header := if verified then "rcf: the goal is false."
    else if stopped.isEmpty then "rcf: no method proved the goal."
    else s!"rcf: no method proved the goal; {stopped.size} \
      {if stopped.size == 1 then "attempt" else "attempts"} ran out of heartbeats."
  let mut out := s!"{header}\n{renderRows times (rows ++ skipped)}{footer}"
  if let some (head, crows) := cleared then
    out := out ++ s!"\nAfter clearing denominators (by {head}):\n{renderRows times (crows.map (·.2))}"
  -- An unverified false verdict names another method's than `virtual_subst`'s when there is one:
  -- that method's verdict has no witness.
  if !verified then
    if let some (m, _) := (falsified.find? (·.1 != .virtualSubst)).orElse fun _ => falsified[0]?
    then
      let why := (verdict.map (·.text)).getD ""
      out := out ++ s!"\nThe goal may be false: {m.label} reports a false verdict, which was \
        not verified: {why}."
  if let some (head, prows) := after then
    out := out ++ if head.isEmpty then s!"\n{renderRows times (prows.map (·.2))}" else
      s!"\nAfter purification ({head}):\n{renderRows times (prows.map (·.2))}"
    if !verified && falsified.isEmpty && prows.any (·.2.ending == .falsified) then
      out := out ++ s!"\nNo counterexample to the goal was verified: \
        {(verdict.map (·.text)).getD ""}."
    if !verified && prows.any (·.2.ending == .falsified) then
      out := out ++ "\nTry: state what the proof needs about the purified terms as hypotheses, \
        with `have`, and run `rcf` again without hints: the methods then use them, purified with \
        the goal."
  if verified then
    if let some (.verified line _) := verdict then out := out ++ s!"\n{line}"
    throwError out
  -- A pinned method runs on the original goal, so the advice names only those attempts.
  let advised ← advice rows tried
  for line in advised do out := out ++ s!"\n{line}"
  throwError out

/-! ## Splitting a universal conjunction -/

/-- What a split remembers, in separate caches that each reuse a result for a subterm met again:
the shape of each subterm, the result of `splitLeaf`'s syntactic quantifier test on each subterm,
the proof expression keyed by subterm and binder depth, assembled or a conjunct's leaf, and the
conjuncts' goals. -/
structure SplitCache where
  /-- Whether each subterm read is a block that `splitShape` splits. -/
  shapes : Std.HashMap Expr Bool := {}
  /-- The result of `splitLeaf`'s syntactic quantifier test on each subterm read. -/
  free : Std.HashMap Expr Bool := {}
  /-- The proof of each subterm at each binder depth, assembled or a conjunct's leaf. -/
  proofs : Std.HashMap (Expr × Nat) Expr := {}
  /-- The goals of the conjuncts. -/
  leaves : Array MVarId := #[]

/-- A split's scan and assembly. -/
abbrev SplitM := StateRefT SplitCache MetaM

/-- Whether `p`, under the binders of the leading block, is a conjunct that splitting keeps
whole: it has no quantifier of its own, so that its conjunct goal has the block's prefix only.
The test is syntactic: `Exists`, a dependent `∀`, or a `∀` over `ℝ` written as such, used or
not, is a quantifier; a non-dependent arrow, as in `¬A` or `A → B`, is not. -/
partial def splitLeaf (p : Expr) : SplitM Bool := do
  if let some b := (← get).free[p]? then return b
  Core.checkSystem "rcf split"
  let b ← match p with
    | .const n _ => pure (n != ``Exists)
    | .forallE _ ty b _ =>
      if b.hasLooseBVar 0 || ty.consumeMData.isConstOf ``Real then pure false
      else if ← splitLeaf ty then splitLeaf b else pure false
    | .app f a | .lam _ f a _ => if ← splitLeaf f then splitLeaf a else pure false
    | .letE _ t v b _ =>
      if ← splitLeaf t then (if ← splitLeaf v then splitLeaf b else pure false) else pure false
    | .mdata _ e | .proj _ _ e => splitLeaf e
    | _ => pure true
  modify fun s => { s with free := s.free.insert p b }
  return b

/-- Whether `p` is a block of `∀` over `ℝ` whose body is a conjunction, with conjuncts that
`splitLeaf` keeps whole or that are again such a block. -/
partial def splitShape (p : Expr) : SplitM Bool := do
  if let some b := (← get).shapes[p]? then return b
  Core.checkSystem "rcf split"
  let b ← match p with
    | .forallE _ ty body _ => if ← isReal ty then splitShape body else pure false
    | .mdata _ e => splitShape e
    | _ =>
      let (``And, #[a, b]) := p.getAppFnArgs | pure false
      -- A conjunction is split, or the goal is kept whole: a conjunction that is not such a
      -- block has a conjunct with a quantifier, and `splitLeaf` would reject it too.
      let conjunct (c : Expr) : SplitM Bool := do
        let c' := c.consumeMData
        if c'.isAppOfArity ``And 2 then return ← splitShape c
        if c'.isForall then
          if ← splitShape c then return true
        splitLeaf c
      if ← conjunct a then conjunct b else pure false
  modify fun s => { s with shapes := s.shapes.insert p b }
  return b

/-- The proof of `p`, under the binders `bs` (outermost first) of the enclosing blocks, from a
fresh goal `∀ bs, Aᵢ` for each distinct conjunct `Aᵢ`: the conjunction is assembled by
`And.intro` under the binders, and a nested block of `∀` becomes a `fun`. The conjuncts' goals
are applied to the bound variables, so that assigning them beta-reduces each once. A subterm
met again at the same depth reuses its proof. -/
partial def splitProof (bs : Array (Name × Expr × BinderInfo)) (p : Expr) : SplitM Expr := do
  if let some e := (← get).proofs[(p, bs.size)]? then return e
  Core.checkSystem "rcf split"
  let leaf : SplitM Expr := do
    let ty := bs.foldr (fun (n, t, bi) acc => .forallE n t acc bi) p
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    modify fun s => { s with leaves := s.leaves.push m.mvarId! }
    return mkAppN m ((List.range bs.size).reverse.map Expr.bvar).toArray
  let e ← match p with
    | .mdata _ e => splitProof bs e
    | .forallE n ty body bi =>
      if ← splitShape p then pure (.lam n ty (← splitProof (bs.push (n, ty, bi)) body) bi)
      else leaf
    | _ =>
      let (``And, #[a, b]) := p.getAppFnArgs | leaf
      pure (mkApp4 (mkConst ``And.intro) a b (← splitProof bs a) (← splitProof bs b))
  modify fun s => { s with proofs := s.proofs.insert (p, bs.size) e }
  return e

/-- Prove a goal `∀ x₁ … xₖ : ℝ, A₁ ∧ … ∧ Aₙ` by proving each `∀ x₁ … xₖ, Aᵢ` with `dispatch`,
or return `false` if the goal has another shape. Conjuncts that are again such blocks are
split too. The conjuncts' proofs are joined under the binders, so the kernel checks `n` small
certificates in place of one joint certificate, which for the univariate method grows
quadratically in `n`.

The goal is the conjunction of its conjuncts, so it fails when one of them does, and the first
failure is the error, naming that conjunct by its position among the distinct conjuncts. A
conjunct's verified refutation says the goal is false only once `Refute.lift` has kernel-checked
the goal's negation from it. A
failure restores the state before the split. Under a nonzero `maxHeartbeats` the conjuncts share
the caller's budget, less `reserve`: each is dispatched with what the caller and the earlier
conjuncts left, so no conjunct starts once the limit is spent or less than the kernel's unit of
`1000` is left (`startable?`, the only check before a conjunct starts, which also gives its
budget), and no attempt on a conjunct runs longer than what remained when the conjunct
started, in the elaborator or in a kernel check of an auxiliary declaration. Under
`maxHeartbeats 0`, each conjunct is dispatched as an unsplit goal is. The other goals are kept. -/
def splitDispatch (cfg : Config) (stx : Syntax) (hints : Option (Array Expr)) :
    TacticM Bool := do
  let limit := (← readThe Core.Context).maxHeartbeats
  let saved ← saveState
  let goal ← getMainGoal
  let rest := (← getGoals).drop 1
  let some (proof, leaves) ← preamble "splitting the goal into conjuncts" <| goal.withContext do
      let target ← instantiateMVars (← goal.getType)
      unless target.consumeMData.isForall do return none
      let (proof?, cache) ← (do
          unless ← splitShape target do return none
          return some (← splitProof #[] target)).run {}
      return proof?.map (·, cache.leaves)
    | return false
  let n := leaves.size
  trace[rcf.dispatch] "split: {n} conjuncts"
  for h : i in [:n] do
    let leaf := leaves[i]
    let statement : MetaM MessageData := leaf.withContext do
      return indentD (← ppExpr (← leaf.getType))
    -- A failure restores the state before the split, so no conjunct's goal is left behind.
    let fail (msg : MessageData) : TacticM Unit := do
      let msg ← addMessageContext msg
      saved.restore
      throwError msg
    -- No conjunct starts once the limit is spent or less than the kernel's unit is left.
    let some left ← startable? | fail m!"rcf: conjunct {i + 1} of {n} was not tried: the split \
        had used the goal's budget of maxHeartbeats {limit / 1000}.{← statement}"
    setGoals [leaf]
    let refutation ← IO.mkRef none
    let run := dispatch cfg stx hints (some refutation)
    -- Heartbeat exhaustion outside the methods' attempts, as in dispatch's shape scan, is
    -- caught here too, so that the error names the conjunct. Interrupts propagate.
    tryCatchRuntimeEx (if limit == 0 then run else conjunctBudget left run)
      fun e => do
        if e.isInterrupt then throw e
        -- The head names how the conjunct's own report below ends: a false verdict that ended
        -- its dispatch, heartbeat exhaustion, or a fixed limit.
        let report ← (← addMessageContext e.toMessageData).toString
        let head := (report.splitOn "\n").headD ""
        -- A conjunct's verified refutation proves the goal's negation through the projection of
        -- the goal onto the conjunct (`Refute.lift`), which the kernel checks.
        let lifted ← if report.startsWith "rcf: the goal is false" then
            match ← refutation.get with
            | some np =>
              -- A runtime error of the lift, such as heartbeat exhaustion, leaves it unchecked.
              -- The lift runs with what is left of the budget after `reserve`, if any is.
              if ← spent then pure false else
              tryCatchRuntimeEx
                (capped do
                  return (← Refute.lift goal (← instantiateMVars (← leaf.getType)) np).isSome)
                fun e => do if e.isInterrupt then throw e else pure false
            | none => pure false
          else pure false
        let how := if lifted then "is false, so the goal is false"
          else if report.startsWith "rcf: the goal is false" then
            "is false, but the goal's negation was not checked from it"
          else if e.isMaxHeartbeat || head.startsWith "(deterministic) timeout" ||
              head.startsWith "(kernel) deterministic timeout" ||
              (head.splitOn "ran out of heartbeats").length > 1 then
            "is not proved: it ran out of heartbeats"
          else if (report.splitOn "(fixed limit)").length > 1 then
            "is not proved: it reached a fixed limit"
          else "is not proved"
        -- A conjunct's own false headline that did not lift is indented, as its scope is the
        -- conjunct.
        let body := if !lifted && report.startsWith "rcf: the goal is false" then
            indentD e.toMessageData
          else m!"\n{e.toMessageData}"
        fail m!"rcf: conjunct {i + 1} of {n} {how}:{← statement}{body}"
  goal.assign proof
  setGoals rest
  return true

/-- Number types other than `ℝ` whose quantifiers `rcf` declines. -/
def numberTypes : List Name := [``Nat, ``Int, ``Rat]

/-- The number type among `numberTypes` of the first quantifier of `p` over one, `∀` or `∃`, if
the constant `Real` occurs nowhere in `p`: then no method can have read arithmetic in `p`. The
scans are syntactic: an alias of `ℝ` or a type reached only through a local is not seen. -/
def numberQuantifier? (p : Expr) : Option Name := do
  guard (p.find? (·.isConstOf ``Real)).isNone
  let number (ty : Expr) : Option Name :=
    match ty with
    | .const n _ => if numberTypes.contains n then some n else none
    | _ => none
  let binder (e : Expr) : Option Name :=
    match e with
    | .forallE _ d _ _ => number d
    | .app (.app (.const ``Exists _) ty) _ => number ty
    | _ => none
  binder (← p.find? (binder · |>.isSome))

/-- The failure of a goal that quantifies over the number type `n`, in place of the methods'
report. -/
def onlyRealMessage (n : Name) : MessageData :=
  m!"rcf: only quantifiers over ℝ are supported (found {mkConst n})"

/-- Prove a real-arithmetic goal with the cheapest decision procedure that applies: the
univariate `rcf`, `psatz`, `virtual_subst`, `nra` or `cad`, falling through to the next when one
fails. `(method := .cad)` runs one method only, whose false verdict is checked as dispatch's
is; `(methods := [.nra, .cad])` restricts the methods
tried; `[h₁, …]` lists the hypotheses for `psatz` and `virtual_subst`, which otherwise receive
those that `nra` and `cad` use.
`set_option trace.rcf.dispatch true` shows the methods tried and their times. Unless a method
is pinned, `∀ x₁ … xₖ : ℝ, A₁ ∧ … ∧ Aₙ` is proved one conjunct at a time (`splitDispatch`).

This syntax has higher priority than the univariate `rcf` of `HexRCF`, so it takes over every
`rcf` parsed where this module is imported. Syntax quoted as `(tactic| rcf)` by a module that
does not import it keeps the univariate tactic. -/
syntax (name := rcf) (priority := high) "rcf" optConfig (" [" term,* "]")? : tactic

-- The high-priority syntax deliberately overrides HexRCF's `rcf`. Pointing `tacticAlt` at the
-- univariate tactic would make it canonical for documentation lookup and hide this docstring.
attribute [nolint tacticAlt] rcf

/-- The elaborator of `rcf`: elaborate the options and hints, rewrite each `∃!` of the goal by its
definition (`ExistsUnique.expandTarget`), transfer a linear goal over `ℚ` to
`ℝ`, then dispatch the main goal, one conjunct at a time when `splitDispatch` applies. Whether
it proves the goal or fails, the call leaves the heartbeat counter no further than its limit
less `reserve`, or than its value when the call began if that is higher (`settled`), so that a
kernel check's allocations do not leave the counter past the limit for the caller's next step.
Under `maxHeartbeats 0`, and on an interrupt, the counter is left as it is. A failure on a goal
whose `∃!` was rewritten carries `ExistsUnique.note` below its first line.

The call runs at least at default transparency: a caller at reducible transparency, such as
`simp`'s discharger or `with_reducible`, would otherwise make the methods' definitional checks
fail, since they unfold ordinary definitions such as the reflected denotations. -/
@[tactic rcf] def evalRcf : Tactic := fun stx => settled <| withAtLeastTransparency .default do
  let (cfg, hints) ← withMainContext do
    let cfg ← elabConfig stx[1]
    let hints ← if stx[2].isNone then pure none else
      some <$> stx[2][1].getSepArgs.mapM fun t => elabTerm t none
    pure (cfg, hints)
  if ← ExistsUnique.expandTarget then
    tryCatch (run stx cfg hints) fun e => withMainContext do throw (← ExistsUnique.annotate e)
  else run stx cfg hints
where
  /-- Transfer and dispatch the main goal. -/
  run (stx : Syntax) (cfg : Config) (hints : Option (Array Expr)) : TacticM Unit := do
    -- A linear sentence over `ℚ` is replaced by its image over `ℝ`; other `ℚ` goals decline here
    -- with the reason.
    let hints ← Rational.transfer? hints
    withMainContext do
      let target ← (← getMainGoal).getType
      -- A goal over `ℕ`, `ℤ` or `ℚ` that no method proved fails with one line naming the type,
      -- rather than the methods' reports. Runtime exceptions, such as heartbeat exhaustion, and
      -- interrupts propagate unchanged.
      try
        if cfg.method == .auto then
          if ← splitDispatch cfg stx hints then return
        dispatch cfg stx hints
      catch e =>
        if e.isInterrupt || e.isRuntime then throw e
        if let some n := numberQuantifier? (← instantiateMVars target) then
          throwError onlyRealMessage n
        throw e

end Hex.RealTactic
