/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Meta
public import HexVirtualSubstTheory.Residue
public meta import HexVirtualSubstTheory.Residue
public meta import HexRCF.DecisionCheck
public meta import HexRCF.Tick
public meta import HexRCF.Reify
public meta import HexVirtualSubstTheory.Soundness
public meta import HexVirtualSubstTheory.Certificate
public meta import HexRealFormulaTheory.Reify
public meta import HexVirtualSubstTheory.Meta
public meta import HexVirtualSubst.Psatz
public meta import HexReflect.Budget

public meta section

/-!
The `virtual_subst` tactic: exact reflection of a real-arithmetic goal.

The goal, with its free real locals and the explicitly selected hypotheses
universally closed, is reified by the shared `Hex.RealFormula` reifier. The
compiled eliminator first runs at elaboration time to select a route and
produce diagnostics, through the compiled `EIO` entry points of the monadic drivers
(`nestedValEIO`, `qeEIO`, `produceEIO`, `decideCertEIO`, `produceRefuteEIO`,
`refuteSentenceEIO`) with `Core.checkSystem` between elimination steps, so `maxHeartbeats`
and cancellation interrupt it.
The nested route asks the kernel to reduce
`Kernel.decideTree` on the scoped formula, eliminating each quantified
subformula over the variables in scope there. The prenex route checks the
compiled run on the prenex form one step at a time, an exchange and an
elimination per step, each an equation between literals (`Kernel.traceStep`,
`traceDecide`), or, where that applies, a prefix of a block's steps as one batch
of Gauss steps (`Kernel.traceSwap`, `Kernel.traceBatch`); with `set_option virtual_subst.trace false` it instead reduces
`Kernel.decide?` once, under the plan of the run's elimination order
(`decideLit_correct`). The reifier's equivalence transports the result to the
goal. If the prenex eliminator leaves one quantifier and no symbolic parameter,
the residual is handed to `rcf`: the kernel reduces `RCF.check`, which repeats
the elimination under the run's plan and checks the `rcf` certificate for the
residual (`RCF.checkLit_sound`). With
`(mode := .certificate)` the reference producer proposes a simplified output
for every quantifier of the prenex form, and the kernel reduces
`Kernel.decideCert`, which replays each elimination and accepts a proposal
only if it is sign-equivalent to the exact output (`decideCert_correct`).
With `(mode := .refute)` a universal sentence is proved by the reference
refutation of its negated matrix, which the kernel checks by reducing
`Kernel.refuteSentence` (`refuteSentence_correct`). A closed computation of `false` is reported
and leaves the goal open.
-/

namespace Hex.VirtualSubst.Tactic

open Lean Meta Elab Tactic
open Hex.RealFormula
open Hex.VirtualSubst.Meta

/-- Proof routes: exact reflection, a checked certificate for the prenex form,
or a checked refutation of the negated matrix of a universal sentence. -/
inductive Mode where
  | reflect
  | certificate
  | refute
  deriving DecidableEq, Repr

/-- Options of `virtual_subst`: the proof route, the eliminator budget, and the
limits of the certificate and refutation producers. -/
structure Config where
  /-- The proof route. -/
  mode : Mode := .reflect
  /-- Test points of one elimination, checked before any substitution (`Budget.maxSteps`). -/
  maxSteps : Nat := 100000
  /-- Nodes the formula produced by one elimination may have (`Budget.maxNodes`). -/
  maxNodes : Nat := 1000000
  /-- Polynomial terms, over all atom occurrences, the formula produced by one
  elimination may have (`Budget.maxTerms`). -/
  maxTerms : Nat := 1000000
  /-- Rows of the sign truth table the certificate checker may replay per
  quantifier. Above it the producer proposes the exact output, which needs no
  table. The default `3^5` keeps the kernel replay of every certificate probe
  goal under a quarter of a second; `3^6` rows already take 2.7 s on one. -/
  maxReplay : Nat := 243
  /-- Nodes the refutation producer may build. -/
  maxSearch : Nat := 100000
  /-- Eliminate a prefix block of like quantifiers in ranked order, falling
  back to the reified order when that does not finish. -/
  reorder : Bool := true

/-- Elaborate the `optConfig` syntax of `virtual_subst` into a `Config`. -/
declare_config_elab elabConfig Config

/-- When the prenex route eliminates every quantifier and the closed result is true, whether
its kernel obligations are closed one elimination step or Gauss batch at a time
(`traceDecide`), rather than by one reduction of `Kernel.decide?` over the whole elimination.
The option does not affect a residual handed to `rcf`. On by default. -/
register_option virtual_subst.trace : Bool := {
  defValue := true
  descr := "close the prenex route's kernel obligations one elimination step at a time, \
    each step's exchange and elimination an equation between literals, rather than by one \
    replay of the whole elimination"
}

/-- The eliminator `Budget` of a configuration: its step, node and term limits and
its `reorder` flag. -/
def Config.budget (cfg : Config) : Budget :=
  { maxSteps := cfg.maxSteps, maxNodes := cfg.maxNodes, maxTerms := cfg.maxTerms,
    reorder := cfg.reorder }

/-- The source binder of an output coordinate, or the coordinate's number when no binder is
recorded for it. -/
def coordinateName (r : Reify.Result) (i : Nat) : MessageData :=
  match r.prefixMap[i]? with
  | some (id, _) =>
    match r.binders.find? (·.id == id) with
    | some b => m!"`{b.name}`"
    | none => m!"coordinate {i}"
  | none => m!"coordinate {i}"

/-- A prenex-route decline reason as a message, naming the offending coordinate by its source
binder (or by its number, as `coordinateName` does) and the budget limits involved, where the
reason has them. -/
def describe (r : Reify.Result) (b : Budget) : Reason → MessageData
  | .degreeExceeded i d bound =>
      m!"degreeExceeded: {coordinateName r i} has degree {d}, above the quadratic bound {bound}"
  | .pivotBudget i d =>
      m!"pivotBudget: {coordinateName r i} has degree {d} and a Gauss pivot, but every pivot's \
        estimated work exceeds what remains of maxTerms = {b.maxTerms} or its result exceeds \
        maxNodes = {b.maxNodes} or maxTerms = {b.maxTerms}"
  | .malformed => m!"malformed list-form input"
  | .stepBudget => m!"stepBudget: more than maxSteps = {b.maxSteps} test points"
  | .nodeBudget => m!"nodeBudget: the eliminated formula built so far exceeds maxNodes = {b.maxNodes}"
  | .termBudget => m!"termBudget: the eliminated formula built so far exceeds maxTerms = {b.maxTerms}"
  | .sizeEstimate => m!"sizeEstimate: every binder of the block is estimated to exceed \
      maxNodes = {b.maxNodes} or maxTerms = {b.maxTerms} when eliminated"
  | .certificateRejected => m!"certificateRejected: a proposed output disagrees with the exact \
      elimination"
  | reason => m!"{repr reason}"

/-- A nested-route decline. Its coordinates count the binders enclosing a
subformula, so a degree refusal names the depth of the eliminated binder. -/
def describeNested (r : Reify.Result) (b : Budget) : Reason → MessageData
  | .degreeExceeded i d bound =>
      m!"degreeExceeded: the binder at depth {i} has degree {d}, above the quadratic bound {bound}"
  | .pivotBudget i d =>
      m!"pivotBudget: the binder at depth {i} has degree {d} and a Gauss pivot, but every \
        pivot's estimated work exceeds what remains of maxTerms = {b.maxTerms} or its result \
        exceeds maxNodes = {b.maxNodes} or maxTerms = {b.maxTerms}"
  | reason => describe r b reason

/-- What a successful run reports. -/
structure Report where
  /-- The route that closed the goal, such as `reflect (nested)` or `certificate`. -/
  route : String
  /-- The number of free real locals universally closed. -/
  parameters : Nat
  /-- The number of binders of the reified formula. -/
  binders : Nat
  /-- The reported node count, by route: the kernel tree of the input scoped formula on
  the nested route, the input prenex matrix or the residual handed to `rcf` on the prenex
  route, the sum over the proposed outputs on the certificate route, and `0` on the refutation
  route. -/
  nodes : Nat

/-- Real local constants occurring in the given expressions, in context order.
Local definitions are expected to have been unfolded. -/
def realParameters (es : Array Expr) : MetaM (Array Expr) := do
  let fvars := (es.foldl collectFVars {}).fvarSet
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    -- A hypothesis is never real, and unifying its type with `ℝ` can unfold it at length.
    if ← isProp d.type then continue
    -- Unify before the occurrence test: unifying an unused local's type can assign
    -- metavariables that a later local's type needs.
    unless ← isDefEq d.type (mkConst ``Real) do continue
    if fvars.contains d.fvarId then out := out.push d.toExpr
  return out

/-- The locals of the context occurring in `e`, as `x : type`, in context order. -/
def localsIn (e : Expr) : MetaM (Array MessageData) := do
  let fvars := (collectFVars {} e).fvarSet
  let mut locals := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && fvars.contains d.fvarId then
      locals := locals.push m!"{d.toExpr} : {d.type}"
  return locals

/-- The dense coefficients the translation of a residual to RCF's polynomials
allocates: one per power up to each term's exponent, for every term. -/
def denseCount : Hex.VirtualSubst.Formula → Nat
  | .atom p _ => p.foldl (fun n t => n + t.1.foldl max 0 + 1) 0
  | .tt | .ff => 0
  | .not p => denseCount p
  | .and p q | .or p q | .iff p q => denseCount p + denseCount q

/-- The dense coefficients of one atom polynomial, as `denseCount` counts them. -/
def atomDense (p : ListPoly) : Nat := p.foldl (fun n t => n + t.1.foldl max 0 + 1) 0

/-- `denseCount` of one node, added to `n`. -/
def addDense (n : Nat) : Hex.VirtualSubst.Formula → Nat
  | .atom p _ => n + atomDense p
  | _ => n

/-- Folding `addDense` over a formula from `b` adds the formula's `denseCount` to `b`. -/
theorem fold_denseCount (b : Nat) (φ : Hex.VirtualSubst.Formula) :
    Hex.VirtualSubst.Formula.fold addDense b φ = b + denseCount φ := by
  induction φ generalizing b <;>
    simp only [Hex.VirtualSubst.Formula.fold, addDense, denseCount, atomDense, *] <;> omega

/-- `denseCount`, recursing natively to depth `k` and walking the subformulas below it
(`denseCut_eq`). -/
def denseCut : Nat → @& Hex.VirtualSubst.Formula → Nat
  | 0, φ => Hex.VirtualSubst.Formula.walk addDense 0 [φ]
  | _ + 1, .atom p _ => atomDense p
  | _ + 1, .tt | _ + 1, .ff => 0
  | k + 1, .not p => denseCut (k + 1) p
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => denseCut k p + denseCut k q

/-- `denseCut k` computes `denseCount` for every native recursion depth `k`. -/
theorem denseCut_eq : ∀ (k : Nat) (φ : Hex.VirtualSubst.Formula), denseCut k φ = denseCount φ
  | 0, φ => by
    rw [denseCut, Hex.VirtualSubst.Formula.walk_single, fold_denseCount, Nat.zero_add]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by rw [denseCut, denseCut_eq (k + 1) p, denseCount]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    rw [denseCut, denseCut_eq k p, denseCut_eq k q, denseCount]

/-- `denseCount` at bounded native stack (`denseCount_eq_denseCountImpl`). -/
@[inline] def denseCountImpl (φ : Hex.VirtualSubst.Formula) : Nat := denseCut 64 φ

/-- `denseCount` is compiled as the bounded-stack `denseCountImpl`. -/
@[csimp] theorem denseCount_eq_denseCountImpl : @denseCount = @denseCountImpl := by
  funext φ; exact (denseCut_eq 64 φ).symm

/-- The limit on the dense coefficient count of a residual handed to `rcf`, the
uninterruptible-evaluation guard `Hex.Reflect.denseLimit` of the `maxHeartbeats` option
(`Hex.RealFormula.Reify.denseLimit`). A
residual past it is declined by name: `virtual_subst` reports the decline, and the `rcf` front
end goes on to its other methods. -/
def denseGuard : CoreM Nat := Hex.RealFormula.Reify.denseLimit

/-- Prove `target` from the selected hypotheses by exact reflection. A false closed
computation refutes the goal only when no hypothesis of the local context is left out; the
hypotheses left out are `dropped?`, by default every one that is not selected, and when there
are any the goal is reported undecided, naming them. -/
def prove (cfg : Config) (stx : Syntax) (target : Expr) (hyps : Array Expr)
    (dropped? : Option (Array Hex.RealFormula.Reify.Dropped) := none) :
    MetaM (Expr × Report) := do
  let target ← Reify.unfoldLets (← instantiateMVars target)
  let hypTypes ← hyps.mapM fun h => do Reify.unfoldLets (← instantiateMVars (← inferType h))
  let params ← realParameters (hypTypes.push target)
  let body ← hypTypes.foldrM (fun t b => mkArrow t b) target
  let source ← mkForallFVars params body
  if source.hasFVar then
    let locals ← localsIn source
    throwError "virtual_subst: the goal depends on a local that is neither real nor a selected \
      hypothesis: {MessageData.joinSep locals.toList ", "}"
  let r ← Reify.reify! source (config := { reference := stx })
  let budget := cfg.budget
  let ρ := mkApp (mkConst ``Fin.elim0 [1]) (mkConst ``Real)
  let rhs ← mkAppM ``Option.some #[mkConst ``Bool.true]
  let iff := mkApp r.proof ρ
  let finish (route : String) (lhs : Expr) (sentence : Expr → Expr) (nodes : Nat) := do
    let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence hEq]) source
    return (mkAppN closed (params ++ hyps),
      ⟨route, params.size, r.binders.size, nodes⟩)
  let falseVerdict : MetaM (Expr × Report) := do
    let unselected := m!"it is not selected: `virtual_subst [h₁, …]` uses only the listed \
      hypotheses"
    let dropped ← match dropped? with
      | some ds => pure ds
      | none => do
        -- A hypothesis counts as selected when a selected proof has its type, as for `h`
        -- selected through a term `id h`.
        let hypSet : Std.HashSet Expr := hyps.foldl (·.insert ·) {}
        let typeSet : Std.HashSet Expr := hypTypes.foldl (·.insert ·) {}
        let mut selected := #[]
        for d in ← getLCtx do
          if hypSet.contains d.toExpr ||
              typeSet.contains (← Reify.unfoldLets (← instantiateMVars d.type)) then
            selected := selected.push d.fvarId
        Hex.RealFormula.Reify.dropAll unselected (skip := selected)
    if let some msg ← Hex.RealFormula.Reify.undecided? "virtual_subst"
        m!"the closed computation is false" dropped then
      throwError msg
    throwError "virtual_subst: the closed computation is false; the goal is not proved \
      (a false verdict is diagnostic only)"
  if cfg.mode == .certificate then
    let parts ← mkAppM ``kernelParts #[r.formula]
    let qs ← mkAppM ``Prod.fst #[parts]
    let φ ← mkAppM ``Prod.snd #[parts]
    let (qsV, φV) := kernelParts r.formulaValue
    let rows := cfg.maxReplay
    let some cert ← produceEIO (← tickEIO) 0 qsV φV budget rows
      | match ← qeEIO (← tickEIO) 0 qsV φV { budget with reorder := false } with
        | .residual _ _ reason =>
          throwError "virtual_subst: {describe r budget reason}; the certificate producer declined"
        | .success _ => throwError "virtual_subst: the certificate producer declined; \
            the default reflection route (omit `mode`) may succeed"
    match ← decideCertEIO (← tickEIO) qsV φV cert budget rows with
    | some false => return ← falseVerdict
    | none =>
      let why := match Kernel.failure 0 qsV φV cert budget rows with
        | some (_, .replayBudget) =>
          m!"replayBudget: a sign table exceeds maxReplay = {rows} rows; use the default \
            reflection route (omit `mode`), or raise `maxReplay`"
        | some (_, reason) => describe r budget reason
        | none => m!"certificateRejected"
      throwError "virtual_subst: {why}; the certificate is not accepted"
    | some true =>
    let certE := quoteList (mkConst ``Proposal) (cert.map quoteProposal)
    let lhs := mkApp5 (mkConst ``Kernel.decideCert) qs φ certE (quoteBudget budget) (mkNatLit rows)
    return ← finish "certificate" lhs
      (fun h => mkApp6 (mkConst ``decideCert_correct) r.formula certE (quoteBudget budget)
        (mkNatLit rows) h ρ)
      (cert.foldl (· + Formula.nodeCount ·.output) 0)
  if cfg.mode == .refute then
    let parts ← mkAppM ``kernelParts #[r.formula]
    let qs ← mkAppM ``Prod.fst #[parts]
    let φ ← mkAppM ``Prod.snd #[parts]
    let (qsV, φV) := kernelParts r.formulaValue
    unless qsV.all (· == .forallReal) do
      throwError "virtual_subst: the refutation route needs a universal sentence"
    let some ref ← produceRefuteEIO (← tickEIO) budget qsV.length (expand [nnf false φV])
        cfg.maxSearch
      | throwError "virtual_subst: no refutation found within maxSearch = {cfg.maxSearch} \
          nodes; the sentence may be false or an elimination declined"
    unless ← refuteSentenceEIO (← tickEIO) qsV φV ref budget do
      throwError "virtual_subst: certificateRejected: the produced refutation is not accepted \
        (implementation failure)"
    let refE := quoteRefutation ref
    let lhs := mkApp4 (mkConst ``Kernel.refuteSentence) qs φ refE (quoteBudget budget)
    let rhs := mkConst ``Bool.true
    let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let sentence := mkApp5 (mkConst ``refuteSentence_correct) r.formula refE (quoteBudget budget)
      hEq ρ
    let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence]) source
    return (mkAppN closed (params ++ hyps), ⟨"refute", params.size, r.binders.size, 0⟩)
  -- Nested route: eliminate each quantified subformula over the variables in scope.
  let tree ← mkAppM ``toTree #[r.scopedFormula]
  let treeV := toTree r.scopedValue
  let nestedReason ← match ← nestedValEIO (← tickEIO) 0 treeV budget with
    | .success (_, v) =>
      unless v do return ← falseVerdict
      return ← finish "reflect (nested)" (mkApp2 (mkConst ``Kernel.decideTree) tree (quoteBudget budget))
        (fun h => mkApp4 (mkConst ``decideScoped_correct) r.scopedFormula
          (quoteBudget budget) h ρ)
        treeV.nodeCount
    | .declined reason => pure reason
  -- Prenex route, whose residuals name the source binder of a failing coordinate.
  -- The parts are literals computed once by `hp`, and the kernel replays the
  -- elimination order the compiled run took.
  let (hp, qs, φ, qsV, φV) ← literalParts r.formula (kernelParts r.formulaValue)
  -- A decline is returned, so that a ranked order can fall back to the reified one.
  let prenex (budget : Budget) : MetaM (Except MessageData (Expr × Report)) := do
    let (outcome, steps) ← qeTraced 0 qsV φV budget
    match outcome with
    | .residual pre ψ reason =>
      let shown := String.intercalate " " (pre.map fun | .existsReal => "∃" | .forallReal => "∀")
      let decline (why : MessageData) : Except MessageData (Expr × Report) :=
        .error m!"virtual_subst: {describe r budget reason}; residual prefix `{shown}`. \
          The nested route also declined: {describeNested r budget nestedReason}. \
          The rcf fallback declined: {why}."
      -- A one-quantifier residual without symbolic parameters goes to `rcf`.
      let [q] := pre
        | return decline m!"it needs exactly one remaining quantifier"
      -- The translation to dense polynomials allocates `e + 1` coefficients for an
      -- exponent `e` in one step, which no heartbeat check interrupts.
      let guard ← denseGuard
      unless denseCount ψ ≤ guard do
        return decline
          m!"dense residual coefficients (uninterruptible-evaluation guard) exceeded: \
            limit {guard}, requested {denseCount ψ}; {Hex.Reflect.denseRemedy}"
      let some u := RealFormula.Kernel.Body.decode 1 ψ
        | return decline m!"the residual matrix is malformed"
      let s := RCF.sentence q u
      let some built ← (Hex.RCF.build?EIO (← tickEIO) s : EIO Exception _)
        | return decline m!"rcf certificate construction failed"
      unless built.verdict do return .ok (← falseVerdict)
      let cert ← Hex.RCF.Reify.certificateExpr built.certificate
      let plan ← planOf 0 qsV steps
      let lhs := mkApp5 (mkConst ``RCF.check) qs φ (quoteBudget budget) cert plan
      let rhs := mkConst ``Bool.true
      let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
      let sentence ← mkAppM ``RCF.checkLit_sound #[hp, hEq, ρ]
      let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence]) source
      return .ok (mkAppN closed (params ++ hyps),
        ⟨"reflect (prenex) + rcf", params.size, r.binders.size, Formula.nodeCount ψ⟩)
    | .success ψ =>
      unless Kernel.evalClosed ψ do return .ok (← falseVerdict)
      if virtual_subst.trace.get (← getOptions) then
        let (_, items) ← traceItems 0 budget qsV φV outcome steps.toList
        let (h, _, ψ) ← traceProof 0 qsV φV budget items
        let ψE := quoteFormula ψ
        let hc ← addClosedProof
          (← mkEq (mkApp (mkConst ``Kernel.evalClosed) ψE) (mkConst ``Bool.true))
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let sentence := mkAppN (mkConst ``traceDecide) #[r.formula, qs, φ, ψE, hp, h, hc, ρ]
        let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence]) source
        return .ok (mkAppN closed (params ++ hyps),
          ⟨"reflect (prenex)", params.size, r.binders.size, Formula.nodeCount φV⟩)
      let plan ← planOf 0 qsV steps
      let lhs := mkApp4 (mkConst ``Kernel.decide?) qs φ (quoteBudget budget) plan
      return .ok (← finish "reflect (prenex)" lhs
        (fun h => mkAppN (mkConst ``decideLit_correct)
          #[r.formula, qs, φ, quoteBudget budget, plan, hp, h, ρ])
        (Formula.nodeCount φV))
  match ← prenex budget with
  | .ok res => return res
  | .error why =>
    unless budget.reorder do throwError why
    match ← prenex { budget with reorder := false } with
    | .ok res => return res
    | .error why' =>
      -- The retry's own reason, when it differs, can name a different obstruction.
      if (← why.toString) == (← why'.toString) then throwError why
      throwError m!"{why}\nWith the reified elimination order (reorder := false): {why'}"

/-- Prove `target` from `hyps` by a Positivstellensatz refutation of its negated matrix
(`Psatz.produceEIO`, with `Core.checkSystem` between steps), which the kernel checks by reducing
`Kernel.refuteSentence`. The goal must
be a universal sentence once its free real locals are closed. -/
def provePsatz (stx : Syntax) (target : Expr) (hyps : Array Expr)
    (opts : Psatz.Options := {}) : MetaM Expr := do
  let target ← Reify.unfoldLets (← instantiateMVars target)
  let hypTypes ← hyps.mapM fun h => do Reify.unfoldLets (← instantiateMVars (← inferType h))
  let params ← realParameters (hypTypes.push target)
  let body ← hypTypes.foldrM (fun t b => mkArrow t b) target
  let source ← mkForallFVars params body
  if source.hasFVar then
    let locals ← localsIn source
    throwError "psatz: the goal depends on a local that is neither real nor a selected \
      hypothesis: {MessageData.joinSep locals.toList ", "}"
  let r ← Reify.reify! source (config := { reference := stx })
  let budget : Budget := {}
  let parts ← mkAppM ``kernelParts #[r.formula]
  let qs ← mkAppM ``Prod.fst #[parts]
  let φ ← mkAppM ``Prod.snd #[parts]
  let (qsV, φV) := kernelParts r.formulaValue
  unless qsV.all (· == .forallReal) do
    throwError "psatz: the goal is not a universal sentence"
  let tick ← Reify.tickEIO "psatz"
  let ref ← match ← Psatz.produceEIO tick qsV.length (expand [nnf false φV]) opts with
    | .ok ref => pure ref
    | .error d => throwError "psatz: {d.message}; no Positivstellensatz certificate\n\
        Other methods may still apply: `rcf` tries them in turn."
  unless ← refuteSentenceEIO tick qsV φV ref budget do
    throwError "psatz: the produced refutation is not accepted (implementation failure)"
  let refE := quoteRefutation ref
  let lhs := mkApp4 (mkConst ``Kernel.refuteSentence) qs φ refE (quoteBudget budget)
  let rhs := mkConst ``Bool.true
  let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
  let ρ := mkApp (mkConst ``Fin.elim0 [1]) (mkConst ``Real)
  let sentence := mkApp5 (mkConst ``refuteSentence_correct) r.formula refE (quoteBudget budget)
    hEq ρ
  let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[mkApp r.proof ρ, sentence]) source
  return mkAppN closed (params ++ hyps)

/-- Prove a real-arithmetic goal by quadratic virtual substitution. Free real
locals are universally closed; hypotheses are used only when listed. -/
syntax (name := virtualSubst) "virtual_subst" optConfig (" [" term,* "]")? : tactic

/-- As `virtual_subst`, also reporting the route and sizes. -/
syntax (name := virtualSubstQ) "virtual_subst?" optConfig (" [" term,* "]")? : tactic

/-- Run `virtual_subst` or `virtual_subst?`: elaborate the configuration and the
selected hypotheses, close the main goal with `prove`, and, when `report` holds,
suggest the plain `virtual_subst` call and log the route and sizes. -/
def run (stx : Syntax) (report : Bool) : TacticM Unit := withMainContext do
  let cfg ← elabConfig stx[1]
  let hyps ← if stx[2].isNone then pure #[] else
    stx[2][1].getSepArgs.mapM fun t => elabTerm t none
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let (proof, rep) ← prove cfg stx target hyps
  let some proof ← Reify.statedAs? proof target
    | throwError "virtual_subst: assembled proof has the wrong type (implementation failure)"
  goal.assign proof
  replaceMainGoal []
  if report then
    let plain := mkNode ``virtualSubst #[Lean.mkAtom "virtual_subst", stx[1], stx[2]]
    Meta.Tactic.TryThis.addSuggestion stx plain
    logInfo m!"route: {rep.route}; {rep.parameters} parameter(s) closed, \
      {rep.binders} binder(s), {rep.nodes} node(s)"

/-- The `virtual_subst` tactic. -/
@[tactic virtualSubst] def evalVirtualSubst : Tactic := fun stx => run stx false
/-- The `virtual_subst?` tactic: `virtual_subst`, also reporting the route and sizes. -/
@[tactic virtualSubstQ] def evalVirtualSubstQ : Tactic := fun stx => run stx true

end Hex.VirtualSubst.Tactic
