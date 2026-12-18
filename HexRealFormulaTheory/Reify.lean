/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexRealFormulaTheory.Reify.Assemble

public meta section

/-! Shared polynomial-formula reification with a valuation-parametric equivalence. -/

namespace Hex.RealFormula.Reify

open Lean Meta Qq

/-- `Core.checkSystem name` as an `EIO` action at the current context: the `tick` passed to a
compiled solver's `EIO` entry point (see `SPEC/benchmarking.md`, "Compiled solvers called from
tactics"). The action runs `checkSystem` directly at the captured context and state
reference, as the `MetaM` tick did, without `CoreM.run`'s setup. -/
def tickEIO (name : String) : CoreM (EIO Exception Unit) :=
  fun ctx s => pure (Core.checkSystem name ctx s)

/-- Source identities distinguish binders even when their user names coincide. -/
structure Binder where
  id : Nat
  name : Name

/-- A reification result contains closed syntax and proofs over arbitrary free
valuations. Binder metadata contains stable indices, never escaped local constants. -/
structure Result where
  parameters : Array Expr
  binders : Array Binder
  /-- Each entry names a source binder and its normalized kind. Its output
  coordinate is `parameters.size + index`, including copies from iff expansion. -/
  prefixMap : Array (Nat × Quantifier)
  /-- Ring-atom order mapped to parameters followed by source-binder identities. -/
  sealedMap : Array Nat
  scopedFormula : Expr
  formula : Expr
  /-- The executable formula that `scopedFormula` denotes, built alongside it.
  Consumers compute with this value rather than evaluating `scopedFormula`; a
  proof they build about `scopedFormula` is checked by the kernel, which ties
  the value they computed with to the term. -/
  scopedValue : Scoped parameters.size
  /-- A function from `Fin parameters.size → ℝ` to the source proposition. -/
  source : Expr
  /-- `∀ ρ, Prenex.toProp formula ρ ↔ source ρ`. -/
  proof : Expr
  qf? : Option Expr
  /-- The same contract with QF semantics, available for quantifier-free inputs. -/
  qfProof? : Option Expr
  usage : Reflect.BudgetUsage

/-- The executable prenex formula that `formula` denotes. -/
def Result.formulaValue (r : Result) : Prenex r.parameters.size := r.scopedValue.toPrenex

/-- Structured declines carry the caller's source location. -/
structure Diagnostic where
  reference : Syntax
  reason : Error

/-- The diagnostic text of a decline. -/
def Error.toMessageData : Error → MessageData
  | .unsupported source reason => m!"{reason}{indentExpr source}"
  | .budget reason => reason.toMessageData
  | .exceeded name limit consumed requested =>
      m!"{name} exceeded: limit {limit}, consumed {consumed}, requested {requested}"
  | .providerDeclined reason _ _ => reason.toMessageData
  | .providerFailure reason _ => reason.toMessageData
  | .providerConditions cs => m!"ring provider returned {cs.size} undischarged conditions"
  | .internal reason => m!"proof reconstruction failed: {reason}"

private structure Universal where
  source : Expr
  proof : Expr
  qfProof? : Option Expr

private def universalAt (params : Array Expr) (source : Expr) (r : ScopedResult)
    (ρ : Expr) : ReifyM Universal := do
  let n := params.size
  let values ← (Array.range n).mapM fun i => do pure (mkApp ρ (← quoteFin n i))
  let sourceSchema ← mkLambdaFVars params source
  let proofSchema ← mkLambdaFVars params r.proof
  let valuationSchema ← mkLambdaFVars params (← valuation params)
  let sourceAt := mkAppN sourceSchema values
  let proofAt := mkAppN proofSchema values
  let valuationAt := mkAppN valuationSchema values
  let hv ← prove (← mkEq valuationAt ρ) (← `(tactic| funext i; fin_cases i <;> rfl))
  let h := mkAppN (mkConst ``Scoped.transport) #[mkNatLit n, r.expr, valuationAt, ρ, sourceAt, hv, proofAt]
  let hn ← mkAppM ``Scoped.toPrenex_correct #[r.expr, ρ]
  let proof ← mkLambdaFVars #[ρ] (← mkAppM ``Iff.trans #[hn, h])
  let qfProof? ← r.qfEq?.mapM fun hqf => do
    -- `Scoped.iff` is a constructor and `QF.iff` an expansion, so relate the two
    -- interpretations by `Scoped.toQF?_correct`, from the equation assembly built
    -- alongside the QF syntax.
    let hq ← mkAppM ``Scoped.toQF?_correct #[hqf, ρ]
    mkLambdaFVars #[ρ] (← mkAppM ``Iff.trans #[hq, h])
  return ⟨← mkLambdaFVars #[ρ] sourceAt, proof, qfProof?⟩

private def universal (params : Array Expr) (source : Expr) (r : ScopedResult) : ReifyM Universal := do
  let state ← get
  let n : Q(ℕ) := toExpr params.size
  let outcome ← liftM <| withLocalDeclD `ρ q(Fin $n → ℝ) fun ρ =>
    ((universalAt params source r ρ).run state).run
  match outcome with
  | .error e => abort e
  | .ok (u, state) => set state; return u

/-- Reflect the collected tree: check the formula-node guard, reify every atom in one ring
batch, and assemble the formula and its equivalence with the source. -/
private def finish (params : Array Expr) (source : Expr) (tree : Tree) : ReifyM Result := do
  checkNodes tree.nodeCount
  let state ← get
  let allCoords := params ++ state.binders
  let budget := state.budget.initial
  let ringConfig := { state.config.ring with budget }
  let (outcome, conditions) ← Reflect.run (do
    let outcome ← Reflect.ringBatch state.inputs .lex ringConfig
    pure (outcome, ← Reflect.conditions)) ringConfig
  let batch ← match outcome with
    | .success b _ => pure b
    | .declined reason usage => abort (.providerDeclined reason usage conditions)
    | .failure reason => abort (.providerFailure reason conditions)
    | .notApplicable => abort (.unsupported source "no ring provider applies")
  unless conditions.isEmpty do abort (.providerConditions conditions)
  for dimension in Reflect.BudgetDimension.all do
    charge dimension (batch.usage.get dimension)
  let coordIndex := indexMap allCoords
  let sealedMap ← batch.sealed.atoms.mapM fun atom => do
    unless atom.isFVar do
      abort (.unsupported atom "opaque ring atoms are not declared real coordinates")
    match coordIndex[atom]? with
    | some i => pure i
    | none => abort (.unsupported atom "ring atom belongs to a different binder scope")
  let r ← assemble batch params tree
  if r.expr.hasFVar || r.expr.hasMVar then
    abort (.internal "reified syntax contains an escaped local constant or metavariable")
  let ⟨k, value⟩ := r.value
  let value : Scoped params.size ← if h : k = params.size then pure (h ▸ value) else
    abort (.internal "the reified formula's scope differs from the parameters")
  let u ← universal params source r
  let u : Universal := {
    source := ← instantiateMVars u.source
    proof := ShareCommon.shareCommon (← instantiateMVars u.proof)
    qfProof? := ← u.qfProof?.mapM fun h => return ShareCommon.shareCommon (← instantiateMVars h) }
  if u.proof.hasFVar || u.source.hasFVar then
    abort (.unsupported source "equivalence depends on an undeclared parameter or local hypothesis")
  if u.proof.hasMVar || u.source.hasMVar || u.qfProof?.any (·.hasMVar) then
    abort (.internal "the returned equivalence contains a metavariable")
  let binders ← state.binders.mapIdxM fun id x => do
    pure { id, name := (← x.fvarId!.getDecl).userName : Binder }
  return {
    parameters := params, binders, prefixMap := tree.prefix false, sealedMap
    scopedFormula := r.expr, scopedValue := value, formula := ← mkAppM ``Scoped.toPrenex #[r.expr]
    source := u.source, proof := u.proof, qf? := r.qf?, qfProof? := u.qfProof?
    usage := (← get).budget.consumed }

/-- Reify a real proposition over the explicitly ordered real parameters.
Selected local hypotheses become visible antecedents; no other hypothesis is used.
All atom differences are reflected together after scope-aware collection. The
returned equivalences are not kernel-checked here: a consumer checks the one it
uses as part of the theorem it builds. -/
def reify (source : Expr) (parameters : Array Expr := #[]) (assumptions : Array Expr := #[])
    (config : Config := {}) : MetaM (Except Diagnostic Result) := do
  let action : ReifyM Result := do
    let source ← instantiateMVars source
    if source.hasMVar then abort (.unsupported source "unresolved source metavariable")
    unless ← isProp source do abort (.unsupported source "expected a proposition")
    let mut seen : Std.HashSet Expr := {}
    for p in parameters do
      unless p.isFVar && !seen.contains p do
        abort (.unsupported p "parameters must be distinct declared real local constants")
      seen := seen.insert p
      if (← p.fvarId!.getDecl).isLet then
        abort (.unsupported p "parameters must be local constants, not local definitions")
      unless ← isDefEq (← inferType p) (mkConst ``Real) do
        abort (.unsupported p "parameters must have type Real")
    let mut proposition := source
    for h in assumptions.reverse do
      let type ← instantiateMVars (← inferType h)
      if type.hasMVar then abort (.unsupported h "unresolved metavariable in a selected assumption")
      unless ← isProp type do abort (.unsupported h "selected assumption is not a proof")
      proposition ← mkArrow type proposition
    for h : i in [:parameters.size] do place parameters[i] i
    collect proposition parameters (finish parameters proposition)
  let outcome ← (action.run { config, budget := .ofBudget config.ring.budget }).run
  return match outcome with
    | .ok (result, _) => .ok result
    | .error reason => .error ⟨config.reference, reason⟩

/-- Elaborator-facing entry point, reporting a structured decline at the supplied source location. -/
def reify! (source : Expr) (parameters : Array Expr := #[]) (assumptions : Array Expr := #[])
    (config : Config := {}) : MetaM Result := do
  match ← reify source parameters assumptions config with
  | .ok result => return result
  | .error diagnostic =>
    throwErrorAt diagnostic.reference "real-formula: {diagnostic.reason.toMessageData}"

/-- A propositional hypothesis of the local context that a decision procedure did not use, and
why. A false verdict reached without it does not refute the goal. -/
structure Dropped where
  hyp : Expr
  reason : MessageData

/-- The propositional hypotheses of the local context other than `skip`, split into those that
reify quantifier-free over `params`, in context order, and the dropped rest. A local definition
or an implementation detail is dropped; auxiliary declarations, such as the declaration being
elaborated, are not hypotheses. -/
def contextHyps (params : Array Expr) (skip : Array FVarId := #[]) :
    MetaM (Array Expr × Array Dropped) := do
  let mut used := #[]
  let skip : FVarIdSet := skip.foldl (·.insert ·) {}
  let mut dropped := #[]
  for d in ← getLCtx do
    if d.isAuxDecl || skip.contains d.fvarId || !(← isProp d.type) then continue
    if d.isLet then
      dropped := dropped.push ⟨d.toExpr, m!"local definitions are not used"⟩
      continue
    if d.isImplementationDetail then
      dropped := dropped.push ⟨d.toExpr, m!"implementation details are not used"⟩
      continue
    match ← reify (← instantiateMVars d.type) params with
    | .ok r =>
        if r.qf?.isSome then used := used.push d.toExpr
        else dropped := dropped.push ⟨d.toExpr, m!"it is not quantifier-free"⟩
    | .error e => dropped := dropped.push ⟨d.toExpr, ← addMessageContext e.reason.toMessageData⟩
  return (used, dropped)

/-- Every propositional hypothesis of the local context other than `skip`, local definitions and
implementation details included, dropped for `reason`. -/
def dropAll (reason : MessageData) (skip : Array FVarId := #[]) : MetaM (Array Dropped) := do
  let skip : FVarIdSet := skip.foldl (·.insert ·) {}
  let mut dropped := #[]
  for d in ← getLCtx do
    if d.isAuxDecl || skip.contains d.fvarId || !(← isProp d.type) then continue
    dropped := dropped.push ⟨d.toExpr, reason⟩
  return dropped

/-- The error of `tactic` for a false verdict `verdict` reached without the hypotheses
`dropped`, if any were dropped: the goal is undecided, and each dropped hypothesis is named with
why it was not used. With nothing dropped the verdict is final and the caller reports it. -/
def undecided? (tactic : String) (verdict : MessageData) (dropped : Array Dropped) :
    MetaM (Option MessageData) := do
  if dropped.isEmpty then return none
  let lines ← dropped.mapM fun d => do
    addMessageContext m!"\n{d.hyp} : {← inferType d.hyp}{indentD d.reason}"
  return some m!"{tactic}: could not decide the goal: without the hypotheses it did not use, \
    {verdict}. The goal may hold under them. Not used:{MessageData.joinSep lines.toList ""}"

end Hex.RealFormula.Reify
