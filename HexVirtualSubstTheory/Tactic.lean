/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Meta
public import HexVirtualSubstTheory.Residue
public import HexVirtualSubstTheory.CAD
public meta import HexVirtualSubstTheory.Residue
public meta import HexVirtualSubstTheory.CAD
public meta import HexCADTheory.Tactic
public meta import HexRCF.DecisionCheck
public meta import HexRCF.Reify
public meta import HexVirtualSubstTheory.Soundness
public meta import HexVirtualSubstTheory.Certificate
public meta import HexRealFormulaTheory.Reify
public meta import HexVirtualSubstTheory.Meta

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
and the reifier's equivalence transport the result to the goal. If the prenex
eliminator leaves one quantifier and no symbolic parameter, the residual is
handed to `rcf`: the kernel reduces `RCF.check`, which repeats the elimination
and checks the `rcf` certificate for the residual (`RCF.check_sound`). A
degree refusal with two or more binders left, at most `maxCadVars`, is handed
to `cad` the same way: the kernel reduces `CAD.check`, which repeats the
elimination and checks a `cad` certificate that the residual is true
(`CAD.check_sound`). With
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

open Lean Meta Elab Lean.Elab.Tactic
open Hex.RealFormula
open Hex.VirtualSubst.Meta

/-- Proof routes: exact reflection, a checked certificate for the prenex form,
or a checked refutation of the negated matrix of a universal sentence. -/
inductive Mode where
  | reflect
  | certificate
  | refute
  deriving DecidableEq, Repr

structure Config where
  mode : Mode := .reflect
  maxSteps : Nat := 100000
  maxNodes : Nat := 1000000
  maxTerms : Nat := 1000000
  /-- Rows of the sign truth table the certificate checker may replay per
  quantifier. Above it the producer proposes the exact output, which needs no
  table. The default `3^5` keeps the kernel replay of every certificate probe
  goal under a quarter of a second; `3^6` rows already take 2.7 s on one. -/
  maxReplay : Nat := 243
  /-- Nodes the refutation producer may build. -/
  maxSearch : Nat := 100000
  /-- Largest exponent of a residual handed to `rcf`; the translation to RCF's
  dense polynomials allocates one coefficient per power. -/
  maxDegree : Nat := 1024
  /-- Most binders of a residual handed to `cad`. -/
  maxCadVars : Nat := 3

declare_config_elab elabConfig Config

def Config.budget (cfg : Config) : Budget :=
  { maxSteps := cfg.maxSteps, maxNodes := cfg.maxNodes, maxTerms := cfg.maxTerms }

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
  | .certificateRejected => m!"certificateRejected: a proposed output disagrees with the exact \
      elimination"
  | reason => m!"{repr reason}"

/-- A nested-route decline. Its coordinates count the binders enclosing a
subformula, so a degree refusal names the depth of the eliminated binder. -/
def describeNested (r : Reify.Result) (b : Budget) : Reason → MessageData
  | .degreeExceeded i d bound =>
      m!"degreeExceeded: the binder at depth {i} has degree {d}, above the quadratic bound {bound}"
  | reason => describe r b reason

/-- What a successful run reports. -/
structure Report where
  route : String
  parameters : Nat
  binders : Nat
  nodes : Nat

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
    let nodes ← evalSize size
    let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence hEq]) source
    return (mkAppN closed (params ++ hyps),
      ⟨route, params.size, r.binders.size, nodes⟩)
  let falseVerdict : MetaM (Expr × Report) :=
    throwError "virtual_subst: the closed computation is false; the goal is not proved \
      (a false verdict is diagnostic only)"
  if cfg.mode == .certificate then
    let parts ← mkAppM ``kernelParts #[r.formula]
    let qs ← mkAppM ``Prod.fst #[parts]
    let φ ← mkAppM ``Prod.snd #[parts]
    let (qsV, φV) ← evalParts parts
    let rows := cfg.maxReplay
    let some cert := produce 0 qsV φV budget rows
      | match Kernel.qe 0 qsV φV budget with
        | .residual _ _ reason =>
          throwError "virtual_subst: {describe r budget reason}; the certificate producer declined"
        | .success _ => throwError "virtual_subst: the certificate producer declined; \
            the default reflection route (omit `mode`) may succeed"
    match Kernel.decideCert qsV φV cert budget rows with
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
      (mkNatLit (cert.foldl (· + Formula.nodeCount ·.output) 0))
  if cfg.mode == .refute then
    let parts ← mkAppM ``kernelParts #[r.formula]
    let qs ← mkAppM ``Prod.fst #[parts]
    let φ ← mkAppM ``Prod.snd #[parts]
    let (qsV, φV) ← evalParts parts
    unless qsV.all (· == .forallReal) do
      throwError "virtual_subst: the refutation route needs a universal sentence"
    let some ref := produceRefute budget qsV.length (expand [nnf false φV]) cfg.maxSearch
      | throwError "virtual_subst: no refutation found within maxSearch = {cfg.maxSearch} \
          nodes; the sentence may be false or an elimination declined"
    unless Kernel.refuteSentence qsV φV ref budget do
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
  let nestedReason ← match ← evalNested (mkApp3 (mkConst ``Kernel.nested) (mkNatLit 0) tree
      (quoteBudget budget)) with
    | .success ψ =>
      unless Kernel.evalClosed ψ do return ← falseVerdict
      return ← finish "reflect (nested)" (mkApp2 (mkConst ``Kernel.decideTree) tree (quoteBudget budget))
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
  | .residual pre ψ reason =>
    let shown := String.intercalate " " (pre.map fun | .existsReal => "∃" | .forallReal => "∀")
    let declineAs {α : Type} (fallback : String) (why : MessageData) : MetaM α :=
      throwError "virtual_subst: {describe r budget reason}; residual prefix `{shown}`. \
        The nested route also declined: {describeNested r budget nestedReason}. \
        The {fallback} fallback declined: {why}."
    let decline {α : Type} (why : MessageData) : MetaM α := declineAs "rcf" why
    -- A one-quantifier residual without symbolic parameters goes to `rcf`; a
    -- degree refusal with more binders left goes to `cad`.
    let [q] := pre
      | do
        let decline {α : Type} (why : MessageData) : MetaM α := declineAs "cad" why
        unless reason matches .degreeExceeded .. do
          return ← decline m!"it takes only degree refusals"
        unless pre.length ≤ cfg.maxCadVars do
          return ← decline m!"{pre.length} binders remain, above maxCadVars = {cfg.maxCadVars}"
        let maxFactor := ({} : Hex.Coverings.Budget).degree
        unless CAD.degree ψ ≤ maxFactor do
          return ← decline m!"an atom has total degree {CAD.degree ψ}, above the factor degree \
            budget {maxFactor}"
        let some m := RealFormula.Kernel.Body.decode pre.length ψ
          | decline m!"the residual matrix is malformed"
        let run ← match Hex.CAD.qeRun 0 pre.toArray m Hex.CAD.Cert.certOptions with
          | .ok run => pure run
          | .error e => decline m!"{e}"
        if run.result.formula matches .ff then return ← falseVerdict
        let some cert := Hex.CAD.Cert.exportCert run.problem (.tt : QF 0) run.tree
          | decline m!"certificate export failed (export fuel, degree or determinant budget)"
        unless Hex.CAD.Cert.checkQE ⟨0, pre, ψ, .tt⟩ cert do
          return ← decline m!"the cad certificate is not accepted (implementation failure)"
        let certE := Hex.CAD.Tactic.Quote.cover (← Hex.Coverings.Tactic.Quote.make) cert
        let lhs := mkApp4 (mkConst ``CAD.check) qs φ (quoteBudget budget) certE
        let rhs := mkConst ``Bool.true
        let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
        let sentence := mkApp5 (mkConst ``CAD.check_sound) r.formula (quoteBudget budget) certE
          hEq ρ
        let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence]) source
        return (mkAppN closed (params ++ hyps),
          ⟨s!"reflect (prenex) + cad on residual `{shown}`", params.size, r.binders.size, Formula.nodeCount ψ⟩)
    unless RCF.maxExponent ψ ≤ cfg.maxDegree do
      decline m!"the residual has degree {RCF.maxExponent ψ}, above maxDegree = {cfg.maxDegree}"
    let some u := RealFormula.Kernel.Body.decode 1 ψ
      | decline m!"the residual matrix is malformed"
    let s := RCF.sentence q u
    let some built := Hex.RCF.build? s
      | decline m!"rcf certificate construction failed"
    unless built.verdict do return ← falseVerdict
    unless built.certificate.check s do
      decline m!"the rcf certificate is not accepted (implementation failure)"
    let cert ← Hex.RCF.Reify.certificateExpr built.certificate
    let lhs := mkApp5 (mkConst ``RCF.check) qs φ (quoteBudget budget) (mkNatLit cfg.maxDegree) cert
    let rhs := mkConst ``Bool.true
    let hEq ← addClosedProof (← mkEq lhs rhs) (← mkEqRefl rhs)
    let sentence := mkApp6 (mkConst ``RCF.check_sound) r.formula (quoteBudget budget)
      (mkNatLit cfg.maxDegree) cert hEq ρ
    let closed ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[iff, sentence]) source
    return (mkAppN closed (params ++ hyps),
      ⟨"reflect (prenex) + rcf", params.size, r.binders.size, Formula.nodeCount ψ⟩)
  | .success ψ =>
    unless Kernel.evalClosed ψ do return ← falseVerdict
  let lhs := mkApp3 (mkConst ``Kernel.decide?) qs φ (quoteBudget budget)
  finish "reflect (prenex)" lhs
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
    logInfo m!"route: {rep.route}; {rep.parameters} parameter(s) closed, \
      {rep.binders} binder(s), {rep.nodes} node(s)"

@[tactic virtualSubst] def evalVirtualSubst : Tactic := fun stx => run stx false
@[tactic virtualSubstQ] def evalVirtualSubstQ : Tactic := fun stx => run stx true

end Hex.VirtualSubst.Tactic
