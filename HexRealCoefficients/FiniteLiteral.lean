/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public meta import HexRealCoefficients.FieldLiteral
public meta import HexRealCoefficients.FiniteIndex
public meta import HexRealCoefficients.ReplayCells
public meta section
/-! Meta-level production and kernel checking of frozen finite cell evidence
over a fixed field. `build` produces frozen fixed-field cell evidence and can
retain a false verdict. `checkCore` kernel-checks supplied evidence and proves
the quantified formula when the fold returns true, or refutes it when the fold
returns false. `check` wraps that replay, `refute` reports a false verdict only
once its refutation replays, and `prove` combines production and replay. All
restore caller state on failure. The caller authenticates the source identities
and original divisors.
-/

namespace Hex.RCF.RealCoefficients.FiniteLiteral
open Hex Lean Meta Qq

/-- Produce a frozen complete envelope for either verdict. Original divisor
coordinates can be included among the requested sign keys. False results are
retained as diagnostic certificates; this operation emits no goal proof. -/
meta def build {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    [ZPoly.CheckedIrreducible p] {n : Nat}
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := []) :
    MetaM (FieldBuild.Result p s hw hp Unit (n + 1)) := do
  let query := RepresentationSpecialize.polynomial values
  FieldLiteral.produceRefining values formula quantifier extraSignKeys
    (fun data => unless FieldCells.check data.signs () query formula data.radical
        data.isolation data.rootSigns do
      throwError "rcf: finite real-cell certificate failed replay")
  -- No `required` keys: the cell keys `FieldCells.keys query formula` are among the keys
  -- `produceRefining`'s own production builds its table over, so the table records each
  -- (`FieldBuild.buildTable_lookup`), and checking them again would compare every key with
  -- every entry for nothing. The kernel replays the certificate in any case.

/-- Quote frozen finite real-cell evidence without invoking a producer or
requiring an irreducibility instance. Expected inputs are independent of the
candidate. With `value` true the result proves the quantified formula; with
`value` false it proves its negation. The caller authenticates source
identities and original divisors. -/
private meta def checkCore {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) (value : Bool := true) :
    MetaM Expr := do
  let certificate ← FieldLiteral.resultExpr pExpr rootExpr formulaExpr formula data
  let radical ← mkAppM ``FieldBuild.Result.radical #[certificate]
  let isolation ← mkAppM ``FieldBuild.Result.isolation #[certificate]
  let rows ← mkAppM ``FieldBuild.Result.rootSigns #[certificate]
  let signs ← mkAppM ``FieldBuild.Result.signs #[certificate]
  let queryExpr ← mkAppM ``RepresentationSpecialize.polynomial #[valuesExpr]
  let index := LiteralSign.Index.build data.signs.entries.toArray Field.keyOrder
  let routing ← mkAppOptM ``Field.keyOrder #[some pExpr,some rootExpr]
  let quotedIndex := FieldLiteral.indexExpr index
  let check ← mkAppM ``FieldCells.checkIndex
    #[signs,routing,quotedIndex,q(()),queryExpr,formulaExpr,radical,isolation,rows]
  let candidate ← mkFreshExprMVar (← mkEq check q(true))
  let lemmas ← FieldLiteral.evidenceLemmas
  let checker := mkIdent ``FieldCells.checkIndex
  let script ← `(tactic|
      (simp only [$checker:ident,FieldIsolation.check,FieldQuery.check,FieldQuery.covered,
        FieldRootSigns.Table.checkTransport,FieldRootSigns.Table.checkRows,
        FieldTransport.leadingCheck,$lemmas,*,Bool.and_eq_true];
       repeat' (any_goals (apply And.intro)); all_goals try (decide +kernel)))
  let remaining ← profileitM Exception "rcf finite literal replay" (← getOptions) do
    Elab.runTactic' candidate.mvarId! script
  unless remaining.isEmpty do throwError "rcf: finite real-cell replay left unproved obligations"
  let accepted ← instantiateMVars candidate
  let same ← mkAppM ``FieldCells.checkIndex_eq
    #[signs,routing,quotedIndex,q(()),queryExpr,formulaExpr,radical,isolation,rows]
  let accepted ← mkEqTrans (← mkEqSymm same) accepted
  let header ← mkAppM ``FieldCells.signs_checked
    #[signs,q(()),queryExpr,formulaExpr,radical,isolation,rows,accepted]
  let specialization ← mkAppM ``FieldCells.specialize #[signs,header,valuesExpr]
  let rootArgs := rootExpr.getAppArgs
  let rep ← mkAppM ``Field.literalRep rootArgs
  let arity := mkApp (mkConst ``Fin) (mkNatLit n)
  let realValues ← withLocalDeclD `i arity fun i => do
    mkLambdaFVars #[i] (← mkAppM ``Field.value #[rep,mkApp valuesExpr i])
  let valuation ← withLocalDeclD `x q(ℝ) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``RealFormula.append #[realValues,x])
  let law := match quantifier with
    | .forallReal => ``FieldCells.forall_formula
    | .existsReal => ``FieldCells.exists_formula
  let equivalence ← mkAppM law
    #[signs,q(()),queryExpr,formulaExpr,radical,isolation,rows,valuation,specialization,accepted]
  let verdictType := (← inferType equivalence).getAppArgs[0]!
  let verdict ← mkFreshExprMVar verdictType
  let sameFold ← mkAppM ``FieldQuery.cachedIndex_eq #[signs,routing,quotedIndex,header]
  let rewritten ← verdict.mvarId!.rewrite verdictType sameFold (symm := true)
  unless rewritten.mvarIds.isEmpty do throwError "rcf: indexed fold left unresolved parameters"
  let expected ← withLocalDeclD `x q(ℝ) fun x => do
    let body ← mkAppM ``RealFormula.QF.toProp #[formulaExpr,mkApp valuation x]
    match quantifier with
    | .forallReal => mkForallFVars #[x] body
    | .existsReal => mkAppM ``Exists #[← mkLambdaFVars #[x] body]
  let decision ← mkFreshExprMVar (if value then rewritten.eNew else mkNot rewritten.eNew)
  let remaining ← Elab.runTactic' decision.mvarId! (← `(tactic| decide +kernel))
  unless remaining.isEmpty do throwError "rcf: indexed real-cell verdict did not check"
  let decision ← instantiateMVars decision
  unless value do
    -- The indexed fold is not `some true`, so neither is the cached fold.
    let rejected ← withLocalDeclD `h verdictType fun h => do
      mkLambdaFVars #[h] (mkApp decision (← mkEqMP rewritten.eqProof h))
    let proof ← mkAppM ``mt #[← mkAppM ``Iff.mpr #[equivalence], rejected]
    return ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.FiniteLiteral.refute
      (mkNot expected) proof
  verdict.mvarId!.assign (← mkEqMP (← mkEqSymm rewritten.eqProof) decision)
  let proof ← mkAppM ``Iff.mp #[equivalence,← instantiateMVars verdict]
  Hex.RCF.checkProof `Hex.RCF.RealCoefficients.FiniteLiteral.prove expected proof

/-- Check supplied frozen data with ordinary kernel checking. This operation
does not rerun search, needs no common-field irreducibility proof and restores
all caller state on rejection. Source authentication remains the caller's job. -/
meta def check {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat} (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) : MetaM Expr := do
  let saved ← saveState
  let (proof, _) ← tryFinally' (withNewMCtxDepth <| withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
    checkCore pExpr rootExpr valuesExpr formulaExpr formula quantifier data)
    (fun result => unless result.isSome do saved.restore)
  return proof

/-- Report the false verdict of supplied frozen data once its refutation has
been kernel-checked (`FieldLiteral.throwRefuted`); otherwise report that the
sentence may be false but its refutation was not replayed. This operation
never returns, needs no common-field irreducibility proof and leaves no state.
Source authentication remains the caller's job. -/
meta def refute {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat} {α : Type} (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) : MetaM α :=
  FieldLiteral.throwRefuted quantifier do
    let _ ← withNewMCtxDepth <| withOptions (fun options =>
        debug.skipKernelTC.set (Elab.async.set options false) false) do
      checkCore pExpr rootExpr valuesExpr formulaExpr formula quantifier data (value := false)

/-- Produce and quote finite evidence with ordinary kernel checking enabled.
Failure restores caller state. The caller separately authenticates the original
source identities and every original divisor before invoking this fixed-formula
interface. A false verdict is reported only once its refutation replays
(`refute`). -/
meta def prove {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    [ZPoly.CheckedIrreducible p] {n : Nat}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := []) : MetaM Expr := do
  let saved ← saveState
  let (proof, _) ← tryFinally' (withNewMCtxDepth <| withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
    let data ← build values formula quantifier extraSignKeys
    let input : Replay.Input p s hw hp Unit n := ⟨values,formula,quantifier,[],()⟩
    match input.cellValue data with
    | some false => refute pExpr rootExpr valuesExpr formulaExpr formula quantifier data
    | none => throwError "rcf: finite sign table did not decide the sentence"
    | some true => pure ()
    checkCore pExpr rootExpr valuesExpr formulaExpr formula quantifier data)
    (fun result => unless result.isSome do saved.restore)
  return proof

end Hex.RCF.RealCoefficients.FiniteLiteral
