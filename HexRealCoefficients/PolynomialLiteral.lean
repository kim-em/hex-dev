/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.PolynomialSoundness
public meta import HexRealCoefficients.LinearAtomsSoundness
public meta import HexRealCoefficients.FieldLiteral
public meta import HexMvPoly.Ring
public meta import HexRealCoefficients.Retry
public meta section
/-! `coefficientExpr`, `certificateExpr` and `linearExpr` quote sparse
polynomials, ordinary certificates, and certificates with exact linear
atoms. `check` and `checkLinear` replay supplied evidence and use the
supplied containment proof to prove the quantified formula at the fixed
valuation when replay returns true. A false verdict raises `falseVerdict`,
and failure restores the caller’s state. -/

namespace Hex.RCF.RealCoefficients.PolynomialLiteral
open Hex Lean Meta Hex.OrderedFn.Oracle
open Hex.RealFormula (QF Quantifier)
open Retry

/-- Quote the existing sparse polynomial representation as ordinary terms. -/
meta def coefficientExpr {n : Nat} (p : PolynomialBounds.Poly n) : MetaM Expr := do
  let terms ← p.termsList.mapM fun (m, c) => do
    let monomial ← FieldLiteral.vectorLit (mkConst ``Nat) (m.map mkNatLit)
    let coefficient ← mkAppM ``mkRat #[mkIntLit c.num, mkNatLit c.den]
    mkAppM ``Prod.mk #[monomial, coefficient]
  let monomialTy ← mkAppM ``Mono #[mkNatLit n]
  let termTy ← mkAppM ``Prod #[monomialTy, mkConst ``Rat]
  let cmp ← mkAppOptM ``Mono.lex #[some (mkNatLit n)]
  let constructor ← mkAppOptM ``MvPoly.ofTerms #[some (mkNatLit n), some (mkConst ``Rat), some cmp]
  mkAppM' constructor #[← mkListLit termTy terms]

/-- Quote frozen numerical data; no producer is executed during replay. -/
meta def certificateExpr (formulaExpr : Expr) (formula : QF (n + 1))
    (cert : PolynomialBuild.Certificate n) : MetaM Expr := do
  let radical ← FieldLiteral.radicalExpr coefficientExpr cert.radical
  let isolation ← FieldLiteral.isolationExpr coefficientExpr cert.isolation
  let rows ← FieldLiteral.rowsExpr coefficientExpr formulaExpr formula.polys cert.rows
  let evidenceTy ← mkAppOptM ``TarskiCertificate
    #[some (mkConst ``Rat), some (mkConst ``Rat), some (mkConst ``Unit), none, none]
  let absent ← mkAppOptM ``Option.none #[some evidenceTy]
  let entries ← cert.entries.toList.mapM fun entry => do
    unless entry.evidence.isNone do
      Hex.RCF.throwInvariant m!"rcf: polynomial sign entry has unrelated root evidence"
    mkAppM ``LiteralSign.Entry.mk #[← coefficientExpr entry.key, mkIntLit entry.value, absent]
  let ty ← mkAppM ``PolynomialBounds.Poly #[mkNatLit n]
  let entryTy ← mkAppM ``LiteralSign.Entry #[ty]
  mkAppM ``PolynomialBuild.Certificate.mk
    #[radical, isolation, rows, ← mkArrayLit entryTy entries, FieldLiteral.indexExpr cert.index]

/-- The key under which a frozen certificate's replay is remembered: `literal` with each
constant that is a theorem replaced by a marked copy of its statement (a projection
of `replayKey` itself, which no term contains). Quotation mints fresh auxiliary
theorems (the interval order proofs of `FieldLiteral`) whenever a transaction has
discarded earlier ones, so equal certificates differ in those names. Two closed
literals with equal keys differ only in theorem constants that prove the same
statements, so by proof irrelevance they are definitionally equal; the replay assumes
that the kernel then reaches the same depth on either. `none`, never matched, when a
statement mentions a theorem itself. -/
meta def replayKey (literal : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let statement? : Expr → Option Expr
    | .const name levels => match env.find? name with
      | some (.thmInfo info) =>
        let statement := info.type.instantiateLevelParams info.levelParams levels
        some (.proj `Hex.RCF.RealCoefficients.PolynomialLiteral.replayKey 0 statement)
      | _ => none
    | _ => none
  for name in literal.getUsedConstants do
    if let some (.thmInfo info) := env.find? name then
      if info.type.getUsedConstants.any (env.find? · matches some (.thmInfo _)) then
        return none
  return some (literal.replace statement?)

/-- Whether `error` is the kernel's maximum recursion depth, as `replayed` reports it
(`depthTag` around the kernel's own message). Lean's own depth error is not: it does
not show that the kernel would reach the depth on an equal certificate. -/
meta def kernelDepth (error : Exception) : MetaM Bool := do
  return depthError error &&
    ((← error.toMessageData.toString).splitOn "(kernel) deep recursion").length > 1

/-- Whether `keys` records `literal`'s `replayKey` under the maximum recursion depth
`limit`. With no key recorded, no key is computed. -/
meta def recorded (keys : Array (Nat × Expr)) (limit : Nat) (literal : Expr) : MetaM Bool := do
  if keys.isEmpty then return false
  let some key ← replayKey literal | return false
  return keys.contains (limit, key)

/-- Run tactic `code` on `goal` without error recovery and return the goals it
leaves open. A tactic error is thrown, not recovered from. -/
private meta def runStrict (goal : MVarId) (code : Syntax) : MetaM (List MVarId) := do
  instantiateMVarDeclMVars goal
  let action : Elab.TermElabM (List MVarId) := Elab.Term.withSynthesize do
    Elab.Tactic.run goal <| Elab.Tactic.withoutRecover
      (Elab.Tactic.evalTactic code *> Elab.Tactic.pruneSolvedGoals)
  action.run' {} {}

/-- Check `proof` in the kernel (`replayed`). Its validation stands
(`Hex.RCF.invariantTag`). -/
private meta def checkReplay (target proof : Expr) : MetaM Expr :=
  replayed <| Hex.RCF.checkProof `Hex.RCF.RealCoefficients.PolynomialLiteral target proof

/-- Prove `target` by `script` under `replayed`, then check the proof in the kernel.
Goals left open fail the request. -/
private meta def prove (target : Expr) (script : Syntax) : MetaM Expr := do
  let candidate ← mkFreshExprMVar target
  let remaining ← replayed (runStrict candidate.mvarId! script)
  unless remaining.isEmpty do throwRetry "rcf: polynomial certificate replay left unproved checks"
  checkReplay target candidate

/-- Run the replay of a verdict. Replaying either verdict that reaches the maximum
recursion depth, or a timeout of a fresh allowance, is an ordinary failure (`limit?`),
so the caller retries it as it retries a failed replay. Exhaustion of the caller's
heartbeat counter and an interruption propagate (`recover`); so does any other error. -/
private meta def guardReplay (value : Bool) (action : MetaM α) : MetaM α := do
  tryCatchRuntimeEx action fun error => do
    recover error
    if Hex.RCF.invariant error then throw error
    let some tag ← limit? error | throw error
    let .error _ message := error | throw error
    if tag == retryTag then throwRetry message
    throwDepth m!"rcf: replay of a {if value then "true" else "false"} verdict reached the \
      maximum recursion depth"

/-- Replay a polynomial certificate: check it and compute its verdict natively,
freeze its quoted literal as a reducible auxiliary definition, and prove the
check and the verdict on that definition by `decide +kernel`. A true verdict
yields the `PolynomialBuild.check_sound` proof; a false verdict is reported only
after its refutation has been checked. A native check failure or an unresolved
cell fails the request. -/
private meta def checkCore (bounds : Fin n → Bounds) (formula : QF (n + 1))
    (quantifier : Quantifier) (cert : PolynomialBuild.Certificate n)
    (boundsExpr valuationExpr containedExpr formulaExpr : Expr)
    (depthKeys : Option (IO.Ref (Array (Nat × Expr)))) : MetaM Expr := do
  unless PolynomialBuild.check bounds formula cert do
    throwRetry "rcf: polynomial certificate failed replay"
  let some value := PolynomialBuild.run formula quantifier cert
    | throwRetry "rcf: polynomial cell evaluation remains unresolved"
  guardReplay value do
    let literal ← instantiateMVars (← certificateExpr formulaExpr formula cert)
    if literal.hasMVar || literal.hasFVar then
      Hex.RCF.throwInvariant m!"rcf: polynomial certificate data is not closed"
    -- A certificate whose checks reached the maximum recursion depth in the kernel at an
    -- earlier request, under the same limit, is not replayed again. The key leaves out
    -- the bounds: it assumes that they, which supply only rational leaves, do not decide
    -- the depth, which follows the certificate's terms. Only an ordinary request failure
    -- can result from a wrong guess, never a proof. The key is computed only once a
    -- replay has reached the depth.
    let limit := (← readThe Core.Context).maxRecDepth
    if let some keys := depthKeys then
      if ← recorded (← keys.get) limit literal then
        throwDepth "rcf: polynomial certificate replay reached the maximum recursion depth \
          at an earlier request"
    let frozenName ← mkAuxDeclName `PolynomialData
    let frozen ← mkAuxDefinitionFor frozenName literal (compile := false)
    enableRealizationsForConst frozenName
    setReducibilityStatus frozenName .reducible
    let test ← mkAppM ``PolynomialBuild.check #[boundsExpr, formulaExpr, frozen]
    let checkedTarget ← mkEq test (mkConst ``Bool.true)
    let frozenId := mkIdent frozenName
    let lemmas ← FieldLiteral.evidenceLemmas
    -- Every conjunct is decided on its own, and the first failure propagates with its
    -- own error, so the maximum recursion depth is recognized (`replayed`).
    let script ← `(tactic|
      (simp only [$frozenId:ident, PolynomialBuild.check, PolynomialSigns.check,
        QueryCells.check, QueryCells.checkRows, IsolationTransport.check,
        FieldRootSigns.Table.checkRows, $lemmas,*,Bool.and_eq_true];
        (repeat' (any_goals (apply And.intro))); all_goals decide +kernel))
    let checked ← tryCatchRuntimeEx (prove checkedTarget script) fun error => do
      if let some keys := depthKeys then
        if ← kernelDepth error then
          if let some key ← replayKey literal then keys.modify (·.push (limit, key))
      throw error
    let quantifierExpr := mkConst (match quantifier with
      | .forallReal => ``Quantifier.forallReal | .existsReal => ``Quantifier.existsReal)
    let verdict ← mkAppM ``PolynomialBuild.run #[formulaExpr, quantifierExpr, frozen]
    let valueExpr ← mkAppOptM ``Option.some
      #[some (mkConst ``Bool), some (mkConst (if value then ``Bool.true else ``Bool.false))]
    let folded ← prove (← mkEq verdict valueExpr) (← `(tactic| decide +kernel))
    let arguments := #[boundsExpr, valuationExpr, containedExpr, formulaExpr, quantifierExpr, frozen,
      checked, folded]
    unless value do
      -- A false verdict is reported only once its refutation has been checked.
      let refutation ← mkAppM ``PolynomialBuild.check_refutes arguments
      let _ ← checkReplay (← inferType refutation) refutation
      throwError falseVerdict
    let proof ← mkAppM ``PolynomialBuild.check_sound arguments
    checkReplay (← inferType proof) proof

/-- Quote a split certificate. Linear atoms are copied from the reflected
formula by position; the base rows are quoted against the symbolic formula. -/
meta def linearExpr (formulaExpr : Expr) (formula : QF (n + 1))
    (cert : LinearAtoms.Certificate n) : MetaM Expr := do
  let atomTy ← mkAppM ``RealFormula.Poly #[mkNatLit (n + 1)]
  let zeroInst ← synthInstance (mkApp (mkConst ``Zero [Level.zero]) atomTy)
  let fallback := mkApp2 (mkConst ``Zero.zero [Level.zero]) atomTy zeroInst
  let polysExpr ← mkAppM ``RealFormula.QF.polys #[formulaExpr]
  let ratLit := fun (q : Rat) => mkAppM ``mkRat #[mkIntLit q.num, mkNatLit q.den]
  let linear ← cert.linear.toList.mapM fun l => do
    let some position := formula.polys.idxOf? l.atom |
      Hex.RCF.throwInvariant m!"rcf: linear atom is not in the source formula"
    let atom ← mkAppM ``List.getD #[polysExpr, mkNatLit position, fallback]
    mkAppM ``LinearAtoms.Linear.mk #[atom, ← ratLit l.constant, ← ratLit l.slope, mkNatLit l.index]
  let linearTy ← mkAppM ``LinearAtoms.Linear #[mkNatLit n]
  let linearArr ← mkArrayLit linearTy linear
  let points ← mkArrayLit (mkConst ``Rat) (← cert.points.toList.mapM ratLit)
  let symbolicExpr ← mkAppM ``LinearAtoms.symbolic #[linearArr, formulaExpr]
  let base ← certificateExpr symbolicExpr (LinearAtoms.symbolic cert.linear formula) cert.base
  mkAppM ``LinearAtoms.Certificate.mk #[linearArr, points, base]

/-- `checkCore` for a split certificate over linear atoms, with its verdict `value`
supplied by the caller. No native check runs here; the kernel checks both the
certificate and the verdict on the frozen literal. -/
private meta def checkLinearCore (formula : QF (n + 1))
    (quantifier : Quantifier) (cert : LinearAtoms.Certificate n) (value : Bool)
    (boundsExpr valuationExpr containedExpr formulaExpr : Expr) : MetaM Expr := do
  guardReplay value do
    let literal ← instantiateMVars (← linearExpr formulaExpr formula cert)
    if literal.hasMVar || literal.hasFVar then
      Hex.RCF.throwInvariant m!"rcf: polynomial certificate data is not closed"
    let frozenName ← mkAuxDeclName `LinearData
    let frozen ← mkAuxDefinitionFor frozenName literal (compile := false)
    enableRealizationsForConst frozenName
    setReducibilityStatus frozenName .reducible
    let test ← mkAppM ``LinearAtoms.check #[boundsExpr, formulaExpr, frozen]
    let checkedTarget ← mkEq test (mkConst ``Bool.true)
    let frozenId := mkIdent frozenName
    let lemmas ← FieldLiteral.evidenceLemmas
    let checked ← prove checkedTarget (← `(tactic|
      (simp only [$frozenId:ident, LinearAtoms.check, PolynomialBuild.check, PolynomialSigns.check,
        QueryCells.check, QueryCells.checkRows, IsolationTransport.check,
        FieldRootSigns.Table.checkRows, $lemmas,*,Bool.and_eq_true];
        repeat' (any_goals (apply And.intro)); all_goals decide +kernel)))
    let quantifierExpr := mkConst (match quantifier with
      | .forallReal => ``Quantifier.forallReal | .existsReal => ``Quantifier.existsReal)
    let verdict ← mkAppM ``LinearAtoms.run #[formulaExpr, quantifierExpr, frozen]
    let valueExpr ← mkAppOptM ``Option.some
      #[some (mkConst ``Bool), some (mkConst (if value then ``Bool.true else ``Bool.false))]
    let folded ← prove (← mkEq verdict valueExpr) (← `(tactic| decide +kernel))
    let arguments := #[boundsExpr, valuationExpr, containedExpr, formulaExpr, quantifierExpr, frozen,
      checked, folded]
    unless value do
      -- A false verdict is reported only once its refutation has been checked.
      let refutation ← mkAppM ``LinearAtoms.check_refutes arguments
      let _ ← checkReplay (← inferType refutation) refutation
      throwError falseVerdict
    let proof ← mkAppM ``LinearAtoms.check_sound arguments
    checkReplay (← inferType proof) proof

/-- Run a replay with the kernel enabled. Failure restores the complete state;
success restores caller metavariables. -/
private meta def isolated (action : MetaM Expr) : MetaM Expr := do
  let saved ← saveState
  let (result, _) ← tryFinally' (withNewMCtxDepth <| withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) action)
    (fun result => do
      match result with
      | none => saved.restore
      | some _ => modify fun state => {state with
          mctx := saved.meta.mctx, postponed := saved.meta.postponed
          zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds})
  return result

/-- Check frozen evidence and emit an ordinary-kernel proof of the fixed shared
formula. A false verdict throws `falseVerdict` once its refutation is checked.
`depthKeys` holds the maximum recursion depth and the `replayKey` of each certificate
whose checks reached that depth in the kernel: an equal certificate under the same limit
fails at once (`depthTag`), before its checks are replayed, and one whose checks reach it
is added when it has a key. The verdict and the final proof are not recorded. -/
meta def check (bounds : Fin n → Bounds) (formula : QF (n + 1))
    (quantifier : Quantifier) (cert : PolynomialBuild.Certificate n)
    (boundsExpr valuationExpr containedExpr formulaExpr : Expr)
    (depthKeys : Option (IO.Ref (Array (Nat × Expr))) := none) : MetaM Expr :=
  isolated (checkCore bounds formula quantifier cert boundsExpr valuationExpr containedExpr formulaExpr
    depthKeys)

/-- Check a split certificate with exact linear atoms. `none` is the only
decline: the native preflight rejects the certificate or leaves a cell
unresolved, before any declaration is added. A false verdict throws
`falseVerdict` once its refutation is checked; every other failure of the
kernel replay propagates. -/
meta def checkLinear (bounds : Fin n → Bounds) (formula : QF (n + 1))
    (quantifier : Quantifier) (cert : LinearAtoms.Certificate n)
    (boundsExpr valuationExpr containedExpr formulaExpr : Expr) : MetaM (Option Expr) := do
  unless LinearAtoms.check bounds formula cert do return none
  let some value := LinearAtoms.run formula quantifier cert | return none
  some <$> isolated (checkLinearCore formula quantifier cert value boundsExpr valuationExpr
    containedExpr formulaExpr)

end Hex.RCF.RealCoefficients.PolynomialLiteral
