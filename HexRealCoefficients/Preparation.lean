/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.Reify
public meta import HexRealCoefficients.Replay
public meta import HexRealCoefficients.FieldCellProgress
public meta import HexRealCoefficients.FieldLiteral
public meta import HexRealCoefficients.FiniteLiteral
public meta import HexRealCoefficients.FieldCompile
public meta import HexRealCoefficients.FieldRuntime
public meta import HexRCF.Tactic

public meta section

/-! Authenticated fixed-field frontend data before goal certificate production. -/

namespace Hex.RCF.RealCoefficients.Coefficients
open Hex Lean Meta Qq

/-- Fixed-field coordinates in original coefficient order, with ordinary-kernel
source identities and all original divisor proofs. This is prepared frontend
input, not a verdict or a checked root/cell certificate. The native field
instance supports search; no expression quoting its proof is required. Expressions
remain in the source's local context. -/
structure Coordinates where
  source : Reify.Source
  polynomial : ZPoly
  square : DyadicSquare
  witness : atomWitness polynomial square
  precision : (mahlerPrec polynomial : Int) ≤ square.prec
  checked : ZPoly.CheckedIrreducible polynomial
  arity : Nat
  values : Fin arity → PolyQuot polynomial
    (SimpleRoot.ofSquare polynomial square witness precision)
  formula : RealFormula.QF (arity + 1)
  quantifier : RealFormula.Quantifier
  polynomialExpr : Expr
  rootExpr : Expr
  valuesExpr : Expr
  formulaExpr : Expr
  /-- Equality between interpreted coordinates and `source.valuation`. -/
  valuationProof : Expr
  /-- Proofs of nonvanishing for `source.divisors`, in the original order. -/
  divisorProofs : Array Expr
  /-- The same divisors as fixed-field coordinates, before cancellation. -/
  divisors : List (PolyQuot polynomial
    (SimpleRoot.ofSquare polynomial square witness precision))
  divisorExpressions : Array Expr
  /-- Coordinate interpretation equals the corresponding original divisor. -/
  divisorIdentities : Array Expr

/-- Prepared input for the fixed-field API (`prepareField`): the coordinates
with a quoted irreducibility proof of the common defining polynomial. Its public
methods validate that proof independently of finite source evidence. -/
structure Environment extends Coordinates where
  irreducibleExpr : Expr

namespace Coordinates

private meta def closed (expression : Expr) : MetaM Expr := do
  let expression ← instantiateMVars expression
  if expression.hasMVar then throwError "rcf: prepared environment contains unresolved metavariables"
  Hex.RCF.checkExpr `Hex.RCF.RealCoefficients.Coefficients.Coordinates.input expression

/-- Instantiate all expression data before discarding temporary frontend state.
Unresolved data cannot be assigned while accepting an externally supplied proof. -/
meta def instantiate (prepared : Coordinates) : MetaM Coordinates := do
  let source := prepared.source
  let source := {source with
    original := ← closed source.original
    sentence := ← closed source.sentence
    sentenceProof := ← closed source.sentenceProof
    coefficients := ← source.coefficients.mapM closed
    divisors := ← source.divisors.mapM closed
    formula := ← closed source.formula
    valuation := ← closed source.valuation
    proof := ← closed source.proof}
  return {prepared with
    source
    polynomialExpr := ← closed prepared.polynomialExpr
    rootExpr := (← closed prepared.rootExpr).consumeMData
    valuesExpr := ← closed prepared.valuesExpr
    formulaExpr := ← closed prepared.formulaExpr
    valuationProof := ← closed prepared.valuationProof
    divisorProofs := ← prepared.divisorProofs.mapM closed
    divisorExpressions := ← prepared.divisorExpressions.mapM closed
    divisorIdentities := ← prepared.divisorIdentities.mapM closed}

private meta def restoreOnFailure (action : MetaM α) : MetaM α := do
  let saved ← saveState
  let (result, _) ← tryFinally' (withNewMCtxDepth <| withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) action)
    (fun result => do
      match result with
      | some _ => modify fun state => {state with
          mctx := saved.meta.mctx, postponed := saved.meta.postponed,
          zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds}
      | none => saved.restore)
  return result

/-- Bind runtime proposal inputs to their stored source expressions before a
native diagnostic verdict. Acceptance still requires the ordinary kernel. -/
private meta def checkBindings (prepared : Coordinates) : MetaM Unit := do
  unless (← FieldRuntime.evalZPoly prepared.polynomialExpr) == prepared.polynomial do
    throwError "rcf: invalid prepared polynomial binding"
  let root := prepared.rootExpr.consumeMData
  unless root.isAppOfArity ``SimpleRoot.ofSquare 4 do
    throwError "rcf: invalid prepared selected-root expression"
  let args := root.getAppArgs
  unless (← FieldRuntime.evalZPoly args[0]!) == prepared.polynomial &&
      (← FieldRuntime.evalSquare args[1]!) == prepared.square do
    throwError "rcf: invalid prepared selected-root binding"
  let source ← FieldRuntime.evalFormula prepared.arity prepared.source.formula
  unless source == .quant prepared.quantifier (.matrix prepared.formula) do
    throwError "rcf: invalid prepared sentence binding"
  let matrix ← mkAppM ``RealFormula.Prenex.matrix #[prepared.formulaExpr]
  unless (← FieldRuntime.evalFormula (prepared.arity + 1) matrix) ==
      .matrix prepared.formula do
    throwError "rcf: invalid prepared matrix binding"
  let polynomialType : Q(Type) := q(DensePoly Rat)
  let values ← withLetDecl `coordinates (← inferType prepared.valuesExpr) prepared.valuesExpr fun values => do
    let coordinates ← (List.finRange prepared.arity).mapM fun i => do
      let bound ← mkDecideProof (← mkLt (mkNatLit i.val) (mkNatLit prepared.arity))
      let index ← mkAppM ``Fin.mk #[mkNatLit i.val, bound]
      mkAppM ``PolyQuot.coeffs #[mkApp values index]
    mkLetFVars #[values] (← mkListLit polynomialType coordinates)
  unless (← FieldRuntime.evalRatPolys values) ==
      (List.finRange prepared.arity).map (fun i => (prepared.values i).coeffs) do
    throwError "rcf: invalid prepared coefficient binding"
  let divisors ← prepared.divisorExpressions.toList.mapM fun expression =>
    mkAppM ``PolyQuot.coeffs #[expression]
  unless (← FieldRuntime.evalRatPolys (← mkListLit polynomialType divisors)) ==
      prepared.divisors.map (·.coeffs) do
    throwError "rcf: invalid prepared divisor binding"

/-- Bind runtime input to its expressions and authenticate required source,
field, valuation and original-divisor proofs before any production shortcut.
Each proof is checked once, as a retained auxiliary theorem, and the result
refers to these theorems in place of the proofs, so that a proof built from it
does not check them again. -/
meta def authenticate (prepared : Coordinates)
    (owner : Name := `Hex.RCF.RealCoefficients.Coefficients.Coordinates) :
    MetaM Coordinates := restoreOnFailure do
  let prepared ← prepared.instantiate
  prepared.checkBindings
  let .ok original ← Reify.guards prepared.source.original |
    throwError "rcf: prepared environment has an invalid original source"
  unless original.size == prepared.source.divisors.size do
    throwError "rcf: prepared coefficient environment omitted an original divisor"
  for i in [:original.size] do
    unless original[i]! == prepared.source.divisors[i]! do
      throwError "rcf: prepared divisor differs from the original source"
  unless prepared.divisorProofs.size == prepared.source.divisors.size &&
      prepared.divisors.length == prepared.source.divisors.size &&
      prepared.divisorExpressions.size == prepared.source.divisors.size &&
      prepared.divisorIdentities.size == prepared.source.divisors.size do
    throwError "rcf: prepared coefficient environment omitted an original divisor"
  let sentence ← mkAppM ``RealFormula.Prenex.toProp
    #[prepared.source.formula, prepared.source.valuation]
  let proof ← Hex.RCF.checkProof
    (owner ++ `source)
    (← mkAppM ``Iff #[sentence, prepared.source.original]) prepared.source.proof
  let rep ← mkAppM ``Field.literalRep prepared.rootExpr.getAppArgs
  let interpreted ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit prepared.arity)) fun i => do
    mkLambdaFVars #[i] (← mkAppM ``Field.value #[rep, mkApp prepared.valuesExpr i])
  let valuationProof ← Hex.RCF.checkProof
    (owner ++ `valuation)
    (← mkEq interpreted prepared.source.valuation) prepared.valuationProof
  let mut divisorProofs := #[]
  let mut divisorIdentities := #[]
  for i in [:prepared.source.divisors.size] do
    let divisor : Q(ℝ) := prepared.source.divisors[i]!
    divisorProofs := divisorProofs.push (← Hex.RCF.checkProof
      (owner ++ `guard) q($divisor ≠ 0) prepared.divisorProofs[i]!)
    let interpreted ← mkAppM ``Field.value #[rep, prepared.divisorExpressions[i]!]
    divisorIdentities := divisorIdentities.push (← Hex.RCF.checkProof
      (owner ++ `identity)
      (← mkEq interpreted divisor) prepared.divisorIdentities[i]!)
  return {prepared with
    source.proof := proof, valuationProof, divisorProofs, divisorIdentities}

/-- Validate as `authenticate` does, without retaining its theorems: a
validation that produces no proof leaves no unused declarations. -/
meta def checkDomains (prepared : Coordinates)
    (owner : Name := `Hex.RCF.RealCoefficients.Coefficients.Coordinates) : MetaM Unit :=
  discard <| withoutModifyingEnv <| prepared.authenticate owner

/-- Compose a checked fixed-field sentence proof with authenticated source
coefficients and the original-goal equivalence. Check the complete proof and
its original target, including every transitive axiom dependency. -/
private meta def compose (prepared : Coordinates) (fixed : Expr) : MetaM Expr := do
  let fixed ← closed fixed
  let prepared ← prepared.instantiate
  let source := prepared.source
  let congr ← withLocalDeclD `ρ (← inferType source.valuation) fun ρ => do
    let body ← mkAppM ``Hex.RealFormula.Prenex.toProp #[source.formula, ρ]
    mkAppM ``congrArg #[← mkLambdaFVars #[ρ] body, prepared.valuationProof]
  let specialized ← mkAppM ``Eq.mp #[congr, fixed]
  let proof ← mkAppM ``Iff.mp #[source.proof, specialized]
  Hex.RCF.checkProof `Hex.RCF.RealCoefficients.Coefficients.Coordinates.transport
    source.original proof

/-- Transport only after checking all original domain obligations. -/
meta def transport (prepared : Coordinates) (fixed : Expr) : MetaM Expr := restoreOnFailure do
  (← prepared.authenticate).compose fixed

/-- Reuse an original divisor proof while compiling the same closed source.
The equality between its stored coordinate and the proposed denominator is
checked in the final proof; no additional sign search or inverse law is used. -/
meta def nonzero (prepared : Coordinates)
    (value : FieldCompile.Result prepared.polynomial
      (SimpleRoot.ofSquare prepared.polynomial prepared.square prepared.witness prepared.precision)) :
    MetaM Expr := do
  for (divisor, i) in prepared.divisors.zipIdx do
    if divisor = value.value then
      let some expression := prepared.divisorExpressions[i]? |
        throwError "rcf: missing prepared divisor expression"
      let some identity := prepared.divisorIdentities[i]? |
        throwError "rcf: missing prepared divisor identity"
      let some guard := prepared.divisorProofs[i]? |
        throwError "rcf: missing prepared divisor proof"
      let some original := prepared.source.divisors[i]? |
        throwError "rcf: missing original divisor"
      let rep ← mkAppM ``Field.literalRep prepared.rootExpr.getAppArgs
      let equality ← mkDecideProof (← mkEq value.expression expression)
      let interpretation ← withLocalDeclD `a (← inferType expression) fun a => do
        mkLambdaFVars #[a] (← mkAppM ``Field.value #[rep,a])
      let same ← mkEqTrans (← mkAppM ``congrArg #[interpretation,equality]) identity
      let read : Q(ℝ) ← mkAppM ``Field.value #[rep,value.expression]
      let original : Q(ℝ) ← pure original
      let same : Q($read = $original) ← pure same
      let guard : Q($original ≠ 0) ← pure guard
      return q(fun h : $read = 0 => $guard (Eq.trans (Eq.symm $same) h))
  throwError "rcf: arithmetic denominator is absent from the original divisor inventory"

/-- Produce a finite real-cell proof and compose it with the authenticated
source. Native search uses the actual field; quotation uses finite guards.
Every original divisor is checked before production or a false verdict. -/
meta def prove (prepared : Coordinates) : MetaM Expr := restoreOnFailure do
  let authenticated ← prepared.authenticate
  let _ : ZPoly.CheckedIrreducible prepared.polynomial := prepared.checked
  let fixed ← FiniteLiteral.prove prepared.polynomialExpr prepared.rootExpr
    prepared.valuesExpr prepared.formulaExpr prepared.values prepared.formula
    prepared.quantifier
  authenticated.compose fixed

/-- The exact sentence, ordered coefficient coordinates and original divisors
expected by frozen replay. Source expressions are authenticated separately. -/
meta def input (prepared : Coordinates) : Replay.Input prepared.polynomial prepared.square
    prepared.witness prepared.precision Unit prepared.arity := {
  values := prepared.values
  formula := prepared.formula
  quantifier := prepared.quantifier
  divisors := prepared.divisors
  context := () }

/-- Check a supplied finite certificate against independently authenticated
source coordinates. Check every original divisor before replay, even for an
empty domain or constant formula. No root or sign production is performed.
A false verdict is reported only once its refutation replays
(`FiniteLiteral.refute`). -/
meta def check (prepared : Coordinates)
    (certificate : Replay.Certificate prepared.polynomial prepared.square prepared.witness
      prepared.precision Unit prepared.arity) : MetaM Expr := restoreOnFailure do
  let authenticated ← prepared.authenticate
  match Replay.checkCells prepared.input certificate with
  | .error error => throwError "rcf: prepared finite replay failed: {repr error}"
  | .ok false =>
    FiniteLiteral.refute authenticated.polynomialExpr authenticated.rootExpr
      authenticated.valuesExpr authenticated.formulaExpr prepared.formula prepared.quantifier
      certificate.data
  | .ok true => pure ()
  let fixed ← FiniteLiteral.check authenticated.polynomialExpr authenticated.rootExpr
    authenticated.valuesExpr authenticated.formulaExpr prepared.formula prepared.quantifier
    certificate.data
  authenticated.compose fixed

/-- Validate the source and all original guards, as `authenticate` does
without retaining its theorems, then produce a frozen certificate for the
field-level input, bound to the guards' exact order and sentence. Both verdicts
are valid outputs; checking a false certificate never produces a proof of the
goal. -/
meta def build (prepared : Coordinates) : MetaM
    (Replay.Certificate prepared.polynomial prepared.square prepared.witness
      prepared.precision Unit prepared.arity) := restoreOnFailure do
  prepared.checkDomains
  let _ : ZPoly.CheckedIrreducible prepared.polynomial := prepared.checked
  let data ← FiniteLiteral.build prepared.values prepared.formula
    prepared.quantifier prepared.divisors
  let certificate : Replay.Certificate prepared.polynomial prepared.square prepared.witness
      prepared.precision Unit prepared.arity := ⟨prepared.input, data⟩
  match Replay.checkCells prepared.input certificate with
  | .error error => throwError "rcf: prepared finite construction failed replay: {repr error}"
  | .ok _ => return certificate

/-- Run the complete algebraic producer explicitly. Unlike `build`, this
entry point has no finite root-refinement budget. Interruption is polled before
and after native production; the same frozen checker validates either verdict. -/
meta def buildTotal (prepared : Coordinates) : MetaM
    (Replay.Certificate prepared.polynomial prepared.square prepared.witness
      prepared.precision Unit prepared.arity) := restoreOnFailure do
  prepared.checkDomains
  let _ : ZPoly.CheckedIrreducible prepared.polynomial := prepared.checked
  if real : prepared.square.meetsRealAxis = true then
    let options ← getOptions
    let depth := FieldLiteral.rcf.algebraic.directDepth.get options
    Core.checkInterrupted
    let result := Replay.buildCellsTotal prepared.input real depth
    Core.checkInterrupted
    let certificate ← match result with
      | .error error => throwError "rcf: complete algebraic construction failed: {repr error}"
      | .ok certificate => pure certificate
    match Replay.checkCells prepared.input certificate with
    | .error error => throwError "rcf: complete algebraic construction failed replay: {repr error}"
    | .ok _ => return certificate
  else throwError "rcf: prepared coefficient field has no checked real embedding"

/-- Quote the same frozen ordinary-kernel proof after explicit complete
algebraic production. False remains a diagnostic from `check`. -/
meta def proveTotal (prepared : Coordinates) : MetaM Expr := restoreOnFailure do
  prepared.check (← prepared.buildTotal)

end Coordinates

namespace Environment

/-- Instantiate the coordinates' source data and the irreducibility proof. -/
meta def instantiate (prepared : Environment) : MetaM Environment := do
  let coordinates ← prepared.toCoordinates.instantiate
  return {
    toCoordinates := coordinates
    irreducibleExpr := ← Coordinates.closed prepared.irreducibleExpr
  }

/-- Check the irreducibility proof alongside all source guards.
As for `Coordinates.authenticate`, each proof is checked once as a retained
auxiliary theorem, which the result refers to. -/
meta def authenticate (prepared : Environment) : MetaM Environment :=
    Coordinates.restoreOnFailure do
  let prepared ← prepared.instantiate
  let coordinates ← prepared.toCoordinates.authenticate
    `Hex.RCF.RealCoefficients.Coefficients.Environment
  let irreducibleExpr ← Hex.RCF.checkProof
    `Hex.RCF.RealCoefficients.Coefficients.Environment.irreducible
    (← mkAppM ``ZPoly.CheckedIrreducible #[prepared.polynomialExpr]) prepared.irreducibleExpr
  return {prepared with toCoordinates := coordinates, irreducibleExpr}

/-- Validate as `authenticate` does, without retaining its theorems. -/
meta def checkDomains (prepared : Environment) : MetaM Unit :=
  discard <| withoutModifyingEnv prepared.authenticate

/-- Transport after validating the irreducibility proof and all guards. -/
meta def transport (prepared : Environment) (fixed : Expr) : MetaM Expr :=
    Coordinates.restoreOnFailure do
  (← prepared.authenticate).toCoordinates.compose fixed

/-- Use the existing bounded producer and literal quotation on prepared data.
The editable environment is revalidated before search; failures remain
terminal and do not change the selected coefficient field. -/
meta def prove (prepared : Environment) : MetaM Expr := Coordinates.restoreOnFailure do
  let authenticated ← prepared.authenticate
  let _ : ZPoly.CheckedIrreducible prepared.polynomial := prepared.checked
  let instType ← mkAppM ``ZPoly.CheckedIrreducible #[prepared.polynomialExpr]
  let fixed ← withLocalDecl `inst .instImplicit instType fun inst => do
    let result ← FieldLiteral.proveRefining prepared.polynomialExpr prepared.rootExpr
      prepared.valuesExpr prepared.formulaExpr prepared.values prepared.formula prepared.quantifier
    return mkApp (← mkLambdaFVars #[inst] result) authenticated.irreducibleExpr
  authenticated.toCoordinates.compose fixed

/-- Exercise the public finite build/check interface on prepared source data.
The quoted proof contains frozen certificate literals and `Replay.check_sound`;
production and field/root searches are absent from the proof term. This explicit
API quotes its finite checker with one kernel decision and linear table lookup. -/
private meta def replayWith (prepared : Environment) (totalProduction : Bool) :
    MetaM Expr := Coordinates.restoreOnFailure do
  let authenticated ← prepared.authenticate
  let _ : ZPoly.CheckedIrreducible prepared.polynomial := prepared.checked
  if real : prepared.square.meetsRealAxis = true then
    let input : Replay.Input prepared.polynomial prepared.square prepared.witness
        prepared.precision Unit prepared.arity :=
      ⟨prepared.values, prepared.formula, prepared.quantifier, prepared.divisors, ()⟩
    let options ← getOptions
    Core.checkInterrupted
    let depth := FieldLiteral.rcf.algebraic.directDepth.get options
    let result := if totalProduction then Replay.buildTotal input real depth
      else Replay.build input real depth (FieldLiteral.rcf.algebraic.maxDoublings.get options)
    let cert ← match result with
      | .error .divisor => throwError "rcf: original prepared divisor is zero"
      | .error (.search .exhausted) =>
          throwError "rcf: prepared finite search exhausted; increase rcf.algebraic.maxDoublings (currently {FieldLiteral.rcf.algebraic.maxDoublings.get options}) or rcf.algebraic.directDepth (currently {depth})"
      | .error (.search .invalidReplay) =>
          throwError "rcf: prepared finite production failed evidence replay"
      | .error (.replay error) =>
          throwError "rcf: prepared finite production failed replay: {repr error}"
      | .ok cert => pure cert
    Core.checkInterrupted
    match Replay.check input cert with
    | .ok false =>
        -- `Replay.check` accepted the fixed-field evidence envelope, so the
        -- refutation replays that envelope under the irreducibility instance.
        let instType ← mkAppM ``ZPoly.CheckedIrreducible #[prepared.polynomialExpr]
        withLocalDecl `inst .instImplicit instType fun _ =>
          FieldLiteral.refute authenticated.polynomialExpr authenticated.rootExpr
            authenticated.valuesExpr authenticated.formulaExpr prepared.formula
            prepared.quantifier cert.data
    | .error error => throwError "rcf: prepared finite replay failed: {repr error}"
    | .ok true => pure ()
    let instType ← mkAppM ``ZPoly.CheckedIrreducible #[prepared.polynomialExpr]
    let fixed ← withLocalDecl `inst .instImplicit instType fun inst => do
      let data ← FieldLiteral.resultExpr prepared.polynomialExpr prepared.rootExpr
        prepared.formulaExpr prepared.formula cert.data
      let elem ← mkAppM ``PolyQuot #[prepared.polynomialExpr, prepared.rootExpr]
      let divisors ← mkListLit elem prepared.divisorExpressions.toList
      let quantifier := mkConst (match prepared.quantifier with
        | .forallReal => ``RealFormula.Quantifier.forallReal
        | .existsReal => ``RealFormula.Quantifier.existsReal)
      let inputExpr ← mkAppM ``Replay.Input.mk #[prepared.valuesExpr, prepared.formulaExpr,
        quantifier, divisors, mkConst ``Unit.unit]
      let certificate ← mkAppM ``Replay.Certificate.mk #[inputExpr, data]
      let checked : Q(Except Replay.Error Bool) ← mkAppM ``Replay.check #[inputExpr, certificate]
      let candidate ← mkFreshExprMVar (q($checked = .ok true) : Q(Prop))
      let lemmas ← FieldLiteral.evidenceLemmas
      let remaining ← withOptions (fun opts =>
          debug.skipKernelTC.set (Elab.async.set opts false) false) do
        Lean.Elab.runTactic' candidate.mvarId! (← `(tactic|
          (simp only [Replay.check, Replay.Input.matches_self, Bool.not_true,
            Bool.false_eq_true, ite_false, Replay.Input.value,
            FieldBuild.Result.checkFinite, FieldBuild.Result.recorded,
            FieldBuild.Result.allValue, FieldBuild.Result.anyValue,
            $lemmas,*]; decide +kernel)))
      unless remaining.isEmpty do
        throwError "rcf: prepared finite replay did not prove its accepted verdict"
      let accepted ← instantiateMVars candidate
      let proof ← mkAppM ``Replay.check_sound #[inputExpr, certificate, accepted]
      return mkApp (← mkLambdaFVars #[inst] proof) authenticated.irreducibleExpr
    authenticated.toCoordinates.compose fixed
  else throwError "rcf: prepared square does not select a real field"

/-- Quote a bounded finite certificate and transport it to the original goal.
False and exhausted verdicts remain terminal. -/
meta def proveReplay (prepared : Environment) : MetaM Expr := prepared.replayWith false

/-- Use the total exact-field producer after source/guard authentication, then
quote only its finite evidence and compose to the original goal. This explicit
API retains the tactic's bounded default and does not make source recognition
or common-field irreducibility quotation complete. -/
meta def proveTotalReplay (prepared : Environment) : MetaM Expr := prepared.replayWith true

end Environment
end Hex.RCF.RealCoefficients.Coefficients
