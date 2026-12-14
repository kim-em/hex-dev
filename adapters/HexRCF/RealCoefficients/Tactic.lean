/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRCF.Tactic
public meta import HexRCF.RealCoefficients.FieldRuntime
public meta import HexRCF.RealCoefficients.SquareTwo
public meta import HexRCF.RealCoefficients.CubeTwo

public meta section

/-! Checked real-coefficient handler for the existing `rcf` tactic. -/

namespace Hex.RCF.RealCoefficients.Tactic

open Hex Lean Meta Qq

private meta def same (left right : Expr) : MetaM Bool := do
  let saved ← saveState
  let result ← isDefEq left right
  saved.restore
  return result

meta def positiveLowerBound (s : Q(DyadicSquare)) : MetaM Expr := do
  let goal : Q(Prop) := q(0 < ((($s).re - ($s).radiusHi).toRat : ℝ))
  let proof ← mkFreshExprMVar goal
  -- Decide the bound in `ℚ`: since Mathlib's v4.37 bump, `norm_num` pushes the
  -- `Dyadic.toRat` casts into `ℝ`, where `<` is only classically decidable.
  let remaining ← Lean.Elab.runTactic' proof.mvarId!
    (← `(tactic| exact Rat.cast_pos.mpr (by decide)))
  unless remaining.isEmpty do
    throwError "rcf: selected square has no checked positive lower bound"
  return ← instantiateMVars proof

meta def checkGuards (source : Reify.Source) : MetaM Unit := do
  for divisor in source.divisors do
    let divisor : Q(ℝ) := divisor
    let (lowered, equality) ← Reify.lowerWithProof #[] divisor
    let lowered : Q(ℝ) := lowered
    let goal : Q(Prop) := q($lowered ≠ 0)
    let proof ← mkFreshExprMVar goal
    let remaining ← Lean.Elab.runTactic' proof.mvarId! (← `(tactic| norm_num
      [RealAlgebraicNumber.ofRat_toReal]))
    unless remaining.isEmpty do
      throwError "rcf: could not prove a closed divisor nonzero"
    let proof ← mkAppM ``ne_of_eq_of_ne #[equality, ← instantiateMVars proof]
    unless ← isDefEq (← inferType proof) q($divisor ≠ 0) do
      throwError "rcf: closed-divisor proof has the wrong target"
    -- The guard proof is not part of the final proof, so this is its only
    -- kernel check.
    Hex.Reflect.kernelCheck proof

private meta def selectedArgs? (coefficient : Expr) :
    MetaM (Option (Array Expr × Option Expr)) := do
  unless coefficient.isAppOfArity ``RealAlgebraicNumber.toReal 1 do return none
  let argument := coefficient.appArg!
  -- Unfold one visible definition, preserving the selected constructor at
  -- the head. Imported opaque definitions have no accessible body here.
  let direct ←
    if argument.isAppOfArity ``Selected.real 10 ||
        argument.isAppOfArity ``Selected.field 11 then
      pure argument
    else
      pure ((← withTransparency .default (unfoldDefinition? argument)).getD argument)
  let selected ←
    if direct.isAppOfArity ``Selected.real 10 ||
        direct.isAppOfArity ``Selected.field 11 then
      pure direct
    else withTransparency .reducible (whnf argument)
  if selected.isAppOfArity ``Selected.real 10 then
    return some (selected.getAppArgs, none)
  if selected.isAppOfArity ``Selected.field 11 then
    let args := selected.getAppArgs
    return some (args.extract 0 10, some args[10]!)
  return none

private meta def proveSelected (source : Reify.Source) (args : Array Expr)
    (fieldValue? : Option Expr) : MetaM Expr := do
  checkGuards source
  let p ← FieldRuntime.evalZPoly args[0]!
  let s ← FieldRuntime.evalSquare args[1]!
  let formula ← FieldRuntime.evalFormula 1 source.formula
  let (quantifier, qf) ← match formula with
    | .quant q (.matrix qf) => pure (q, qf)
    | _ => throwError "rcf: expected one real quantifier over a matrix"
  let pExpr : Q(ZPoly) ← FieldLiteral.zpolyExpr p
  let sExpr : Q(DyadicSquare) ← FieldLiteral.squareExpr s
  let hwExpr ← mkDecideProof (q(atomWitness $pExpr $sExpr) : Q(Prop))
  let hpExpr ← mkDecideProof
    (q((mahlerPrec $pExpr : Int) ≤ ($sExpr).prec) : Q(Prop))
  let rootExpr ← mkAppM ``SimpleRoot.ofSquare #[pExpr, sExpr, hwExpr, hpExpr]
  if hw : atomWitness p s then
    if hp : (mahlerPrec p : Int) ≤ s.prec then
      let f ← match fieldValue? with
        | some v => FieldRuntime.evalRatPoly (← mkAppM ``PolyQuot.coeffs #[v])
        | none => pure (DensePoly.ofList [0, 1])
      let value : PolyQuot p (SimpleRoot.ofSquare p s hw hp) :=
        PolyQuot.ofSquare p s f hw hp
      let valuesExpr ← FieldLiteral.valuesExpr pExpr rootExpr (fun _ : Fin 1 => value)
      let formulaWhnf ← whnf source.formula
      let matrixExpr ← whnf formulaWhnf.getAppArgs.back!
      let qfExpr := matrixExpr.getAppArgs.back!
      let checkedIrred := args[7]!
      let instType ← mkAppM ``ZPoly.CheckedIrreducible #[pExpr]
      let proof ← if hi : ZPoly.isIrreducible p = true then
          if hd : 0 < p.natDegree then
            letI : p.CheckedIrreducible := ⟨hi, hd⟩
            withLocalDecl `inst .instImplicit instType fun inst => do
              let result ← FieldLiteral.proveRefining pExpr rootExpr valuesExpr qfExpr
                (fun _ : Fin 1 => value) qf quantifier
              pure (mkApp (← mkLambdaFVars #[inst] result) checkedIrred)
          else throwError "rcf: selected polynomial has zero degree"
        else throwError "rcf: selected polynomial is not irreducible"
      let valueZero := mkApp valuesExpr q((0 : Fin 1))
      let fExpr ← FieldLiteral.ratPolyExpr f
      let coordinate ← mkAppM ``PolyQuot.ofSquare
        #[pExpr, sExpr, fExpr, hwExpr, hpExpr]
      let hvalue ← mkEqRefl valueZero
      unless ← isDefEq (← inferType hvalue) (← mkAppM ``Eq #[valueZero, coordinate]) do
        throwError "rcf: literal generator coordinate differs from its selected root"
      let hreal ← mkDecideProof (q(($sExpr).meetsRealAxis = true) : Q(Prop))
      let eqVal ← match fieldValue? with
        | none => do
          mkAppM ``Selected.valuation
            #[pExpr, sExpr, hwExpr, hpExpr, args[4]!, args[5]!, args[6]!,
              checkedIrred, args[8]!, hreal, valuesExpr, hvalue]
        | some v => do
          let coeffs ← mkAppM ``PolyQuot.coeffs #[v]
          let goal ← mkAppM ``Eq #[coeffs, fExpr]
          let hcoeffMVar ← mkFreshExprMVar goal
          let remaining ← Lean.Elab.runTactic' hcoeffMVar.mvarId!
            (← `(tactic| decide +kernel))
          unless remaining.isEmpty do
            throwError "rcf: field coordinate coefficients differ from their literal encoding"
          let hcoeff ← instantiateMVars hcoeffMVar
          mkAppM ``Selected.field_valuation
            #[pExpr, sExpr, hwExpr, hpExpr, args[4]!, args[5]!, args[6]!,
              checkedIrred, args[8]!, hreal, v, fExpr, hcoeff, valuesExpr, hvalue]
      let congr ← withLocalDeclD `ρ (← inferType source.valuation) fun ρ => do
        let body ← mkAppM ``Hex.RealFormula.Prenex.toProp #[source.formula, ρ]
        mkAppM ``congrArg #[← mkLambdaFVars #[ρ] body, eqVal]
      let specialized ← mkAppM ``Eq.mp #[congr, proof]
      let final ← mkAppM ``Iff.mp #[source.proof, specialized]
      return final
    else throwError "rcf: selected square has insufficient precision"
  else throwError "rcf: selected square failed its root witness"

private meta def proveNamedRoot (source : Reify.Source) : MetaM Expr := do
  unless source.coefficients.size == 1 do
    throwError "rcf: this algebraic-coefficient path needs one coefficient"
  checkGuards source
  let isSquare ← same source.coefficients[0]! q(Real.sqrt 2)
  let isCube ← same source.coefficients[0]! q((2 : ℝ) ^ (1 / 3 : ℝ))
  let isFieldCube ← same source.coefficients[0]! q(CubeTwo.shifted.toReal)
  unless isSquare || isCube || isFieldCube do
    throwError "rcf: this coefficient is not supported by the selected-root adapter"
  let formula ← FieldRuntime.evalFormula 1 source.formula
  let (quantifier, qf) ← match formula with
    | .quant q (.matrix qf) => pure (q, qf)
    | _ => throwError "rcf: expected one real quantifier over a matrix"
  let (_, _, coefficient) ← FieldRuntime.coefficient
    (if isFieldCube then q(CubeTwo.realAlgebraic.toReal) else source.coefficients[0]!)
  let a := coefficient.toAlgebraic
  let s := a.rep.1.square
  let expected := if isSquare then SquareTwo.polynomial else CubeTwo.polynomial
  unless a.p == expected do
    throwError "rcf: coefficient has a different defining polynomial"
  if hw : atomWitness a.p s then
    if hp : (mahlerPrec a.p : Int) ≤ s.prec then
      let generator : PolyQuot a.p (SimpleRoot.ofSquare a.p s hw hp) :=
        PolyQuot.ofSquare a.p s (DensePoly.ofList [0, 1]) hw hp
      let value := if isFieldCube then 1 + generator else generator
      let pExpr : Q(ZPoly) ← FieldLiteral.zpolyExpr a.p
      let sExpr : Q(DyadicSquare) ← FieldLiteral.squareExpr s
      let hwExpr ← mkDecideProof (q(atomWitness $pExpr $sExpr) : Q(Prop))
      let hpExpr ← mkDecideProof
        (q((mahlerPrec $pExpr : Int) ≤ ($sExpr).prec) : Q(Prop))
      let rootExpr ← mkAppM ``SimpleRoot.ofSquare #[pExpr, sExpr, hwExpr, hpExpr]
      let valuesExpr ← FieldLiteral.valuesExpr pExpr rootExpr (fun _ : Fin 1 => value)
      let formulaWhnf ← whnf source.formula
      let matrixExpr ← whnf formulaWhnf.getAppArgs.back!
      let qfExpr := matrixExpr.getAppArgs.back!
      let witness ← mkAppM ``ZPoly.IrredWitness.eisenstein #[mkNatLit 2, mkIntLit 0]
      let irred ← mkDecideProof
        (q(ZPoly.checkIrredWitness $pExpr (.eisenstein 2 0) = true) : Q(Prop))
      let degree ← mkDecideProof (q(0 < ($pExpr).natDegree) : Q(Prop))
      let irreducible ← mkAppM ``Field.checkedIrreducible
        #[pExpr, witness, irred, degree]
      let instType ← mkAppM ``ZPoly.CheckedIrreducible #[pExpr]
      let proof ← withLocalDecl `inst .instImplicit instType fun inst => do
        let result ← FieldLiteral.proveRefining pExpr rootExpr valuesExpr qfExpr
          (fun _ : Fin 1 => value) qf quantifier
        return mkApp (← mkLambdaFVars #[inst] result) irreducible
      let hreal ← mkDecideProof (q(($sExpr).meetsRealAxis = true) : Q(Prop))
      let coordinate ← mkAppM
        (if isSquare then ``SquareTwo.coordinate else if isFieldCube then
          ``CubeTwo.shiftedCoordinate else ``CubeTwo.coordinate)
        #[sExpr, hwExpr, hpExpr]
      let valueZero := mkApp valuesExpr q((0 : Fin 1))
      let hvalue ← if isFieldCube then
          let left ← mkAppM ``PolyQuot.coeffs #[valueZero]
          let right ← mkAppM ``PolyQuot.coeffs #[coordinate]
          let coeffs ← mkDecideProof (← mkAppM ``Eq #[left, right])
          mkAppM ``PolyQuot.ext #[coeffs]
        else do
          let coordinateProof ← mkEqRefl valueZero
          unless ← isDefEq (← inferType coordinateProof) (← mkAppM ``Eq #[valueZero, coordinate]) do
            throwError "rcf: literal coefficient differs from its selected-root coordinate"
          pure coordinateProof
      let eqVal ← if isSquare then
          let hpositive ← positiveLowerBound sExpr
          mkAppM ``SquareTwo.valuation
            #[sExpr, hwExpr, hpExpr, hreal, hpositive, valuesExpr, hvalue]
        else if isFieldCube then
          mkAppM ``CubeTwo.valuationShifted
            #[sExpr, hwExpr, hpExpr, hreal, valuesExpr, hvalue]
        else
          mkAppM ``CubeTwo.valuation
            #[sExpr, hwExpr, hpExpr, hreal, valuesExpr, hvalue]
      let congr ← withLocalDeclD `ρ (← inferType source.valuation) fun ρ => do
        let body ← mkAppM ``Hex.RealFormula.Prenex.toProp #[source.formula, ρ]
        mkAppM ``congrArg #[← mkLambdaFVars #[ρ] body, eqVal]
      let specialized ← mkAppM ``Eq.mp #[congr, proof]
      let final ← mkAppM ``Iff.mp #[source.proof, specialized]
      return final
    else throwError "rcf: selected square has insufficient precision"
  else throwError "rcf: selected square failed its root witness"

private meta def shiftedCoefficient (argument : Expr) : MetaM Bool := do
  let mut e := argument
  for _ in [:16] do
    if e.isConstOf ``CubeTwo.shifted then return true
    if e.isAppOfArity ``RealAlgebraicNumber.ofAlgebraic 2 ||
        e.isAppOfArity ``Coefficients.ofField 2 then return false
    let some next ← withTransparency .default (unfoldDefinition? e) | return false
    e := next
  return false

/-- Bare source coordinates handled by the existing single-coefficient frontend.
The common-field frontend uses the same predicate, together with rational
original divisors, to preserve its priority for these coordinates. Maximal
closed arithmetic around a named generator uses the common-field frontend.
Closed field computations are classified by their constructors, without reducing the
canonical-number conversion merely to compare with a named fixture. -/
meta def handlesCoefficient (coefficient : Expr) : MetaM Bool := do
  if (← selectedArgs? coefficient).isSome then return true
  if coefficient.isAppOfArity ``Real.sqrt 1 then
    return ← same coefficient q(Real.sqrt 2)
  if coefficient.isAppOfArity ``Real.rpow 2 ||
      (coefficient.isAppOfArity ``HPow.hPow 6 &&
        coefficient.getAppArgs[1]!.isConstOf ``Real) then
    return ← same coefficient q((2 : ℝ) ^ (1 / 3 : ℝ))
  if coefficient.isAppOfArity ``RealAlgebraicNumber.toReal 1 then
    return ← shiftedCoefficient coefficient.appArg!
  return false

/-- The result of preparing a target in `CommonTactic.handle`, which then
declined it. `handle` is the next registered handler, and the dispatcher first
restores the state the declining handler started from. The result is reused
only in that same environment and local context, with the same options and
`Meta` configuration, for the same target, and only if every constant it refers
to is still present: the restore drops whatever the preparation added to the
environment. Concurrent elaboration can replace or take an offer meant for
another call; the handler then prepares the target itself. -/
structure Offered where
  private env : Environment
  private lctx : LocalContext
  private options : Options
  private config : UInt64
  private target : Expr
  private result : Except Hex.RealFormula.Reify.Error Reify.Source

private meta initialize offeredRef : IO.Ref (Option Offered) ← IO.mkRef none

private meta unsafe def sameObjectUnsafe {α : Type} (a b : α) : Bool := ptrEq a b

/-- Pointer equality. A stored object is kept alive by its reference, so its
address cannot be reused by a different object. -/
@[implemented_by sameObjectUnsafe]
private meta opaque sameObject {α : Type} (a b : α) : Bool

private meta def expressions (source : Reify.Source) : Array Expr :=
  #[source.original, source.sentence, source.sentenceProof, source.formula,
    source.valuation, source.proof] ++ source.coefficients ++ source.divisors

/-- Prepare `target` as `handle` does, together with the result to offer
`handle` if the caller declines. -/
meta def prepareOffered (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Reify.Source × Option Offered) := do
  offeredRef.set none
  let env ← getEnv
  let result ← Reify.prepare target
  let reusable := match result with
    | .ok source => !(expressions source).any Expr.hasMVar
    | .error (.unsupported _ _) => true
    | .error _ => false
  unless reusable && !target.hasMVar do return (result, none)
  let lctx ← getLCtx
  let options ← getOptions
  let config := (← getConfigWithKey).key
  return (result, some { env, lctx, options, config, target, result })

/-- Offer a preparation to `handle`, just before declining. -/
meta def offer (offered? : Option Offered) : MetaM Unit :=
  offeredRef.set offered?

/-- The offered preparation of `target`, if it was made from the current
environment and local context and its constants are all still present;
otherwise prepare `target`. -/
private meta def prepare (offered? : Option Offered) (target : Expr) :
    MetaM (Except Hex.RealFormula.Reify.Error Reify.Source) := do
  if let some offered := offered? then
    if sameObject offered.env (← getEnv) && sameObject offered.lctx (← getLCtx) &&
        offered.options == (← getOptions) && offered.config == (← getConfigWithKey).key &&
        offered.target == target then
      let env ← getEnv
      let present := match offered.result with
        | .ok source => (expressions source).all fun e =>
            e.getUsedConstants.all env.contains
        | .error _ => true
      if present then return offered.result
  Reify.prepare target

@[rcf_handler] meta def handle : Handler := fun target => do
  -- Take any offer first, so that it never outlives this call.
  let offered? ← offeredRef.swap none
  if ← Registration.deferExact target then return .declined
  let source ← match ← prepare offered? target with
    | .ok source => pure source
    | .error (.unsupported _ _) => return .declined
    | .error error => return .failed (Hex.RealFormula.Reify.Error.toMessageData error)
  if source.coefficients.size != 1 then return .declined
  let coefficient := source.coefficients[0]!
  if let some (args, fieldValue?) ← selectedArgs? coefficient then
    return .proved (← proveSelected source args fieldValue?)
  if !(← handlesCoefficient coefficient) then return .declined
  return .proved (← proveNamedRoot source)

end Hex.RCF.RealCoefficients.Tactic
