/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRCF.Tactic
public meta import HexRealCoefficients.FieldRuntime
public meta import HexRealCoefficients.FieldCompile

public meta section

/-! Checked real-coefficient handler for the existing `rcf` tactic. -/

namespace Hex.RCF.RealCoefficients.Tactic

open Hex Lean Meta Qq

/-- Prove `0 < s.re - s.radiusHi` for the selected square `s`, deciding the inequality in `ℚ`;
throws an error if it does not hold. -/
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

/-- Prove that every closed divisor of `source` is nonzero, using `norm_num` on its lowered
form, and kernel-check each proof; throws an error if one cannot be proved. -/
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

/-- The selected-root arguments of a direct `RealAlgebraicNumber.toReal a`. The
original `a` is tried, then one default-transparency unfold of it, then reducible
weak-head normalization of the original. The result is the ten `Selected.real`
arguments and, for `Selected.field`, its field element; `none` otherwise. -/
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

/-- Check the divisor guards and require one quantifier over a matrix. The
polynomial and square are quoted and must have a root witness and enough
precision, and the polynomial must be irreducible of positive degree. Any field
payload is compiled and the fixed-field sentence is replayed by
`FieldLiteral.proveRefining`, using the source's checked irreducibility instance
in the proof; a replayed false verdict is reported there. The square must meet
the real axis and any original payload coefficients must equal the quoted
coordinates; a successful proof is transported back by the selected-root
valuation equality and the source equivalence. -/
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
      let irreducible := ZPoly.isIrreducible p
      let f ← match fieldValue? with
        | some v => do
          let leaf e := do FieldRuntime.evalRatPoly (← mkAppM ``PolyQuot.coeffs #[e])
          -- A `QAdjoin` payload has an irreducible presentation; any other
          -- presentation is rejected before its payload is evaluated.
          if hi : irreducible = true then
            if hd : 0 < p.natDegree then
              let value ← letI : p.CheckedIrreducible := .ofIsIrreducible hi hd
                FieldCompile.payload (p := p) (root := SimpleRoot.ofSquare p s hw hp)
                  (← mkAppM ``RealAlgebraicNumber.toAlgebraic
                    #[← mkAppM ``Selected.real args]) leaf v
              pure value.coeffs
            else throwError "rcf: selected polynomial has zero degree"
          else throwError "rcf: selected polynomial is not irreducible"
        | none => pure (DensePoly.ofList [0, 1])
      let value : PolyQuot p (SimpleRoot.ofSquare p s hw hp) :=
        PolyQuot.ofSquare p s f hw hp
      let valuesExpr ← FieldLiteral.valuesExpr pExpr rootExpr (fun _ : Fin 1 => value)
      let formulaWhnf ← whnf source.formula
      let matrixExpr ← whnf formulaWhnf.getAppArgs.back!
      let qfExpr := matrixExpr.getAppArgs.back!
      let checkedIrred := args[7]!
      let instType ← mkAppM ``ZPoly.CheckedIrreducible #[pExpr]
      let proof ← if hi : irreducible = true then
          if hd : 0 < p.natDegree then
            letI : p.CheckedIrreducible := .ofIsIrreducible hi hd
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

/-- Bare selected-root coordinates handled by the existing single-coefficient
frontend. The common-field frontend uses the same predicate, together with
rational original divisors, to preserve its priority for these coordinates.
Every other closed coefficient, including closed arithmetic around a selected
generator, uses the common-field frontend. Selected roots are classified by
their constructors. -/
meta def handlesCoefficient (coefficient : Expr) : MetaM Bool := do
  return (← selectedArgs? coefficient).isSome

/-- The part of `handle` after source preparation, for a caller that has
already prepared the target. -/
meta def proveSource (source : Reify.Source) : MetaM HandlerResult := do
  if source.coefficients.size != 1 then return .declined
  let coefficient := source.coefficients[0]!
  let some (args, fieldValue?) ← selectedArgs? coefficient | return .declined
  return .proved (← proveSelected source args fieldValue?)

/-- The single-coefficient frontend for one bare selected-root coordinate; it
declines every other source. When the common-field frontend is loaded, its
registered handler `CommonTactic.dispatch` tries that frontend first and passes
its prepared source to `proveSource`. -/
meta def handle : Handler := fun target => do
  if ← Registration.deferExact target then return .declined
  let source ← match ← Reify.prepare target with
    | .ok source => pure source
    | .error (.unsupported _ _) => return .declined
    | .error error => return .failed (Hex.RealFormula.Reify.Error.toMessageData error)
  proveSource source

/-- The registered single-coefficient handler, for an environment without the
common-field frontend. With it, `CommonTactic.dispatch` already ran `handle`'s
work, so this declines. -/
@[rcf_handler] meta def single : Handler := fun target => do
  if (← handlerNames).contains `Hex.RCF.RealCoefficients.CommonTactic.dispatch then
    return .declined
  handle target

end Hex.RCF.RealCoefficients.Tactic
