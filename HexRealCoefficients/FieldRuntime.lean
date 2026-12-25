/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.FieldLiteral
public meta import HexRealCoefficients.Reify
public meta import HexRealCoefficients.Interpret
public meta import HexRCF.Reify
public meta import HexRealCoefficients.Selected
public meta import HexRealCoefficients.FieldCompile

public meta section

/-! Evaluate checked source coefficients and shared formulas during search. -/

namespace Hex.RCF.RealCoefficients.FieldRuntime

open Lean Meta Qq

/-- Run a native evaluation under a `Hex.EvalLimit.Limit`, so that the compiled
fixed-field powers and inverses it performs poll the elaboration's heartbeat limit and
cancellation and decline an operation above `FieldCompile.fieldWorkLimit` before it runs.
`evalRatPoly`, which evaluates payload leaves as written, runs under it; the other
evaluators run library constructions of already bounded values and are not limited. A
stopped evaluation's value is never used: an interruption is rethrown by
`Core.checkSystem`, and a declined operation is reported by name. The code the leaf runs,
library code included, sees the substitute a refused operation returns, and a cache it
fills keeps it, as `Hex.EvalLimit` describes. -/
meta def limited (act : MetaM α) : MetaM α := do
  let ctx ← readThe Core.Context
  let deadline := if ctx.maxHeartbeats == 0 then none
    else some (ctx.initHeartbeats + ctx.maxHeartbeats)
  let (a, stopped) ← Hex.EvalLimit.withLimit
    { work := FieldCompile.fieldWorkLimit, deadline, cancel := ctx.cancelTk? } act
  match stopped with
  | none => return a
  | some .interrupted =>
    Core.checkSystem "rcf field evaluation"
    throwError "rcf: field evaluation was interrupted"
  | some (.work limit requested) =>
    throwError "rcf: {FieldCompile.fieldWorkName} exceeded: limit {limit}, \
      requested {requested}"

private meta unsafe def evalRealUnsafe (e : Expr) : MetaM RealAlgebraicNumber :=
  evalExpr RealAlgebraicNumber (mkConst ``RealAlgebraicNumber) e

/-- Evaluate a closed `RealAlgebraicNumber` expression natively. -/
@[implemented_by evalRealUnsafe]
meta opaque evalReal (e : Expr) : MetaM RealAlgebraicNumber

private meta unsafe def evalZPolyUnsafe (e : Expr) : MetaM ZPoly :=
  evalExpr ZPoly (mkConst ``ZPoly) e

/-- Evaluate a closed `ZPoly` expression natively. -/
@[implemented_by evalZPolyUnsafe]
meta opaque evalZPoly (e : Expr) : MetaM ZPoly

private meta unsafe def evalSquareUnsafe (e : Expr) : MetaM DyadicSquare :=
  evalExpr DyadicSquare (mkConst ``DyadicSquare) e

/-- Evaluate a closed `DyadicSquare` expression natively. -/
@[implemented_by evalSquareUnsafe]
meta opaque evalSquare (e : Expr) : MetaM DyadicSquare

/-- Evaluate the rational polynomial under `limited`, which applies the field-work
bound and the caller's heartbeat deadline and cancellation token. -/
private meta unsafe def evalRatPolyUnsafe (e : Expr) : MetaM (DensePoly Rat) := do
  limited (evalExpr (DensePoly Rat) q(DensePoly Rat) e)

/-- Evaluate a closed `DensePoly Rat` expression natively, under `limited`. -/
@[implemented_by evalRatPolyUnsafe]
meta opaque evalRatPoly (e : Expr) : MetaM (DensePoly Rat)

private meta unsafe def evalRatPolysUnsafe (e : Expr) : MetaM (List (DensePoly Rat)) := do
  evalExpr (List (DensePoly Rat)) q(List (DensePoly Rat)) e

/-- Evaluate a closed `List (DensePoly Rat)` expression natively. -/
@[implemented_by evalRatPolysUnsafe]
meta opaque evalRatPolys (e : Expr) : MetaM (List (DensePoly Rat))

private meta unsafe def evalFormulaUnsafe (n : Nat) (e : Expr) :
    MetaM (RealFormula.Prenex n) :=
  evalExpr (RealFormula.Prenex n)
    (mkApp (mkConst ``RealFormula.Prenex) (mkNatLit n)) e

/-- Evaluate a closed `RealFormula.Prenex n` expression natively. -/
@[implemented_by evalFormulaUnsafe]
meta opaque evalFormula (n : Nat) (e : Expr) : MetaM (RealFormula.Prenex n)

/-- Prove routine closed nonnegativity obligations of radical bases.
Decline restores state; interruption and elaboration resource failures remain
terminal. System checks keep ordinary proof-search decline separate from
exhausted elaboration. -/
meta def nonnegative (source : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  let (result,_) ← tryFinally' (withIncRecDepth do
    Core.checkSystem "rcf nonnegativity"
    let x : Q(ℝ) := source
    let goal : Q(Prop) := q(0 ≤ $x)
    let candidate ← mkFreshExprMVar goal
    try
      let remaining ← Lean.Elab.runTactic' candidate.mvarId! (← `(tactic| norm_num))
      Core.checkSystem "rcf nonnegativity"
      if remaining.isEmpty then return some (← instantiateMVars candidate)
    catch _ =>
      -- Core's standard handler already rethrows tagged resource/interrupt
      -- exceptions. Recheck limits before an ordinary proof-search decline.
      Core.checkSystem "rcf nonnegativity"
    return none) fun result => do
      match result with
      | some (some _) => pure ()
      | _ => saved.restore
  return result

/-- Unfold `e` at default transparency, at most eight times, until `predicate` holds. -/
meta def unfoldHead? (e : Expr) (predicate : Expr → Bool) : MetaM (Option Expr) := do
  let mut current := e
  for _ in [:8] do
    if predicate current then return some current
    let some next ← withTransparency .default (unfoldDefinition? current) |
      return none
    current := next
  return none

/-- The selected-field flag, generator and `QAdjoin` payload of a `Selected.field`,
`Coefficients.ofField` or converted `RealAlgebraicNumber.ofAlgebraic` value. -/
meta def fieldArgs? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let some field ← unfoldHead? e (fun x =>
      x.isAppOfArity ``Selected.field 11 ||
        x.isAppOfArity ``Coefficients.ofField 2 ||
        x.isAppOfArity ``RealAlgebraicNumber.ofAlgebraic 2) | return none
  if field.isAppOfArity ``Selected.field 11 then
    let args := field.getAppArgs
    let generator ← mkAppM ``Selected.real (args.extract 0 10)
    return some (true, generator, args[10]!)
  let args := field.getAppArgs
  if field.isAppOfArity ``Coefficients.ofField 2 then
    return some (false, args[0]!, args[1]!)
  let some converted ← unfoldHead? args[0]!
      (·.isAppOfArity ``QAdjoin.toAlgebraicNumber 2) | return none
  let convertedArgs := converted.getAppArgs
  let some generator ← unfoldHead? convertedArgs[0]!
      (·.isAppOfArity ``RealAlgebraicNumber.toAlgebraic 1) | return none
  -- Proof irrelevance identifies the caller's reality proof with `ofField`'s
  -- proof, while its algebraic value and selected generator remain unchanged.
  return some (false, generator.appArg!, convertedArgs[1]!)

/-- Bound every fixed-field payload of an interpreted value with `FieldCompile.payload`
before the value is evaluated natively. Generators are bounded first. Proofs and types
are erased by evaluation, so they are not visited. -/
meta partial def boundPayloads (value : Expr) : MetaM Unit := do
  let visited ← IO.mkRef ({} : ExprSet)
  let rec go (e : Expr) : MetaM Unit := do
    if (← visited.get).contains e then return
    visited.modify (·.insert e)
    match e with
    | .letE _ _ bound body _ => go (body.instantiate1 bound)
    | .mdata _ b => go b
    | .app .. =>
      if e.getAppFn.isConst then
        if let some (_, generator, payload) ← fieldArgs? e then
          go generator
          let g := (← evalReal generator).toAlgebraic
          let leaf e := do evalRatPoly (← mkAppM ``PolyQuot.coeffs #[e])
          -- The value is evaluated natively below, which evaluates the base of
          -- `x ^ 0` too, so every base is bounded here.
          let _ ← FieldCompile.payload (p := g.p) (root := g.x)
            (← mkAppM ``RealAlgebraicNumber.toAlgebraic #[generator]) leaf payload
            (pruneZero := false)
          return
      for arg in e.getAppArgs do
        let erased ← try pure ((← isProof arg) || (← isType arg)) catch _ => pure true
        unless erased do go arg
    | _ => pure ()
  go value

/-- Interpret one source scalar through the existing algebraic-number API,
then run only that executable construction during certificate search. -/
meta def coefficient (source : Expr) : MetaM (Expr × Expr × RealAlgebraicNumber) := do
  let config : Hex.RealFormula.Reify.Config := {}
  let state : Hex.RealFormula.Reify.State :=
    { config, budget := .ofBudget config.ring.budget }
  let outcome ← ((Coefficients.interpret source nonnegative).run state).run
  let (.ok (prepared, _)) := outcome |
    match outcome with
    | .error error =>
        throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData error}"
    | .ok _ => unreachable!
  boundPayloads prepared.value
  return (prepared.value, prepared.proof, ← evalReal prepared.value)

end Hex.RCF.RealCoefficients.FieldRuntime
