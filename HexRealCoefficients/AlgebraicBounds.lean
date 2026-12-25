/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.CommonTactic
public import HexRealCoefficients.Registration

/-! Finite algebraic enclosures for composition with supplied constant bounds.
Approximation proposes endpoints; fixed-field literal replay proves containment.
The resulting proof contains no approximation or root-production call. -/

public section

namespace Hex.RCF.RealCoefficients.AlgebraicBounds

open Hex.OrderedFn.Oracle

/-- The bounds `[mkRat ln ld, mkRat un ud]` contain `x` when `ln / ld ≤ x ≤ un / ud`. -/
theorem contains_mkRat (ln un : Int) (ld ud : Nat)
    (ordered : mkRat ln ld ≤ mkRat un ud) (x : ℝ)
    (h : (((ln : ℚ) / (ld : ℚ) : ℚ) : ℝ) ≤ x ∧
      x ≤ (((un : ℚ) / (ud : ℚ) : ℚ) : ℝ)) :
    Contains ⟨mkRat ln ld, mkRat un ud, ordered⟩ x := by
  simpa only [Contains, Rat.mkRat_eq_div] using h

end Hex.RCF.RealCoefficients.AlgebraicBounds

public meta section

namespace Hex.RCF.RealCoefficients.AlgebraicBounds

open Hex Lean Meta Qq Hex.OrderedFn.Oracle

/-- The exact value of a closed algebraic source, through the same selected-field
presentation that proves its enclosures. -/
private meta def value (source : Expr) : MetaM RealAlgebraicNumber := do
  let general ← if (← RationalRoot.isNotation source) || (← RationalRoot.isRealPower source) then
      match ← RationalRoot.parameters? source with
      | .ok (some _) => pure false
      | .ok none =>
          if ← RationalRoot.hasSyntax source then
            throwError "rcf: algebraic enclosure needs a supported selected-field presentation"
          pure true
      | .error error => throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData error}"
    else pure false
  let value ← if general then do
      -- Authenticate before interval production. Degree one gives the exact
      -- selected value without imposing positivity or discarding original guards.
      let x : Q(ℝ) ← pure source
      let authenticated ← match ← (AlgebraicRoot.identifyCoordinates q($x ^ (1 / 1 : ℝ))
          source 1 Coefficients.prepare
          (CommonTactic.rcf.algebraic.commonDegree.get (← getOptions))).run with
        | .ok identity => pure identity
        | .error error => throwError "rcf: {error.toMessageData}"
      pure authenticated.value
    else do
      let (_, _, value) ← FieldRuntime.coefficient source
      pure value
  return value

/-- Prove the closed sentence `∀ _ : ℝ, φ source` by the existing exact frontend
selected for `source`. Decline, false, budget and replay failures do not start
another solver. -/
private meta def prove (source target : Expr) : MetaM Expr := do
  if ← Tactic.handlesCoefficient source then
    match ← Tactic.handle target with
    | .proved proof => pure proof
    | .failed message => throwError message
    | .declined => throwError "rcf: selected algebraic enclosure frontend declined"
  else
    let prepared ← match ← Coefficients.prepare target with
      | .ok prepared => pure prepared
      | .error (.unsupported _ _) =>
          throwError "rcf: algebraic enclosure needs a supported selected-field presentation"
      | .error error => throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData error}"
    prepared.prove

/-- Propose one enclosure and authenticate it through the existing finite
fixed-field checker. This bounded operation promises containment, not a width
or eventual success for every algebraic source presentation. -/
private meta def encloseCore (source : Expr) (request : Rat) : MetaM (Bounds × Expr) := do
  let value ← value source
  let precision := request.den.log2 + 2
  let some interval := rootInterval value precision |
    throwError "rcf: algebraic coefficient enclosure proposal failed"
  let bounds : Bounds := ⟨interval.lower.toRat, interval.upper.toRat, by
    exact (Dyadic.toRat_lt_toRat_iff.mpr interval.lt).le⟩
  let ln : Q(ℤ) := mkIntLit bounds.lower.num
  let ld : Q(ℕ) := mkNatLit bounds.lower.den
  let un : Q(ℤ) := mkIntLit bounds.upper.num
  let ud : Q(ℕ) := mkNatLit bounds.upper.den
  let lower : Q(ℚ) := q(($ln : ℚ) / ($ld : ℚ))
  let upper : Q(ℚ) := q(($un : ℚ) / ($ud : ℚ))
  let x : Q(ℝ) := source
  let target : Q(Prop) := q(∀ _ : ℝ, ($lower : ℝ) ≤ $x ∧ $x ≤ ($upper : ℝ))
  let proof ← prove source target
  let ordered ← mkDecideProof (← mkAppM ``LE.le
    #[← mkAppM ``mkRat #[ln, ld], ← mkAppM ``mkRat #[un, ud]])
  return (bounds, ← mkAppM ``contains_mkRat #[ln, un, ld, ud, ordered, source,
    mkApp proof q((0 : ℝ))])

/-- Enclose transactionally. Successful proof auxiliaries survive, caller
metavariables do not change, and every failure restores the complete state.
The returned containment proof is checked by the ordinary kernel. -/
meta def enclose (source : Expr) (request : Rat) : MetaM (Bounds × Expr) := do
  let saved ← saveState
  let (result, _) ← tryFinally' (withNewMCtxDepth do
    let (bounds, proof) ← encloseCore source request
    let proof ← instantiateMVars proof
    let lower ← mkAppM ``mkRat #[mkIntLit bounds.lower.num, mkNatLit bounds.lower.den]
    let upper ← mkAppM ``mkRat #[mkIntLit bounds.upper.num, mkNatLit bounds.upper.den]
    let ordered ← mkDecideProof (← mkAppM ``LE.le #[lower, upper])
    let literal ← mkAppM ``Bounds.mk #[lower, upper, ordered]
    let target ← mkAppM ``Contains #[literal, source]
    return (bounds, ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.AlgebraicBounds
      target proof))
    (fun result => do
      match result with
      | some _ => modify fun state => {state with
          mctx := saved.meta.mctx, postponed := saved.meta.postponed,
          zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds}
      | none => saved.restore)
  return result

/-- A real literal for `q`: an integer numeral, or a quotient of numerals. -/
private meta def literal (q : Rat) : MetaM Expr := do
  let natural (n : Nat) : MetaM Expr := mkNumeral (mkConst ``Real) n
  let numerator ← if q.num < 0 then mkAppM ``Neg.neg #[← natural q.num.natAbs]
    else natural q.num.natAbs
  if q.den == 1 then return numerator
  mkAppM ``HDiv.hDiv #[numerator, ← natural q.den]

/-- The rational value of a closed algebraic source, when its minimal polynomial
is linear, without a proof: a decision aid that never enters a proof. The
value is computed by the compiled field arithmetic, unchecked against the
source, so a wrong value can only misdirect a search. An irrational value, or
any ordinary failure, gives `none`; interruption and resource exhaustion remain
terminal. -/
meta def value? (source : Expr) : MetaM (Option Rat) := do
  let saved ← saveState
  try
    let q := (← withNewMCtxDepth (value source)).toRat?
    saved.restore
    return q
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    Core.checkMaxHeartbeats "rcf"
    saved.restore
    return none

/-- Whether a closed algebraic source has a nonnegative exact value, without a
proof: a decision aid like `value?`, which never enters a proof. Any ordinary
failure, including a source the exact frontend declines, gives `false`;
interruption and resource exhaustion remain terminal. -/
meta def nonnegative? (source : Expr) : MetaM Bool := do
  let saved ← saveState
  try
    let v ← withNewMCtxDepth (value source)
    saved.restore
    return Decidable.decide (0 ≤ v)
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    saved.restore
    return false

/-- The rational value of a closed algebraic source, when its minimal polynomial
is linear, with a proof of `source = q` for the literal `q`. Transactional like
`enclose`: successful proof auxiliaries survive, caller metavariables do not
change, and every failure restores the complete state. An irrational value, or
any other ordinary failure, gives `none`; interruption, resource exhaustion, the
maximum recursion depth, the kernel's included (`Retry.depthTag`), and a failed
invariant propagate. -/
meta def rational? (source : Expr) : MetaM (Option (Expr × Expr)) := do
  let saved ← saveState
  let (result, _) ← tryFinally' (withNewMCtxDepth do
    try
      let some q := (← value source).toRat? | return none
      let rhs ← literal q
      let x : Q(ℝ) := source
      let v : Q(ℝ) := rhs
      let proof ← instantiateMVars (← prove source q(∀ _ : ℝ, $x = $v))
      let proof ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.AlgebraicBounds
        q($x = $v) (mkApp proof q((0 : ℝ)))
      return some (rhs, proof)
    catch error =>
      if error.isInterrupt || error.isRuntime || Hex.RCF.invariant error then throw error
      Core.checkMaxHeartbeats "rcf"
      -- The kernel reports deep recursion as an ordinary error.
      if (← Retry.limit? error) == some Retry.depthTag then
        Retry.throwDepth (← Retry.namingDepth error.toMessageData)
      return none)
    (fun result => do
      match result with
      | some (some _) => modify fun state => {state with
          mctx := saved.meta.mctx, postponed := saved.meta.postponed,
          zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds}
      | _ => saved.restore)
  return result

end Hex.RCF.RealCoefficients.AlgebraicBounds
