/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Field
public meta import HexRealCoefficients.Tactic
public meta import HexRealCoefficients.EvalGuard

public section
/-! `polynomial` gives the denominator-cleared equation for a positive rational
root, and `selected` identifies the root selected by a checked positive
real-axis enclosure. `hasSyntax` tests the root notation and rational
syntax. `parameters?` checks that syntax before bounded normalization and
recognizes a positive rational base and reciprocal natural degree.
`identify` proves the equality to the original root expression. -/

namespace Hex.RCF.RealCoefficients.RationalRoot

/-- The denominator-cleared equation of a positive rational root. Its selected
embedding is authenticated by a real-axis isolating square. -/
@[expose] def polynomial (base : Rat) (degree : Nat) : ZPoly :=
  DensePoly.monomial degree (base.den : Int) - DensePoly.C base.num

/-- Over the reals, `polynomial base degree` is `den * X ^ degree - num`, where `num / den`
is `base` in lowest terms. -/
theorem interpret (base : Rat) (degree : Nat) :
    LiteralSign.realPoly (ZPoly.toRatPoly (polynomial base degree)) =
      Polynomial.C (base.den : ℝ) * (Polynomial.X : Polynomial ℝ) ^ degree -
        Polynomial.C (base.num : ℝ) := by
  ext i
  simp [LiteralSign.realPoly, polynomial, HexPolyTheory.Interpret.coeff_interpret,
    ZPoly.coeff_toRatPoly, DensePoly.coeff_monomial,
    DensePoly.coeff_C, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  simp only [← Polynomial.C_eq_intCast, Polynomial.coeff_C]
  split_ifs <;> norm_num

/-- For nonzero `degree`, if a checked dyadic square `s` for `polynomial base degree` meets the
real axis and `0 < (s.re - s.radiusHi).toRat`, the real part of the root it selects is
`(base : ℝ) ^ (1 / (degree : ℝ))`. -/
theorem selected (base : Rat) (degree : Nat) (hdegree : degree ≠ 0)
    (s : DyadicSquare)
    (hw : atomWitness (polynomial base degree) s)
    (hp : (mahlerPrec (polynomial base degree) : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true)
    (hpositive : 0 < ((s.re - s.radiusHi).toRat : ℝ)) :
    (Field.literalRep (polynomial base degree) s hw hp).root.re =
      (base : ℝ) ^ (1 / (degree : ℝ)) := by
  let rep := Field.literalRep (polynomial base degree) s hw hp
  have hroot := Field.literalRep_root (polynomial base degree) s hw hp hreal
  rw [interpret] at hroot
  have hproduct : (base.den : ℝ) * rep.root.re ^ degree = (base.num : ℝ) := by
    simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hroot
  have hden : (base.den : ℝ) ≠ 0 := by exact_mod_cast base.den_nz
  have hpower : rep.root.re ^ degree = (base : ℝ) := by
    rw [Rat.cast_def]
    exact (eq_div_iff hden).mpr (by simpa only [mul_comm] using hproduct)
  have hpos : 0 < rep.root.re := hpositive.trans
    (Field.literalRep_bounds (polynomial base degree) s hw hp).1
  rw [← hpower, one_div, Real.pow_rpow_inv_natCast hpos.le hdegree]

end Hex.RCF.RealCoefficients.RationalRoot

public meta section
namespace Hex.RCF.RealCoefficients.RationalRoot
open Hex Lean Meta Qq Hex.RealFormula.Reify

/-- The positive rational base and natural degree of a recognized real root expression
`base ^ (1 / degree)`. -/
structure Parameters where
  /-- The positive rational base. -/
  base : Rat
  /-- The degree of the root. -/
  degree : Nat
  deriving Inhabited

/-- Detect root notation without treating natural powers as atomic leaves. The power's
exponent type argument is tested up to reducible unfolding, as `isRealExponent` tests an
exponent's type. A type argument under a binder is tested syntactically. -/
def isNotation (source : Expr) : MetaM Bool := do
  let e := source.consumeMData
  if e.isAppOfArity ``Real.sqrt 1 || e.isAppOfArity ``Real.rpow 2 then return true
  unless e.isAppOfArity ``HPow.hPow 6 do return false
  let type := e.getAppArgs[1]!
  if type.hasLooseBVars then return type.consumeMData.isConstOf ``Real
  return (← whnfR type).isConstOf ``Real

/-- Typed real-power admission, shared with enclosure dispatch. Test the
exponent's inferred type, independently of the explicit power type arguments. -/
def isRealPower (source : Expr) : MetaM Bool := do
  let e := source.consumeMData
  unless e.isAppOfArity ``HPow.hPow 6 do return false
  if e.getAppArgs[5]!.hasLooseBVars then return false
  if ← isRealExponent e.getAppArgs[5]! then return true
  if ← isNatExponent e.getAppArgs[5]! then return false
  -- Wider than `isRealExponent`: an exponent type only definitionally `ℝ` (`id ℝ`, a `def`)
  -- reaches the bounded admission here and is refused, never the unbounded fallback.
  withNewMCtxDepth <| isDefEq (← inferType e.getAppArgs[5]!) q(ℝ)

mutual

/-- Check scalar syntax without computing its value or coefficient size.
The shared arithmetic reifier still validates instances and performs all
bounded normalization. Unsupported operands must not be hidden by exhaustion.
Answers are cached by pointer, so a shared subterm is checked once. -/
private partial def rationalSyntaxGo (source : Expr) :
    StateRefT (Std.HashMap Sym.ExprPtr Bool) MetaM Bool := do
  let key : Sym.ExprPtr := { expr := source }
  if let some b := (← get)[key]? then return b
  let b ← rationalSyntaxStep source
  modify (·.insert key b)
  return b

/-- Whether `source` has the shape of rational arithmetic: literals, supported casts,
and arithmetic operands, with a literal natural exponent for powers, and for
scientific notation a recognisable natural exponent and a mantissa that passes
the same test. Instances and values are checked later, by bounded rational
evaluation. One step of `rationalSyntaxGo`, which caches by pointer. -/
private partial def rationalSyntaxStep (source : Expr) :
    StateRefT (Std.HashMap Sym.ExprPtr Bool) MetaM Bool := do
  let e := source.consumeMData
  if (getRawNatValue? e).isSome then return true
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return (getRawNatValue? args[1]!).isSome
  if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
    return ← rationalSyntaxGo args[2]!
  if [``Int.cast, ``Nat.cast, ``Rat.cast, ``RatCast.ratCast, ``Int.ofNat,
      ``Int.negOfNat, ``Rat.ofInt].any (op == some ·) && !args.isEmpty then
    return ← rationalSyntaxGo args.back!
  if e.isAppOfArity ``Int.negSucc 1 then return ← rationalSyntaxGo args[0]!
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
      args.size == 6 then
    return (← rationalSyntaxGo args[4]!) && (← rationalSyntaxGo args[5]!)
  if e.isAppOfArity ``HPow.hPow 6 then
    unless ← isNatExponent args[5]! do return false
    return (← natExponent? args[5]!).isSome && (← rationalSyntaxGo args[4]!)
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    return (← getNatValue? args[4]!).isSome && (← rationalSyntaxGo args[2]!)
  return false

end

private def rationalSyntax (source : Expr) : MetaM Bool :=
  (rationalSyntaxGo source).run' {}

/-- The base and exponent of `√a`, `Real.rpow a b` or a real power `a ^ b`, each
with its sources lowered; `none` for any other source. -/
private def parts? (original : Expr) : MetaM (Option (Expr × Expr)) := do
  let source := original.consumeMData
  let args := source.getAppArgs
  let square := source.isAppOfArity ``Real.sqrt 1
  let realPower ← isRealPower source
  let parts := if square then some (args[0]!, q((1 / 2 : ℝ)))
    else if source.isAppOfArity ``Real.rpow 2 then some (args[0]!, args[1]!)
    else if realPower then some (args[4]!, args[5]!) else none
  let some (base, exponent) := parts | return none
  return some (← Reify.lowerSources #[] base, ← Reify.lowerSources #[] exponent)

/-- Syntactic admission precedes whole-root rational normalization. A refusal
must not reach an unbounded rational fallback through root notation. -/
def hasSyntax (original : Expr) : MetaM Bool := do
  let some (base, exponent) ← parts? original | return false
  return (← rationalSyntax base) && (← rationalSyntax exponent)

/-- Recognize a positive rational base and reciprocal natural degree. Shared
reflection limits remain structured errors; source admission retains every
original base/exponent divisor before this classification. -/
def parameters? (original : Expr) (config : Hex.RealFormula.Reify.Config := {}) :
    MetaM (Except Error (Option Parameters)) := do
  let some (base, exponent) ← parts? original | return .ok none
  unless ← rationalSyntax base do return .ok none
  unless ← rationalSyntax exponent do return .ok none
  let action : ReifyM Nat := do
    let degree ← Coefficients.rootDegree exponent
    let _ ← Coefficients.admitRational base
    return degree
  let degree ← match ← (action.run
      {config, budget := .ofBudget config.ring.budget}).run with
    | .error error => return .error error
    | .ok (degree, _) => pure degree
  let .ok value ← (Hex.RCF.Reify.recognizeCoefficient base).run | return .ok none
  unless 0 < value do return .ok none
  return .ok (some ⟨value, degree⟩)

/-- Prove the selected positive-root notation equals the original source,
using checked source lowering. This does not discharge source divisors. -/
private def identifyCore (source : Expr) (parameters : Parameters) : MetaM Expr := do
  let num : Q(ℤ) := mkIntLit parameters.base.num
  let den : Q(ℕ) := mkNatLit parameters.base.den
  let degree : Q(ℕ) := mkNatLit parameters.degree
  let canonical : Q(ℝ) := q(((mkRat $num $den : ℚ) : ℝ) ^ (1 / ($degree : ℝ)))
  let (lowered, equality) ← Reify.lowerWithProof #[] source
  let goal ← mkFreshExprMVar (← mkEq canonical lowered)
  let remaining ← Elab.runTactic' goal.mvarId!
    (← `(tactic| norm_num [Real.sqrt_eq_rpow, mkRat]))
  unless remaining.isEmpty do
    throwError "rcf: positive rational-root alias did not normalize"
  let proof ← mkEqTrans (← instantiateMVars goal) (← mkEqSymm equality)
  Hex.RCF.checkProof `Hex.RCF.RealCoefficients.RationalRoot
    (← mkEq canonical source) proof

/-- Alias identification restores the backtrackable caller state on refusal. -/
def identify (source : Expr) (parameters : Parameters) : MetaM Expr := do
  let saved ← saveState
  let (result, _) ← tryFinally' (identifyCore source parameters)
    (fun result => unless result.isSome do saved.restore)
  return result

end Hex.RCF.RealCoefficients.RationalRoot
