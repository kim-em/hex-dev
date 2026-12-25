/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.RootAliases
public meta import HexRealFormulaTheory.Reify.Arithmetic
public meta import HexRealCoefficients.EvalGuard

public section
/-! `interpret` translates supported closed real expressions to
`RealAlgebraicNumber` expressions and assembles proofs of equality with
their sources. It caches results by subterm and uses supplied nonnegativity
proofs for square roots and reciprocal powers of degree greater than one.
`arithNodes` and `EvalGuard` bound evaluation size and exponents.
`admitRational` and `boundNumerator` bound rational normalization,
`admitGuards` admits original rational guards before zero evaluation, and
`rootDegree` recognizes exponents of the form `1/n` for positive `n`. -/

namespace Hex.RCF.RealCoefficients.Coefficients

/-- The real value of the algebraic rational `n / d` is the real quotient `n / d`. -/
theorem rational_value (n : Int) (d : Nat) :
    (RealAlgebraicNumber.ofRat ((n : Rat) / d)).toReal = (n : ℝ) / d := by
  simp

/-- A real algebraic number whose real value equals a nonnegative real is nonnegative. -/
theorem nonneg_value (a : RealAlgebraicNumber) (source : ℝ)
    (h : a.toReal = source) (hs : 0 ≤ source) : 0 ≤ a := by
  simpa only [RealAlgebraicNumber.le_iff, RealAlgebraicNumber.zero_toReal, h] using hs

end Hex.RCF.RealCoefficients.Coefficients

public meta section

namespace Hex.RCF.RealCoefficients.Coefficients

open Lean Meta Qq Hex.RealFormula.Reify

/-- An algebraic expression with its exact source interpretation. This is not
an encoding of a computed value: certificate replay must still authenticate its
literal data without evaluating algebraic root search in the kernel. -/
structure Prepared where
  /-- The `RealAlgebraicNumber` expression interpreting the source. -/
  value : Expr
  /-- Ordinary proof of `RealAlgebraicNumber.toReal value = source`. -/
  proof : Expr

/-- The ring view used only to bound sizes: a zero power `a ^ 0` is replaced by its
base `a`, so the shared coefficient bound still pays for that base. Rational
evaluation uses the original source. -/
private def retainBases : Hex.Reflect.RingExpr → Hex.Reflect.RingExpr
  | .pow a 0 => retainBases a
  | .pow a k => .pow (retainBases a) k
  | .neg a => .neg (retainBases a)
  | .add a b => .add (retainBases a) (retainBases b)
  | .sub a b => .sub (retainBases a) (retainBases b)
  | .mul a b => .mul (retainBases a) (retainBases b)
  | e => e

/-- Bound every intermediate numerator before rational evaluation. The shared
ring view bounds literal powers and growth without evaluating their values. -/
def boundNumerator (numerator : Expr) : ReifyM Unit := do
  let config := (← get).config
  match ← liftM (Hex.Reflect.run (Hex.Reflect.reifyCommRing numerator) config.ring) with
  | .success ring _ =>
      charge .coefficientBits
        (Hex.Reflect.RingExpr.coeffBitBound (config.ring.budget.coefficientBits + 1)
          (retainBases ring.expr))
  | .declined (.budgetExhausted exhausted) _ => abort (.budget exhausted)
  | .declined reason usage => abort (.providerDeclined reason usage #[])
  | .failure reason => abort (.providerFailure reason #[])
  | .notApplicable => abort (.unsupported numerator "expected rational coefficient arithmetic")

/-- Admit closed rational arithmetic before value normalization. Inverse
notation is checked against the standard real instance before denominator
reflection. Every original divisor remains the caller's obligation. -/
def admitRational (source : Expr) : ReifyM Unit := do
  let (normalized, _) ← Meta.transformWithCache source {} (pre := fun e => do
    if e.isAppOfArity ``Inv.inv 3 then
      let args := e.getAppArgs
      unless ← isDefEq (← inferType args[2]!) q(ℝ) do
        abort (.unsupported e "rational inverse requires real arithmetic")
      let a : Q(ℝ) := args[2]!
      unless ← isDefEq e q($a⁻¹) do
        abort (.unsupported e "nonstandard rational inverse instance")
      return .continue (some q(1 / $a))
    return .continue) (skipInstances := true)
  let view ← cleared #[] normalized
  boundNumerator view.numerator

/-- Record an admitted guard together with the subterms reached through its
arithmetic operands and power bases. Later guard admission reuses the enclosing
guard's shared bound for those subterms. -/
private partial def coverSubterms (source : Expr) : StateM ExprSet Unit := do
  if (← get).contains source then return ()
  modify (·.insert source)
  let e := source.consumeMData
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
      args.size == 6 then
    coverSubterms args[4]!
    coverSubterms args[5]!
  else if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
    coverSubterms args[2]!
  else if e.isAppOfArity ``HPow.hPow 6 then
    coverSubterms args[4]!

/-- `Expr.sizeWithoutSharing`, computed once per distinct node, so a shared
source costs the size of its DAG rather than of its unshared tree. -/
def treeSize (e : Expr) : Nat :=
  (go e |>.run' {})
where
  go (e : Expr) : StateM (Std.HashMap Sym.ExprPtr Nat) Nat := do
    let key : Sym.ExprPtr := { expr := e }
    if let some n := (← get)[key]? then return n
    let n ← match e with
      | .forallE _ d b _ | .lam _ d b _ => return 1 + (← go d) + (← go b)
      | .mdata _ b | .proj _ _ b => return 1 + (← go b)
      | .letE _ t v b _ => return 1 + (← go t) + (← go v) + (← go b)
      | .app f a => return 1 + (← go f) + (← go a)
      | _ => pure 1
    modify (·.insert key n)
    return n

/-- Admit original rational guards, largest first, without repeating admission
for a subterm of an already admitted guard. A covered operand uses the enclosing
operation's shared numerator or scalar bound, which can be less conservative than a separate
numerator bound. Results retain original guard order; unsupported syntax is
recognition-only, while every other error is terminal. All admission precedes
per-guard zero evaluation. -/
def admitGuards (sources : Array Expr) : ReifyM (Array Bool) := do
  let order := (sources.mapIdx fun i source => (i, treeSize source)).qsort
    (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  let mut covered : ExprSet := {}
  let mut admitted := Array.replicate sources.size false
  for (i, _) in order do
    let source := sources[i]!
    if covered.contains source then
      admitted := admitted.set! i true
      continue
    let accepted ← tryCatchThe Error (do
        admitRational source
        pure true) (fun error => match error with
        | .unsupported _ _ => pure false
        | _ => abort error)
    if accepted then
      covered := ((coverSubterms source).run covered).2
      admitted := admitted.set! i true
  return admitted

/-- Recognize a positive reciprocal integer exponent using checked rational
normalization, within the exponent guard of `EvalGuard`. The caller retains
the source exponent's divisor obligations. -/
def rootDegree (source : Expr) : ReifyM Nat := do
  let _ ← admitRational source
  let source : Q(ℝ) ← pure source
  let result ← liftM <| observing? do
    let ⟨value, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat source (_inst := q(inferInstance))
    pure value
  let some value := result | abort (.unsupported source "expected a reciprocal root degree")
  unless value.num == 1 do
    abort (.unsupported source "root exponent must be 1/n for a positive integer n")
  EvalGuard.exponent value.den
  return value.den

/-- `⟨value, proof⟩` after checking that `proof` proves
`RealAlgebraicNumber.toReal value = source`; a mismatch is an internal error. -/
private def checked (source : Expr) (value proof : Expr) : ReifyM Prepared := do
  let target ← mkEq (← mkAppM ``RealAlgebraicNumber.toReal #[value]) source
  unless ← isDefEq (← inferType proof) target do
    abort (.internal "coefficient interpretation has the wrong target")
  return ⟨value, proof⟩

/-- State of one `interpret`: results by source pointer, and the tree nodes
of the interpreted value counted so far. -/
private structure InterpretState where
  cache : Std.HashMap Sym.ExprPtr Prepared := {}
  /-- The interpreted value, payloads of `RealAlgebraicNumber.toReal` leaves
  included, is evaluated by compiled code that cannot be interrupted, so its
  tree is bounded by the node guard of `EvalGuard`. -/
  nodes : Nat

mutual

/-- Interpret a closed coefficient, once per distinct source subterm: the result
is cached by pointer for the duration of one `interpret`, so a DAG-shaped
coefficient is walked once per node and its value and proof stay shared. The
exponent guards skipped on a cache hit already passed on the first visit. -/
private partial def interpretCore (source : Expr)
    (nonnegative : Expr → MetaM (Option Expr)) :
    StateRefT InterpretState ReifyM Prepared := do
  let key : Sym.ExprPtr := { expr := source }
  if let some r := (← get).cache[key]? then return r
  let r ← interpretStep source nonnegative
  modify fun s => { s with cache := s.cache.insert key r }
  return r

/-- Interpret a closed real expression as a `RealAlgebraicNumber` with a proof of
equality. Real algebraic values under the node guard, standard arithmetic and
literal natural powers under the exponent guard are accepted. For a radical, the
degree is two for `Real.sqrt`; otherwise `rootDegree` validates the exponent as
`1 / n` and returns `n`. Then the base is interpreted. Degree one returns that
value by the exponent-one equality; a higher degree needs a nonnegativity proof
from `nonnegative`, without which the source is unsupported, and a proof of the
wrong proposition is an internal error. Any other syntax must pass `cleared` and
rational normalization. -/
private partial def interpretStep (source : Expr)
    (nonnegative : Expr → MetaM (Option Expr)) :
    StateRefT InterpretState ReifyM Prepared := do
  let e := source.consumeMData
  unless !e.hasFVar && !e.hasMVar && !e.hasLooseBVars do
    abort (.unsupported source "coefficient must be closed")
  unless ← isDefEq (← inferType e) q(ℝ) do
    abort (.unsupported source "coefficient must have type Real")
  if e.isAppOfArity ``RealAlgebraicNumber.toReal 1 then
    -- A shared payload can denote a value whose size grows with its tree, so
    -- its tree counts towards the node guard (see `InterpretState`).
    let nodes := treeSize e.appArg!
    let used := (← get).nodes
    EvalGuard.nodes used nodes
    modify fun s => { s with nodes := used + nodes }
    return ← checked source e.appArg! (← mkEqRefl e)
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
      args.size == 6 then
    unless (← isDefEq (← inferType args[4]!) q(ℝ)) &&
        (← isDefEq (← inferType args[5]!) q(ℝ)) do
      abort (.unsupported source "coefficient operands must have type Real")
    let left : Q(ℝ) ← pure args[4]!
    let right : Q(ℝ) ← pure args[5]!
    let canonical := if op == some ``HAdd.hAdd then q($left + $right)
      else if op == some ``HSub.hSub then q($left - $right)
      else if op == some ``HMul.hMul then q($left * $right) else q($left / $right)
    unless ← isDefEq e canonical do
      abort (.unsupported source "nonstandard real arithmetic instance")
    let ra ← interpretCore args[4]! nonnegative
    let rb ← interpretCore args[5]! nonnegative
    let a : Q(RealAlgebraicNumber) ← pure ra.value
    let b : Q(RealAlgebraicNumber) ← pure rb.value
    let x : Q(ℝ) ← pure args[4]!
    let y : Q(ℝ) ← pure args[5]!
    let ha : Q(($a).toReal = $x) ← pure ra.proof
    let hb : Q(($b).toReal = $y) ← pure rb.proof
    let (value, proof) := if op == some ``HAdd.hAdd then
        (q($a + $b), q((RealAlgebraicNumber.add_toReal $a $b).trans
          (congrArg₂ (fun x y : ℝ => x + y) $ha $hb)))
      else if op == some ``HSub.hSub then
        (q($a - $b), q((RealAlgebraicNumber.sub_toReal $a $b).trans
          (congrArg₂ (fun x y : ℝ => x - y) $ha $hb)))
      else if op == some ``HMul.hMul then
        (q($a * $b), q((RealAlgebraicNumber.mul_toReal $a $b).trans
          (congrArg₂ (fun x y : ℝ => x * y) $ha $hb)))
      else (q($a / $b), q((RealAlgebraicNumber.div_toReal $a $b).trans
          (congrArg₂ (fun x y : ℝ => x / y) $ha $hb)))
    return ← checked source value proof
  if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
    unless ← isDefEq (← inferType args[2]!) q(ℝ) do
      abort (.unsupported source "coefficient operand must have type Real")
    let operand : Q(ℝ) ← pure args[2]!
    let canonical := if op == some ``Neg.neg then q(-$operand) else q($operand⁻¹)
    unless ← isDefEq e canonical do
      abort (.unsupported source "nonstandard real unary operation")
    let ra ← interpretCore args[2]! nonnegative
    let a : Q(RealAlgebraicNumber) ← pure ra.value
    let x : Q(ℝ) ← pure args[2]!
    let ha : Q(($a).toReal = $x) ← pure ra.proof
    if op == some ``Neg.neg then
      return ← checked source q(-$a) q((RealAlgebraicNumber.neg_toReal $a).trans
        (congrArg (fun x : ℝ => -x) $ha))
    return ← checked source q($a⁻¹) q((RealAlgebraicNumber.inv_toReal $a).trans
      (congrArg (fun x : ℝ => x⁻¹) $ha))
  let isNatPower ← if e.isAppOfArity ``HPow.hPow 6 then
      isNatExponent args[5]! else pure false
  if isNatPower then
    unless ← isDefEq (← inferType args[4]!) q(ℝ) do
      abort (.unsupported source "coefficient base must have type Real")
    let base : Q(ℝ) ← pure args[4]!
    let exponent : Q(ℕ) ← pure args[5]!
    unless ← isDefEq e q($base ^ $exponent) do
      abort (.unsupported source "nonstandard real power instance")
    let some n ← natExponent? args[5]!
      | abort (.unsupported source "coefficient power requires a natural literal")
    EvalGuard.exponent n
    let ra ← interpretCore args[4]! nonnegative
    let a : Q(RealAlgebraicNumber) ← pure ra.value
    let x : Q(ℝ) ← pure args[4]!
    let n : Q(ℕ) ← pure args[5]!
    let ha : Q(($a).toReal = $x) ← pure ra.proof
    return ← checked source q(RealAlgebraicNumber.natPow $a $n)
      q((RealAlgebraicNumber.natPow_toReal $a $n).trans
        (congrArg (fun x : ℝ => x ^ $n) $ha))
  let isRealPower ← if e.isAppOfArity ``HPow.hPow 6 then
      isRealExponent args[5]! else pure false
  if isRealPower then
    unless ← isDefEq (← inferType args[4]!) q(ℝ) do
      abort (.unsupported source "coefficient base must have type Real")
    let base : Q(ℝ) ← pure args[4]!
    let exponent : Q(ℝ) ← pure args[5]!
    unless ← isDefEq e q($base ^ $exponent) do
      abort (.unsupported source "nonstandard real power instance")
  let radical := if e.isAppOfArity ``Real.sqrt 1 then some (e.appArg!, none)
    else if e.isAppOfArity ``Real.rpow 2 then some (args[0]!, some args[1]!)
    else if isRealPower then
      some (args[4]!, some args[5]!) else none
  if let some (base, exponent) := radical then
    let n ← match exponent with | none => pure 2 | some p => rootDegree p
    let ra ← interpretCore base nonnegative
    let a : Q(RealAlgebraicNumber) ← pure ra.value
    let x : Q(ℝ) ← pure base
    let ha : Q(($a).toReal = $x) ← pure ra.proof
    if n == 1 then
      let some p := exponent | abort (.internal "square-root degree changed")
      let p : Q(ℝ) ← pure p
      let ⟨_, _, _, hp⟩ ← Mathlib.Meta.NormNum.deriveRat p (_inst := q(inferInstance))
      let ⟨_, _, _, ho⟩ ← Mathlib.Meta.NormNum.deriveRat q((1 : ℝ)) (_inst := q(inferInstance))
      let he : Q((1 : ℝ) = $p) ← mkAppM ``Mathlib.Meta.NormNum.isRat_eq_true #[ho, hp]
      return ← checked source ra.value q(($ha).trans ((Real.rpow_one $x).symm.trans
        (congrArg (fun y : ℝ => $x ^ y) $he)))
    let some hx ← nonnegative base
      | abort (.unsupported base "radical base is not known to be nonnegative")
    let hx : Q(0 ≤ $x) ← instantiateMVars hx
    unless ← isDefEq (← inferType hx) q(0 ≤ $x) do
      abort (.internal "nonnegativity provider returned the wrong proposition")
    let h : Q(0 ≤ $a) ← pure q(nonneg_value $a $x $ha $hx)
    let degree : Q(ℕ) ← pure (mkNatLit n)
    let value := q(root $a $degree $h)
    if exponent.isNone then
      return ← checked source value q((root_two $a $h).trans (congrArg Real.sqrt $ha))
    let p : Q(ℝ) ← pure exponent.get!
    let canonical : Q(ℝ) ← pure q(1 / ($degree : ℝ))
    let ⟨_, _, _, hp⟩ ← Mathlib.Meta.NormNum.deriveRat p (_inst := q(inferInstance))
    let ⟨_, _, _, hc⟩ ← Mathlib.Meta.NormNum.deriveRat canonical (_inst := q(inferInstance))
    let he ← mkAppM ``Mathlib.Meta.NormNum.isRat_eq_true #[hc, hp]
    let he : Q(1 / ($degree : ℝ) = $p) ← pure he
    return ← checked source value q((root_toReal $a $degree $h).trans
      (congrArg₂ (fun x y : ℝ => x ^ y) $ha $he))
  -- Validate literal syntax and its size before calling the rational normalizer.
  let _ ← cleared #[] e
  let x : Q(ℝ) ← pure e
  let ⟨_, n, d, h⟩ ← Mathlib.Meta.NormNum.deriveRat x (_inst := q(inferInstance))
  return ← checked source q(RealAlgebraicNumber.ofRat (($n : ℚ) / $d))
    q((rational_value $n $d).trans ($h).to_raw_eq.symm)

end

/-- The arithmetic nodes of a closed coefficient as a tree: one per operation
or leaf, not counting types and instances. A shared subterm is counted once per
occurrence, because the interpreted value is evaluated as a tree and its height
grows with every occurrence; the count is computed once per distinct node and
saturates at `cap`. -/
partial def arithNodes (source : Expr) (cap : Nat) : Nat :=
  (go source |>.run' {})
where
  go (source : Expr) : StateM (Std.HashMap Sym.ExprPtr Nat) Nat := do
    let key : Sym.ExprPtr := { expr := source }
    if let some n := (← get)[key]? then return n
    let e := source.consumeMData
    let args := e.getAppArgs
    let op := e.getAppFn.constName?
    let n ← if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
        args.size == 6 then
        pure (1 + (← go args[4]!) + (← go args[5]!))
      else if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
        pure (1 + (← go args[2]!))
      else if e.isAppOfArity ``HPow.hPow 6 then pure (1 + (← go args[4]!))
      else if e.isAppOfArity ``Real.sqrt 1 then pure (1 + (← go e.appArg!))
      else if e.isAppOfArity ``Real.rpow 2 then pure (1 + (← go args[0]!))
      else pure 1
    let n := Nat.min n cap
    modify (·.insert key n)
    return n

/-- Translate a closed real coefficient using the existing algebraic arithmetic
and checked radical aliases. `nonnegative` supplies proofs for radical bases;
a missing proof returns a structured decline. The assembled proof is not kernel-checked here; it is checked with the theorem that uses it. Original divisor
obligations belong to `Reify.Source` and must still be discharged separately.
No compiled value or chosen-root certificate is trusted by this translation. -/
def interpret (source : Expr) (nonnegative : Expr → MetaM (Option Expr)) : ReifyM Prepared := do
  -- The interpreted value is evaluated by compiled code that cannot be
  -- interrupted, so its tree is bounded before it is built.
  let nodes := arithNodes source (EvalGuard.maxNodes + 1)
  EvalGuard.nodes 0 nodes
  (interpretCore source nonnegative).run' { nodes }

end Hex.RCF.RealCoefficients.Coefficients
