/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.FieldLiteral
public meta import HexRealCoefficients.FieldTransport
public meta import HexRealCoefficients.Interpret
public meta import HexRealCoefficients.Conversion

public meta section

/-! Compile closed arithmetic from authenticated fixed-field source leaves. -/

namespace Hex.RCF.RealCoefficients.FieldCompile
open Lean Meta Qq Hex

structure Result (p : ZPoly) (root : SimpleRoot p) where
  value : PolyQuot p root
  expression : Expr
  /-- Ordinary proof that the coordinate has the original scalar value. -/
  proof : Expr

/-- The bits of a coordinate vector: the numerator and denominator bits of every
coordinate. Native field arithmetic costs grow with this size. -/
private meta def coordinateBits {p : ZPoly} {root : SimpleRoot p}
    (value : PolyQuot p root) : Nat :=
  value.coeffs.coeffs.foldl
    (fun bits q => bits + Nat.log2 q.num.natAbs + 1 + Nat.log2 q.den + 1) 0

/-- A bound on the bits of every coefficient of a coordinate vector once its
denominators are cleared: the largest numerator plus all the denominators. -/
private meta def clearedHeight {p : ZPoly} {root : SimpleRoot p}
    (value : PolyQuot p root) : Nat :=
  value.coeffs.coeffs.foldl
    (fun h q => Nat.max h (Nat.log2 q.num.natAbs + 1)) 0 +
  value.coeffs.coeffs.foldl (fun bits q => bits + Nat.log2 q.den) 0

/-- The degree and coefficient height of the defining polynomial. -/
private meta def presentation (p : ZPoly) : Nat × Nat :=
  (p.coeffs.size - 1, p.coeffs.foldl (fun h c => Nat.max h (Nat.log2 c.natAbs + 1)) 0)

/-- The name reported when `fieldWorkLimit` declines. -/
def fieldWorkName : String := "field operation bits (uninterruptible-evaluation guard)"

/-- The largest worst-case bound on the numbers one native field operation builds. -/
def fieldWorkLimit : Nat := 2 ^ 23

/-- Bound the coordinates of a value with `EvalGuard.bits`. -/
private meta def guardBits {p : ZPoly} {root : SimpleRoot p}
    (value : PolyQuot p root) : MetaM Unit :=
  EvalGuard.bits (coordinateBits value)

/-- Decline a native field operation whose worst-case bound exceeds `fieldWorkLimit`.
The bound is checked before the operation runs, and its computed result is then
checked by `guardBits`. -/
private meta def guardWork (requested : Nat) : MetaM Unit := do
  if requested > fieldWorkLimit then
    throwError "rcf: {fieldWorkName} exceeded: limit {fieldWorkLimit}, \
      requested {requested}"

/-- A worst-case bound on the coordinate bits of `a * b` in a presentation of
degree `d` and height `h`. Every coefficient of the unreduced product is bounded by
the operands' cleared heights, and each reduction step, one per product degree at
least `d`, divides by the leading coefficient and adds a multiple of the defining
polynomial. The schoolbook product's multiply-adds are counted too, so a presentation of
very high degree is bounded by its operation count. -/
private meta def productBits {p : ZPoly} {root : SimpleRoot p}
    (a b : PolyQuot p root) : Nat :=
  let (d, h) := presentation p
  let steps := a.coeffs.coeffs.size + b.coeffs.coeffs.size - 1 - d
  2 * d * (clearedHeight a + clearedHeight b + Nat.log2 d + 1 + 2 * steps * (h + 1)) +
    a.coeffs.coeffs.size * b.coeffs.coeffs.size

/-- A worst-case bound on the coordinate bits of `b⁻¹` in a presentation of degree
`d` and height `h`. With denominators cleared, the Hadamard bound on the Sylvester
matrix of `p` and `b` bounds the resultant, and every coordinate of the inverse is a
cofactor over it. A rational constant inverts after one pass over `p`. -/
private meta def inverseBits {p : ZPoly} {root : SimpleRoot p}
    (b : PolyQuot p root) : Nat :=
  let (d, h) := presentation p
  if b.coeffs.coeffs.size ≤ 1 then coordinateBits b + (d + 1) * (h + 1) else
  2 * d * (d * (clearedHeight b + h + Nat.log2 (2 * d) + 1))

/-- `a * b`, bounded by `productBits` before it runs. -/
private meta def guardedMul {p : ZPoly} {root : SimpleRoot p}
    (a b : PolyQuot p root) : MetaM (PolyQuot p root) := do
  guardWork (productBits a b)
  pure (a * b)

/-- `a / b`, which `PolyQuot.div` defines as `a * b⁻¹`. The inverse is bounded by
`inverseBits` before the extended gcd computes it, and by its coordinates before the
product uses it. -/
private meta def guardedDiv {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (a b : PolyQuot p root) : MetaM (PolyQuot p root) := do
  guardWork (inverseBits b)
  let inverse := b⁻¹
  guardBits inverse
  let value ← guardedMul a inverse
  guardBits value
  pure value

/-- `a ^ n` by the recursion of `PolyQuot.natPow`, bounding every square and
product with `guardBits` and `guardedMul`. -/
private meta partial def guardedPow {p : ZPoly} {root : SimpleRoot p}
    (a : PolyQuot p root) : Nat → MetaM (PolyQuot p root)
  | 0 => pure 1
  | n + 1 => do
    let q ← guardedPow a ((n + 1) / 2)
    guardBits q
    let q2 ← guardedMul q q
    if (n + 1) % 2 = 0 then pure q2 else do
      guardBits q2
      guardedMul q2 a

/-- Check a compiled term's source, and bound its coordinates with `guardBits`, so
that every operand of a native field operation is bounded. -/
private meta def checked {p : ZPoly} {root : SimpleRoot p}
    (rep source : Expr) (result : Result p root) : MetaM (Result p root) := do
  guardBits result.value
  let interpreted ← mkAppM ``Field.value #[rep, result.expression]
  let goal ← mkEq interpreted source
  unless ← isDefEq (← inferType result.proof) goal do
    throwError "rcf: fixed-field arithmetic proof has the wrong source"
  return result

/-- A standard arithmetic operation of a fixed-field payload of type `QAdjoin a`: its
operands, and how to combine their values. The canonical forms carry this library's
`QAdjoin` instances, so an operation with any other instance is not recognized. -/
private meta def payloadOp? {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (a : Q(AlgebraicNumber)) (e : Expr) :
    MetaM (Option (Array Expr × (Array (PolyQuot p root) → MetaM (PolyQuot p root)))) := do
  let args := e.getAppArgs
  let some op := e.getAppFn.constName? | return none
  let standard (canonical : Expr) : MetaM Bool := do
    try isDefEq e canonical catch _ => pure false
  if op == ``AlgebraicNumber.toQAdjoin && args.size == 1 then
    unless ← standard q(AlgebraicNumber.toQAdjoin $a) do return none
    return some (#[], fun _ => pure (PolyQuot.reduce p root (DensePoly.ofList [0, 1])))
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].contains op && args.size == 6 then
    let x : Q(QAdjoin $a) := args[4]!
    let y : Q(QAdjoin $a) := args[5]!
    let canonical := if op == ``HAdd.hAdd then q($x + $y)
      else if op == ``HSub.hSub then q($x - $y)
      else if op == ``HMul.hMul then q($x * $y) else q($x / $y)
    unless ← standard canonical do return none
    return some (#[x, y], fun v =>
      if op == ``HAdd.hAdd then pure ((v.getD 0 0) + (v.getD 1 0))
      else if op == ``HSub.hSub then pure ((v.getD 0 0) - (v.getD 1 0))
      else if op == ``HMul.hMul then guardedMul (v.getD 0 0) (v.getD 1 0)
      else guardedDiv (v.getD 0 0) (v.getD 1 0))
  if [``Neg.neg, ``Inv.inv].contains op && args.size == 3 then
    let x : Q(QAdjoin $a) := args[2]!
    unless ← standard (if op == ``Neg.neg then q(-$x) else q($x⁻¹)) do return none
    return some (#[x], fun v =>
      if op == ``Neg.neg then pure (-(v.getD 0 0)) else guardedDiv 1 (v.getD 0 0))
  if op == ``HPow.hPow && args.size == 6 then
    let x : Q(QAdjoin $a) := args[4]!
    let n : Q(ℕ) := args[5]!
    unless ← isNatExponent n do return none
    let some k ← natExponent? n | return none
    unless ← standard q($x ^ $n) do return none
    return some (#[x], fun v => guardedPow (v.getD 0 0) k)
  return none

/-- Evaluate a closed payload of type `QAdjoin a`, cached by structural equality. -/
private meta partial def payloadGo {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (a : Q(AlgebraicNumber))
    (leaf : Expr → MetaM (DensePoly Rat)) (source : Expr) :
    StateRefT (Std.HashMap Expr (PolyQuot p root)) MetaM (PolyQuot p root) := do
  if let some v := (← get)[source]? then return v
  let mut current := source.consumeMData
  let mut result := none
  for _ in [:9] do
    if let .letE _ _ bound body _ := current then
      result := some (← payloadGo a leaf (body.instantiate1 bound))
      break
    if let some (operands, combine) ← payloadOp? (root := root) a current then
      let mut values := #[]
      for operand in operands do
        values := values.push (← payloadGo a leaf operand)
      result := some (← combine values)
      break
    let some c := current.getAppFn.constName? | break
    if (← getProjectionFnInfo? c).isSome || (← isInstance c) ||
        c == ``QAdjoin.ofCoeffs then break
    let some next ← withTransparency .default (unfoldDefinition? current) | break
    current := next.consumeMData
  let value ← match result with
    | some value => pure value
    | none => do
      let coeffs ← leaf source
      EvalGuard.bits (coeffs.coeffs.foldl
        (fun bits q => bits + Nat.log2 q.num.natAbs + 1 + Nat.log2 q.den + 1) 0)
      pure (PolyQuot.reduce p root coeffs)
  guardBits value
  modify (·.insert source value)
  return value

/-- Evaluate a closed fixed-field payload of type `QAdjoin a`, where `a` is the quoted
generator and `p` and `root` present its runtime value. Ring and field operations with standard instances,
natural-literal powers, `let` and definitions unfolding to them run through
`guardedMul`, `guardedDiv` and `guardedPow`. Any other subterm is evaluated by `leaf`
as written, so its own cost is not bounded; its value, like every intermediate value,
is bounded by `guardBits` before it is used. -/
meta def payload {p : ZPoly} {root : SimpleRoot p} [ZPoly.CheckedIrreducible p]
    (a : Q(AlgebraicNumber)) (leaf : Expr → MetaM (DensePoly Rat)) (source : Expr) :
    MetaM (PolyQuot p root) :=
  (payloadGo a leaf source).run' {}

/-- Share checked nonvanishing proofs within one fixed interpretation.
Native coordinate equality only selects a candidate: different quoted forms
are identified again by an ordinary-kernel coordinate equality proof. The
caller still retains every original source divisor and its identity. -/
meta def memoNonzero {p : ZPoly} {root : SimpleRoot p}
    (rep : Expr) (prove : Result p root → MetaM Expr) :
    MetaM (Result p root → MetaM Expr) := do
  let cache ← IO.mkRef (#[] : Array (Result p root × Expr))
  return fun value => do
    for (previous, proof) in ← cache.get do
      if previous.value = value.value then
        if previous.expression == value.expression then return proof
        let equality ← mkDecideProof (← mkEq value.expression previous.expression)
        let interpretation ← withLocalDeclD `a (← inferType value.expression) fun a => do
          mkLambdaFVars #[a] (← mkAppM ``Field.value #[rep,a])
        let same ← mkAppM ``congrArg #[interpretation,equality]
        let left : Q(ℝ) ← mkAppM ``Field.value #[rep,value.expression]
        let right : Q(ℝ) ← mkAppM ``Field.value #[rep,previous.expression]
        let same : Q($left = $right) ← pure same
        let guard : Q($right ≠ 0) ← pure proof
        return q(fun zero : $left = 0 => $guard (Eq.trans (Eq.symm $same) zero))
    let interpreted : Q(ℝ) ← mkAppM ``Field.value #[rep,value.expression]
    let proof ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.FieldCompile.memoNonzero
      q($interpreted ≠ 0) (← prove value)
    cache.modify (·.push (value,proof))
    return proof

private meta def quotient {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (a b : Result p root) (source : Expr) : MetaM (Result p root) := do
  let value ← guardedDiv a.value b.value
  let expression ← FieldLiteral.fieldExpr pExpr rootExpr value
  let reflect ← mkAppM ``Field.value_quotient
    #[rep, hrep, hr, a.expression, b.expression, expression]
  let goal := (← whnf (← inferType reflect)).bindingDomain!
  let certificate ← mkDecideProof goal
  let mapped := mkApp reflect certificate
  let left : Q(ℝ) ← pure (← inferType a.proof).getAppArgs[2]!
  let right : Q(ℝ) ← pure (← inferType b.proof).getAppArgs[2]!
  let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
  let vb : Q(ℝ) ← mkAppM ``Field.value #[rep, b.expression]
  let ha : Q($va = $left) ← pure a.proof
  let hb : Q($vb = $right) ← pure b.proof
  let proof ← mkEqTrans mapped q(congrArg₂ (fun x y : ℝ => x / y) $ha $hb)
  return ← checked rep source ⟨value, expression, proof⟩

mutual

/-- `compileWith` with results cached by structural equality, so a shared
subterm is compiled once and the traversal follows the size of the source as a
DAG. The key is structural, not a pointer, because unfolding a
`RealAlgebraicNumber.toReal` constructor rebuilds its operands as fresh
`toReal` applications. -/
private meta partial def compileGo {p : ZPoly} {root : SimpleRoot p}
    (pExpr rootExpr rep hrep hr : Expr)
    (divide : Result p root → Result p root → Expr → MetaM (Result p root))
    (leaf : Expr → MetaM (Option (Result p root))) (source : Expr) :
    StateRefT (Std.HashMap Expr (Result p root)) MetaM (Result p root) := do
  if let some r := (← get)[source]? then return r
  let r ← compileStep pExpr rootExpr rep hrep hr divide leaf source
  modify (·.insert source r)
  return r

private meta partial def compileStep {p : ZPoly} {root : SimpleRoot p}
    (pExpr rootExpr rep hrep hr : Expr)
    (divide : Result p root → Result p root → Expr → MetaM (Result p root))
    (leaf : Expr → MetaM (Option (Result p root))) (source : Expr) :
    StateRefT (Std.HashMap Expr (Result p root)) MetaM (Result p root) := do
  if let some result ← leaf source then return ← checked rep source result
  let e := source.consumeMData
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  let sourceQ : Q(ℝ) ← pure source
  if let some (value, equality) ← Conversion.step? source then
    let compiled ← compileGo pExpr rootExpr rep hrep hr divide leaf value
    let proof ← mkEqTrans compiled.proof (← mkEqSymm equality)
    return ← checked rep source ⟨compiled.value, compiled.expression, proof⟩
  if e.isAppOfArity ``RealAlgebraicNumber.toReal 1 &&
      e.appArg!.isAppOfArity ``RealAlgebraicNumber.ofRat 1 then
    let rational : Q(ℚ) := e.appArg!.appArg!
    let compiled ← compileGo pExpr rootExpr rep hrep hr divide leaf q(($rational : ℝ))
    let interpretation ← mkAppM ``RealAlgebraicNumber.ofRat_toReal #[rational]
    let proof ← mkEqTrans compiled.proof (← mkEqSymm interpretation)
    return ← checked rep source ⟨compiled.value, compiled.expression, proof⟩
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
      args.size == 6 then
    let left : Q(ℝ) ← pure args[4]!
    let right : Q(ℝ) ← pure args[5]!
    let canonical := if op == some ``HAdd.hAdd then q($left + $right)
      else if op == some ``HSub.hSub then q($left - $right)
      else if op == some ``HMul.hMul then q($left * $right) else q($left / $right)
    unless ← isDefEq e canonical do
      throwError "rcf: nonstandard fixed-field arithmetic instance"
    let a ← compileGo pExpr rootExpr rep hrep hr divide leaf args[4]!
    let b ← compileGo pExpr rootExpr rep hrep hr divide leaf args[5]!
    if op == some ``HDiv.hDiv then
      let quotient ← divide a b source
      guardBits quotient.value
      return quotient
    if op == some ``HMul.hMul then guardWork (productBits a.value b.value)
    let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
    let vb : Q(ℝ) ← mkAppM ``Field.value #[rep, b.expression]
    let ha : Q($va = $left) ← pure a.proof
    let hb : Q($vb = $right) ← pure b.proof
    let (value, name, congr) := if op == some ``HAdd.hAdd then
        (a.value + b.value, ``Field.value_add,
          q(congrArg₂ (fun x y : ℝ => x + y) $ha $hb))
      else if op == some ``HSub.hSub then
        (a.value - b.value, ``Field.value_sub,
          q(congrArg₂ (fun x y : ℝ => x - y) $ha $hb))
      else (a.value * b.value, ``Field.value_mul,
          q(congrArg₂ (fun x y : ℝ => x * y) $ha $hb))
    let expression ← mkAppM op.get! #[a.expression, b.expression]
    let mapped ← mkAppM name #[rep, hrep, hr, a.expression, b.expression]
    return ← checked rep source ⟨value, expression, ← mkEqTrans mapped congr⟩
  if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
    let operand : Q(ℝ) ← pure args[2]!
    let canonical := if op == some ``Neg.neg then q(-$operand) else q($operand⁻¹)
    unless ← isDefEq e canonical do
      throwError "rcf: nonstandard fixed-field unary instance"
    let a ← compileGo pExpr rootExpr rep hrep hr divide leaf args[2]!
    if op == some ``Inv.inv then
      let one : Q(ℝ) := q((1 : ℝ))
      let unit ← compileGo pExpr rootExpr rep hrep hr divide leaf one
      let divided ← divide unit a q(1 / $operand)
      let proof ← mkEqTrans divided.proof q(one_div $operand)
      return ← checked rep source ⟨divided.value, divided.expression, proof⟩
    let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
    let ha : Q($va = $operand) ← pure a.proof
    let expression ← mkAppM ``Neg.neg #[a.expression]
    let mapped ← mkAppM ``Field.value_neg #[rep, hrep, hr, a.expression]
    let proof ← mkEqTrans mapped q(congrArg (fun x : ℝ => -x) $ha)
    return ← checked rep source ⟨-a.value, expression, proof⟩
  let isNatPower ← if e.isAppOfArity ``HPow.hPow 6 then
      isNatExponent args[5]! else pure false
  if isNatPower then
    let base : Q(ℝ) ← pure args[4]!
    let exponent : Q(ℕ) ← pure args[5]!
    unless ← isDefEq e q($base ^ $exponent) do
      throwError "rcf: nonstandard fixed-field power instance"
    let some n ← natExponent? exponent |
      throwError "rcf: fixed-field power requires a natural literal"
    let a ← compileGo pExpr rootExpr rep hrep hr divide leaf args[4]!
    let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
    let ha : Q($va = $base) ← pure a.proof
    let expression ← mkAppM ``HPow.hPow #[a.expression, exponent]
    let mapped ← mkAppM ``Field.value_pow #[rep, hrep, hr, a.expression, exponent]
    let proof ← mkEqTrans mapped q(congrArg (fun x : ℝ => x ^ $exponent) $ha)
    return ← checked rep source ⟨← guardedPow a.value n, expression, proof⟩
  let ⟨value, n, d, h⟩ ← Mathlib.Meta.NormNum.deriveRat sourceQ
    (_inst := q(inferInstance))
  let rational : Q(ℚ) := q(($n : ℚ) / $d)
  let expression := mkApp3 (mkConst ``PolyQuot.ofRat) pExpr rootExpr rational
  let hom ← mkAppM ``FieldSpecialize.value_ofRat #[rep, hrep, hr, rational]
  let raw : Q(((($n : ℚ) / $d : ℚ) : ℝ) = ($n : ℝ) / $d) :=
    q(by push_cast; rfl)
  let proof ← mkEqTrans hom (← mkEqTrans raw q(($h).to_raw_eq.symm))
  return ← checked rep source ⟨PolyQuot.ofRat value, expression, proof⟩

end

/-- Compile source arithmetic from already authenticated leaves. This traversal
constructs ordinary arithmetic proofs and delegates division evidence to its caller;
it neither selects roots nor simplifies away original divisor obligations. -/
meta def compileWith {p : ZPoly} {root : SimpleRoot p}
    (pExpr rootExpr rep hrep hr : Expr)
    (divide : Result p root → Result p root → Expr → MetaM (Result p root))
    (leaf : Expr → MetaM (Option (Result p root))) (source : Expr) :
    MetaM (Result p root) :=
  (compileGo pExpr rootExpr rep hrep hr divide leaf source).run' {}

/-- Compile with the existing global field-interpretation proof. -/
meta def compile {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (leaf : Expr → MetaM (Option (Result p root))) (source : Expr) :
    MetaM (Result p root) :=
  compileWith pExpr rootExpr rep hrep hr
    (quotient pExpr rootExpr rep hrep hr) leaf source

/-- Native field division proposes coordinates. Its proof uses only the checked
nonzero interpretation of the denominator and the literal multiplication
identity; no global irreducibility or inverse law is quoted. -/
private meta def guardedQuotient {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (nonzero : Result p root → MetaM Expr)
    (a b : Result p root) (source : Expr) : MetaM (Result p root) := do
  let denominator : Q(ℝ) ← mkAppM ``Field.value #[rep, b.expression]
  let guard ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.FieldCompile.denominator
    q($denominator ≠ 0) (← nonzero b)
  let value ← guardedDiv a.value b.value
  let expression ← FieldLiteral.fieldExpr pExpr rootExpr value
  let product ← mkAppM ``HMul.hMul #[expression, b.expression]
  let identity ← mkDecideProof (← mkEq product a.expression)
  let mapped ← mkAppM ``FieldTransport.quotient
    #[rep, hrep, hr, a.expression, b.expression, expression, guard, identity]
  let left : Q(ℝ) ← pure (← inferType a.proof).getAppArgs[2]!
  let right : Q(ℝ) ← pure (← inferType b.proof).getAppArgs[2]!
  let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
  let ha : Q($va = $left) ← pure a.proof
  let hb : Q($denominator = $right) ← pure b.proof
  let proof ← mkEqTrans mapped q(congrArg₂ (fun x y : ℝ => x / y) $ha $hb)
  return ← checked rep source ⟨value, expression, proof⟩

/-- Compile with finite denominator evidence. The caller retains the complete
original divisor inventory, including expressions absent from the coefficients.
The native field instance is used for proposals and is absent from these proofs. -/
meta def compileGuarded {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (leaf : Expr → MetaM (Option (Result p root)))
    (nonzero : Result p root → MetaM Expr) (source : Expr) :
    MetaM (Result p root) :=
  compileWith pExpr rootExpr rep hrep hr
    (guardedQuotient pExpr rootExpr rep hrep hr nonzero) leaf source

end Hex.RCF.RealCoefficients.FieldCompile
