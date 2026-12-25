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
public meta import HexRealCoefficients.FieldProgram
public meta import HexRealCoefficients.FieldBuildProgress

public meta section

/-! Compile closed arithmetic from authenticated fixed-field source leaves. -/

namespace Hex.RCF.RealCoefficients.FieldCompile
open Lean Meta Qq Hex

/-- A compiled real scalar: its field coordinate, a Lean expression for that coordinate,
and a proof that the coordinate has the scalar's value. -/
structure Result (p : ZPoly) (root : SimpleRoot p) where
  /-- The field coordinate of the scalar. -/
  value : PolyQuot p root
  /-- A Lean expression denoting `value`. -/
  expression : Expr
  /-- Ordinary proof that the coordinate has the original scalar value. -/
  proof : Expr

/-- The name reported when `fieldWorkLimit` declines. -/
def fieldWorkName : String := "field operation bits (uninterruptible-evaluation guard)"

/-- The largest estimated size of the numbers one native field operation builds. -/
def fieldWorkLimit : Nat := 2 ^ 23

/-- The fixed evaluation limits: `EvalGuard.maxBits` coordinate bits and
`fieldWorkLimit` bits for one native product or inverse. -/
def limits : FieldProgram.Limits := ⟨EvalGuard.maxBits, fieldWorkLimit⟩

/-- Poll for heartbeats and cancellation, then run a guarded step and report a
declined guard by name. The step is a thunk, so the poll precedes its work. -/
private meta def lift (result : Unit → Except FieldProgram.Error α) : MetaM α := do
  Core.checkSystem "rcf coefficient evaluation"
  match result () with
  | .ok value => pure value
  | .error (.bits requested) =>
    let exhausted : Hex.Reflect.BudgetExhausted :=
      { dimension := .coefficientBits, limit := limits.bits, consumed := 0, requested }
    throwError m!"rcf: {exhausted.toMessageData}"
  | .error (.work requested) =>
    throwError "rcf: {fieldWorkName} exceeded: limit {fieldWorkLimit}, requested {requested}"
  | .error (.zero _) => throwError Hex.RCF.Reify.zeroDivisor

/-- Bound the coordinates of a value. -/
private meta def guardBits {p : ZPoly} {root : SimpleRoot p}
    (value : PolyQuot p root) : MetaM Unit :=
  lift fun _ => FieldProgram.guardBits limits value

/-- `a * b`, bounded by `PolyQuot.productBits` before it runs. -/
private meta def guardedMul {p : ZPoly} {root : SimpleRoot p}
    (a b : PolyQuot p root) : MetaM (PolyQuot p root) :=
  lift fun _ => FieldProgram.mulGuarded limits a b

/-- `a / b` as `a * b⁻¹`: `FieldProgram.divGuarded` run in two steps, polling for
heartbeats and cancellation before the inversion and again before the product. -/
private meta def guardedDiv {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (a b : PolyQuot p root) : MetaM (PolyQuot p root) := do
  let inverse ← lift fun _ => FieldProgram.invGuarded limits b
  lift fun _ => do
    let value ← FieldProgram.mulGuarded limits a inverse
    FieldProgram.guardBits limits value
    pure value

/-- `a ^ n`, after bounding the exponent's halvings, which run before the first square,
by `PolyQuot.exponentBits`. Trivial exponents and bases are then read off; otherwise
this is `FieldProgram.powGuarded` run step by step, polling for heartbeats and
cancellation at every level of the exponent's descent and before every square and
product. -/
private meta def guardedPow {p : ZPoly} {root : SimpleRoot p}
    (a : PolyQuot p root) (n : Nat) : MetaM (PolyQuot p root) := do
  lift fun _ => FieldProgram.guardWork limits (PolyQuot.exponentBits n)
  FieldProgram.power a n (FieldProgram.powBy (Core.checkSystem "rcf coefficient evaluation")
    fun x y => lift fun _ => FieldProgram.powStep limits x y) pure

/-- Check that a compiled term's proof is about its source. Its coordinates were
bounded when its node was evaluated. -/
private meta def checked {p : ZPoly} {root : SimpleRoot p}
    (rep source : Expr) (result : Result p root) : MetaM (Result p root) := do
  let interpreted ← mkAppM ``Field.value #[rep, result.expression]
  let goal ← mkEq interpreted source
  unless ← isDefEq (← inferType result.proof) goal do
    throwError "rcf: fixed-field arithmetic proof has the wrong source"
  return result

/-- A standard arithmetic operation of a fixed-field payload of type `QAdjoin a`: its
operands, and how to combine their values. The canonical forms carry this library's
`QAdjoin` instances, so an operation with any other instance is not recognized. -/
private meta def payloadOp? {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (a : Q(AlgebraicNumber)) (pruneZero : Bool) (e : Expr) :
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
    return some (#[x, y], fun
      | #[u, w] =>
        if op == ``HAdd.hAdd then pure (u + w)
        else if op == ``HSub.hSub then pure (u - w)
        else if op == ``HMul.hMul then guardedMul u w
        else guardedDiv u w
      | _ => throwError "rcf: a binary fixed-field operation needs two operand values")
  if [``Neg.neg, ``Inv.inv].contains op && args.size == 3 then
    let x : Q(QAdjoin $a) := args[2]!
    unless ← standard (if op == ``Neg.neg then q(-$x) else q($x⁻¹)) do return none
    return some (#[x], fun
      | #[u] => if op == ``Neg.neg then pure (-u) else guardedDiv 1 u
      | _ => throwError "rcf: a unary fixed-field operation needs one operand value")
  if op == ``HPow.hPow && args.size == 6 then
    let x : Q(QAdjoin $a) := args[4]!
    let n : Q(ℕ) := args[5]!
    unless ← isNatExponent n do return none
    let some k ← natExponent? n | return none
    unless ← standard q($x ^ $n) do return none
    -- A field power is bounded by the bits and field-work guards on every
    -- product, so no exponent cap applies. `x ^ 0 = 1` without evaluating `x`
    -- when `pruneZero` holds.
    if k = 0 && pruneZero then return some (#[], fun _ => pure 1)
    return some (#[x], fun
      | #[u] => guardedPow u k
      | _ => throwError "rcf: a fixed-field power needs one operand value")
  return none

/-- Evaluate a closed payload of type `QAdjoin a`, cached by structural equality. -/
private meta partial def payloadGo {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (a : Q(AlgebraicNumber)) (pruneZero : Bool)
    (leaf : Expr → MetaM (DensePoly Rat)) (source : Expr) :
    StateRefT (Std.HashMap Expr (PolyQuot p root)) MetaM (PolyQuot p root) := do
  if let some v := (← get)[source]? then return v
  let mut current := source.consumeMData
  let mut result := none
  for _ in [:9] do
    if let .letE _ _ bound body _ := current then
      result := some (← payloadGo a pruneZero leaf (body.instantiate1 bound))
      break
    if let some (operands, combine) ← payloadOp? (root := root) a pruneZero current then
      let mut values := #[]
      for operand in operands do
        values := values.push (← payloadGo a pruneZero leaf operand)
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
`guardedMul`, `guardedDiv` and `guardedPow`, polling for heartbeats before each
product; `x ^ 0` is `1` without evaluating `x` unless `pruneZero` is false, as
for a caller that evaluates the payload natively again. Any other subterm, including a
power with another exponent or instance, is evaluated by `leaf` as written; the callers'
leaves evaluate under `FieldRuntime.limited`, which bounds and polls the field powers and
inverses inside it. Its value, like every intermediate value, is bounded by `guardBits`
before it is used. -/
meta def payload {p : ZPoly} {root : SimpleRoot p} [ZPoly.CheckedIrreducible p]
    (a : Q(AlgebraicNumber)) (leaf : Expr → MetaM (DensePoly Rat)) (source : Expr)
    (pruneZero : Bool := true) : MetaM (PolyQuot p root) :=
  (payloadGo a pruneZero leaf source).run' {}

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
    (pExpr rootExpr rep hrep hr : Expr)
    (a b : Result p root) (value : PolyQuot p root) (source : Expr) : MetaM (Result p root) := do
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

/-- The program a compilation records: a cache from source expressions to their
results and nodes, the nodes in evaluation order with their values, and the
leaf values. -/
structure Program (p : ZPoly) (root : SimpleRoot p) where
  /-- Compiled source expressions, with their results and node indices. -/
  cache : Std.HashMap Expr (Result p root × Nat) := {}
  /-- The program nodes in evaluation order. -/
  nodes : Array FieldProgram.Node := #[]
  /-- The value of each node, indexed like `nodes`. -/
  values : Array (PolyQuot p root) := #[]
  /-- The values of the leaves. -/
  leaves : Array (PolyQuot p root) := #[]

/-- The compilation monad: `MetaM` with the recorded `Program` as state. -/
abbrev CompileM (p : ZPoly) (root : SimpleRoot p) := StateRefT (Program p root) MetaM

/-- Append a node and compute its value with `FieldProgram.Node.step` at the
fixed limits, so the recorded values are those of `FieldProgram.run`. -/
private meta def emit {p : ZPoly} {root : SimpleRoot p} [ZPoly.CheckedIrreducible p]
    (node : FieldProgram.Node) : CompileM p root (PolyQuot p root × Nat) := do
  let state ← get
  let index := state.values.size
  -- A power or division is `Node.step` with its native steps run one at a time.
  let value ← match node with
    | .pow a n => do
      let value ← guardedPow (FieldProgram.get state.values a) n
      lift fun _ => FieldProgram.guardBits limits value
      pure value
    | .div a b => do
      -- Poll first, so a zero divisor does not mask a pending stop.
      Core.checkSystem "rcf coefficient evaluation"
      let divisor := FieldProgram.get state.values b
      if divisor = 0 then throwError Hex.RCF.Reify.zeroDivisor
      let value ← guardedDiv (FieldProgram.get state.values a) divisor
      lift fun _ => FieldProgram.guardBits limits value
      pure value
    | _ => lift fun _ => node.step limits state.leaves state.values index
  modify fun state => { state with nodes := state.nodes.push node }
  modify fun state => { state with values := state.values.push value }
  return (value, index)

mutual

/-- Compile with results cached by structural equality, so a shared subterm is
compiled once and the traversal follows the size of the source as a DAG. The
key is structural, not a pointer, because unfolding a
`RealAlgebraicNumber.toReal` constructor rebuilds its operands as fresh
`toReal` applications. -/
private meta partial def compileGo {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (divide : Result p root → Result p root → PolyQuot p root → Expr → MetaM (Result p root))
    (leaf : Expr → CompileM p root (Option (Nat × Result p root))) (source : Expr) :
    CompileM p root (Result p root × Nat) := do
  if let some r := (← get).cache[source]? then return r
  let r ← compileStep pExpr rootExpr rep hrep hr divide leaf source
  modify fun state => {state with cache := state.cache.insert source r}
  return r

/-- Compile one subterm to a program index and a field result. A subterm that
`leaf` recognises is a leaf reference; conversions and `toReal (ofRat q)` reuse
the index of the recursively compiled expression. Standard real arithmetic,
negation, inverse and literal natural powers emit guarded nodes, and exponent
zero emits one without compiling the base. Division and inverse pass the guarded
quotient to `divide` for its proof: a division returns that result, and an
inverse transports and checks its equality. A zero divisor or an exceeded
program limit fails; any other syntax must have a rational value under
`norm_num`. -/
private meta partial def compileStep {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (divide : Result p root → Result p root → PolyQuot p root → Expr → MetaM (Result p root))
    (leaf : Expr → CompileM p root (Option (Nat × Result p root))) (source : Expr) :
    CompileM p root (Result p root × Nat) := do
  if let some (i, result) ← leaf source then
    let (value, index) ← emit (.leaf i)
    return (← checked rep source {result with value}, index)
  let e := source.consumeMData
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  let sourceQ : Q(ℝ) ← pure source
  if let some (value, equality) ← Conversion.step? source then
    let (compiled, index) ← compileGo pExpr rootExpr rep hrep hr divide leaf value
    let proof ← mkEqTrans compiled.proof (← mkEqSymm equality)
    return (← checked rep source ⟨compiled.value, compiled.expression, proof⟩, index)
  if e.isAppOfArity ``RealAlgebraicNumber.toReal 1 &&
      e.appArg!.isAppOfArity ``RealAlgebraicNumber.ofRat 1 then
    let rational : Q(ℚ) := e.appArg!.appArg!
    let (compiled, index) ← compileGo pExpr rootExpr rep hrep hr divide leaf q(($rational : ℝ))
    let interpretation ← mkAppM ``RealAlgebraicNumber.ofRat_toReal #[rational]
    let proof ← mkEqTrans compiled.proof (← mkEqSymm interpretation)
    return (← checked rep source ⟨compiled.value, compiled.expression, proof⟩, index)
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) &&
      args.size == 6 then
    let left : Q(ℝ) ← pure args[4]!
    let right : Q(ℝ) ← pure args[5]!
    let canonical := if op == some ``HAdd.hAdd then q($left + $right)
      else if op == some ``HSub.hSub then q($left - $right)
      else if op == some ``HMul.hMul then q($left * $right) else q($left / $right)
    unless ← isDefEq e canonical do
      throwError "rcf: nonstandard fixed-field arithmetic instance"
    let (a, ia) ← compileGo pExpr rootExpr rep hrep hr divide leaf args[4]!
    let (b, ib) ← compileGo pExpr rootExpr rep hrep hr divide leaf args[5]!
    if op == some ``HDiv.hDiv then
      let (value, index) ← emit (.div ia ib)
      return (← divide a b value source, index)
    let node : FieldProgram.Node := if op == some ``HAdd.hAdd then .add ia ib
      else if op == some ``HSub.hSub then .sub ia ib else .mul ia ib
    let (value, index) ← emit node
    let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
    let vb : Q(ℝ) ← mkAppM ``Field.value #[rep, b.expression]
    let ha : Q($va = $left) ← pure a.proof
    let hb : Q($vb = $right) ← pure b.proof
    let (name, congr) := if op == some ``HAdd.hAdd then
        (``Field.value_add, q(congrArg₂ (fun x y : ℝ => x + y) $ha $hb))
      else if op == some ``HSub.hSub then
        (``Field.value_sub, q(congrArg₂ (fun x y : ℝ => x - y) $ha $hb))
      else (``Field.value_mul, q(congrArg₂ (fun x y : ℝ => x * y) $ha $hb))
    let expression ← mkAppM op.get! #[a.expression, b.expression]
    let mapped ← mkAppM name #[rep, hrep, hr, a.expression, b.expression]
    return (← checked rep source ⟨value, expression, ← mkEqTrans mapped congr⟩, index)
  if [``Neg.neg, ``Inv.inv].any (op == some ·) && args.size == 3 then
    let operand : Q(ℝ) ← pure args[2]!
    let canonical := if op == some ``Neg.neg then q(-$operand) else q($operand⁻¹)
    unless ← isDefEq e canonical do
      throwError "rcf: nonstandard fixed-field unary instance"
    let (a, ia) ← compileGo pExpr rootExpr rep hrep hr divide leaf args[2]!
    if op == some ``Inv.inv then
      let one : Q(ℝ) := q((1 : ℝ))
      let (unit, iu) ← compileGo pExpr rootExpr rep hrep hr divide leaf one
      let (value, index) ← emit (.div iu ia)
      let divided ← divide unit a value q(1 / $operand)
      let proof ← mkEqTrans divided.proof q(one_div $operand)
      return (← checked rep source ⟨divided.value, divided.expression, proof⟩, index)
    let (value, index) ← emit (.neg ia)
    let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
    let ha : Q($va = $operand) ← pure a.proof
    let expression ← mkAppM ``Neg.neg #[a.expression]
    let mapped ← mkAppM ``Field.value_neg #[rep, hrep, hr, a.expression]
    let proof ← mkEqTrans mapped q(congrArg (fun x : ℝ => -x) $ha)
    return (← checked rep source ⟨value, expression, proof⟩, index)
  let isNatPower ← if e.isAppOfArity ``HPow.hPow 6 then
      isNatExponent args[5]! else pure false
  if isNatPower then
    let base : Q(ℝ) ← pure args[4]!
    let exponent : Q(ℕ) ← pure args[5]!
    unless ← isDefEq e q($base ^ $exponent) do
      throwError "rcf: nonstandard fixed-field power instance"
    let some n ← natExponent? exponent |
      throwError "rcf: fixed-field power requires a natural literal"
    if n = 0 then
      -- `c ^ 0 = 1` whatever `c` is, so the base is not evaluated. Its divisors
      -- remain in the source inventory.
      let (value, index) ← emit (.rat 1)
      let expression := mkApp3 (mkConst ``PolyQuot.ofRat) pExpr rootExpr q((1 : Rat))
      let hom ← mkAppM ``FieldSpecialize.value_ofRat #[rep, hrep, hr, q((1 : Rat))]
      let zero : Q($exponent = 0) := (q(Eq.refl (0 : ℕ)) : Expr)
      let proof ← mkEqTrans hom
        q((Rat.cast_one (α := ℝ)).trans ((congrArg (fun k : ℕ => $base ^ k) $zero).trans
          (pow_zero $base)).symm)
      return (← checked rep source ⟨value, expression, proof⟩, index)
    let (a, ia) ← compileGo pExpr rootExpr rep hrep hr divide leaf args[4]!
    let (value, index) ← emit (.pow ia n)
    let va : Q(ℝ) ← mkAppM ``Field.value #[rep, a.expression]
    let ha : Q($va = $base) ← pure a.proof
    let expression ← mkAppM ``HPow.hPow #[a.expression, exponent]
    let mapped ← mkAppM ``Field.value_pow #[rep, hrep, hr, a.expression, exponent]
    let proof ← mkEqTrans mapped q(congrArg (fun x : ℝ => x ^ $exponent) $ha)
    return (← checked rep source ⟨value, expression, proof⟩, index)
  let ⟨value, n, d, h⟩ ← Mathlib.Meta.NormNum.deriveRat sourceQ
    (_inst := q(inferInstance))
  let (value, index) ← emit (.rat value)
  let rational : Q(ℚ) := q(($n : ℚ) / $d)
  let expression := mkApp3 (mkConst ``PolyQuot.ofRat) pExpr rootExpr rational
  let hom ← mkAppM ``FieldSpecialize.value_ofRat #[rep, hrep, hr, rational]
  let raw : Q(((($n : ℚ) / $d : ℚ) : ℝ) = ($n : ℝ) / $d) :=
    q(by push_cast; rfl)
  let proof ← mkEqTrans hom (← mkEqTrans raw q(($h).to_raw_eq.symm))
  return (← checked rep source ⟨value, expression, proof⟩, index)

end

/-- Compile source arithmetic from already authenticated leaves, recording its
program. This traversal constructs ordinary arithmetic proofs and delegates
division evidence to its caller, which receives the quotient's value; it
neither selects roots nor simplifies away original divisor obligations. -/
meta def compileWith {p : ZPoly} {root : SimpleRoot p} [ZPoly.CheckedIrreducible p]
    (pExpr rootExpr rep hrep hr : Expr)
    (divide : Result p root → Result p root → PolyQuot p root → Expr → MetaM (Result p root))
    (leaf : Expr → MetaM (Option (Result p root))) (source : Expr) :
    MetaM (Result p root) := do
  let collect (e : Expr) : CompileM p root (Option (Nat × Result p root)) := do
    let some result ← leaf e | return none
    let index := (← get).leaves.size
    modify fun state => {state with leaves := state.leaves.push result.value}
    return some (index, result)
  return (← (compileGo pExpr rootExpr rep hrep hr divide collect source).run' {}).1

/-- Compile with the existing global field-interpretation proof. -/
meta def compile {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (leaf : Expr → MetaM (Option (Result p root))) (source : Expr) :
    MetaM (Result p root) :=
  compileWith pExpr rootExpr rep hrep hr
    (fun a b value source => quotient pExpr rootExpr rep hrep hr a b value source) leaf source

/-- Native field division proposes coordinates. Its proof uses only the checked
nonzero interpretation of the denominator and the literal multiplication
identity; no global irreducibility or inverse law is quoted. -/
private meta def guardedQuotient {p : ZPoly} {root : SimpleRoot p}
    (pExpr rootExpr rep hrep hr : Expr)
    (nonzero : Result p root → MetaM Expr)
    (a b : Result p root) (value : PolyQuot p root) (source : Expr) : MetaM (Result p root) := do
  let denominator : Q(ℝ) ← mkAppM ``Field.value #[rep, b.expression]
  let guard ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.FieldCompile.denominator
    q($denominator ≠ 0) (← nonzero b)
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

/-- Compile several sources into one recorded program over the given leaf values,
with finite denominator evidence. A leaf is reported with its index into
`leaves`. Returns each source's result and node, the program's nodes and their
values; the values are those `FieldProgram.run` computes at `limits`. `after` runs
on each source's result as soon as it is compiled, before later sources. -/
meta def compileProgram {p : ZPoly} {root : SimpleRoot p}
    [ZPoly.CheckedIrreducible p] (pExpr rootExpr rep hrep hr : Expr)
    (leaves : Array (PolyQuot p root))
    (leaf : Expr → MetaM (Option (Nat × Result p root)))
    (nonzero : Result p root → MetaM Expr) (sources : Array Expr)
    (after : Nat → Result p root → MetaM Unit := fun _ _ => pure ()) :
    MetaM (Array (Result p root × Nat) × Array FieldProgram.Node × Array (PolyQuot p root)) := do
  let run : CompileM p root (Array (Result p root × Nat)) := sources.mapIdxM fun i source => do
    let result ← compileGo pExpr rootExpr rep hrep hr
      (guardedQuotient pExpr rootExpr rep hrep hr nonzero) (fun e => leaf e) source
    after i result.1
    return result
  let (results, state) ← run.run {leaves}
  return (results, state.nodes, state.values)

end Hex.RCF.RealCoefficients.FieldCompile
