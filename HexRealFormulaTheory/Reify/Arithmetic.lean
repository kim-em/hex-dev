/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory.ReifyProof
public meta import HexReflect.Session
public meta import Mathlib.Tactic.NormNum
public meta import Qq

public meta section

/-! Rational source views, resource accounting, and structured frontend declines. -/

namespace Hex.RealFormula.Reify

open Lean Meta Qq

/-- Consumer limits include the expanded formula tree as well as ring budgets. -/
structure Config where
  ring : Reflect.Config := {}
  formulaNodes : Nat := 20000
  reference : Syntax := .missing

/-- Provider diagnostics retain their original structured reason and usage. -/
inductive Error where
  | unsupported (source : Expr) (reason : String)
  | budget (reason : Reflect.BudgetExhausted)
  | formulaBudget (limit requested : Nat)
  | providerDeclined (reason : Reflect.Decline) (usage : Reflect.BudgetUsage)
      (conditions : Array Reflect.Condition)
  | providerFailure (reason : Reflect.Failure) (conditions : Array Reflect.Condition)
  | providerConditions (conditions : Array Reflect.Condition)
  | internal (reason : String)

/-- A proof of `source * denominator = numerator`, with a positive natural denominator. -/
structure Arithmetic where
  numerator : Expr
  denominator : Nat
  proof : Expr

structure State where
  config : Config
  budget : Reflect.BudgetState
  /-- Formula nodes already constructed, including expansion of local definitions. -/
  formulaSize : Nat := 0
  inputs : Array Expr := #[]
  binders : Array Expr := #[]
  /-- Distinct proof nodes already charged by `accountShared`. -/
  proofSeen : ExprSet := {}
  /-- Proved valuation equalities `F = V`, shared by every atom of a scope. -/
  coordinates : Array (Expr × Expr × Expr) := #[]
  /-- Polynomial views already computed, by source pointer, with the coordinates
  they were computed against. A shared source subterm is viewed once, so the
  walk follows the size of the source as a DAG, and equal subterms get the
  same numerator and proof, keeping the output shared too. -/
  arithmeticCache : Std.HashMap Sym.ExprPtr (Array Expr × Arithmetic) := {}

abbrev ReifyM := StateRefT State (ExceptT Error MetaM)

def abort (e : Error) : ReifyM α := throwThe Error e

def charge (dimension : Reflect.BudgetDimension) (amount : Nat) : ReifyM Unit := do
  match (← get).budget.charge dimension amount with
  | .error e => abort (.budget e)
  | .ok b => modify fun s => { s with budget := b }

def formulaBudget (nodes : Nat) : ReifyM Unit := do
  let limit := (← get).config.formulaNodes
  if nodes > limit then abort (.formulaBudget limit nodes)

def accountProof (proof : Expr) : ReifyM Unit := do
  let cap := (← get).budget.remaining.proofNodes
  charge .proofNodes (Reflect.proofNodeCount #[proof] (cap + 1))

/-- The distinct nodes of `e` that are not in `seen`, stopping at the cap.
`seen` is only read, so it stays as it was if charging the new nodes fails. -/
def newNodes (e : Expr) (cap : Nat) (seen : ExprSet) : ExprSet :=
  (visit e |>.run {}).2
where
  visit (e : Expr) : StateM ExprSet Unit := do
    if (← get).size ≥ cap || seen.contains e || (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app f a => visit f; visit a
    | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ b | .proj _ _ b => visit b
    | _ => pure ()

/-- Charge the proof nodes of `proof` not already charged by an earlier
`accountShared`. The reifier's atom proofs share their context, so charging each
in full would count that context once per atom. -/
def accountShared (proof : Expr) : ReifyM Unit := do
  let cap := (← get).budget.remaining.proofNodes
  -- Count the new nodes apart from the charged set, which is extended only once
  -- they are paid for, so a declined charge leaves it as it was.
  let fresh := newNodes proof (cap + 1) (← get).proofSeen
  charge .proofNodes fresh.size
  modify fun s => { s with proofSeen := fresh.fold (·.insert ·) s.proofSeen }

def realNat (n : Nat) : Expr :=
  let n : Q(ℕ) := toExpr n
  q(($n : ℝ))

def realInt (n : Int) : Expr :=
  let n : Q(ℤ) := toExpr n
  q(($n : ℝ))

def realMul (a b : Expr) : Expr :=
  let a : Q(ℝ) := a; let b : Q(ℝ) := b
  q($a * $b)

def realSub (a b : Expr) : Expr :=
  let a : Q(ℝ) := a; let b : Q(ℝ) := b
  q($a - $b)

def realNeg (a : Expr) : Expr :=
  let a : Q(ℝ) := a
  q(-$a)

private def bounded (numerator denominator : Nat) : ReifyM (Nat × Nat) := do
  charge .coefficientBits (max numerator denominator)
  return (numerator, denominator)

/-- Bound scalar numerator and denominator sizes before normalization. The
accepted scalar grammar is rational arithmetic and literal casts, not arbitrary
closed functions that a simplifier might happen to evaluate.

Normalization walks the scalar as an unshared tree, and a literal power such as
`(t * t) ^ 0` resets the size bound, so a DAG-shaped scalar is not bounded by
its sizes alone. The walk therefore also counts its visits and stops once they
exceed the remaining `reflectedNodes` budget; it charges nothing, since the
scalar is reflected as a single rational. -/
private partial def scalarSize (source : Expr) : StateRefT Nat ReifyM (Nat × Nat) := do
  let visits := (← get) + 1
  set visits
  let budget := (← (get : ReifyM State)).budget
  let remaining := budget.remaining.reflectedNodes
  if visits > remaining then
    abort (.budget (budget.exhausted .reflectedNodes (remaining + 1)))
  let e := source.consumeMData
  if let some n := getRawNatValue? e then return ← bounded (n.log2 + 1) 1
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let some n := getRawNatValue? args[1]!
      | abort (.unsupported source "coefficient numeral is not literal")
    return ← bounded (n.log2 + 1) 1
  if op == some ``Neg.neg && args.size == 3 then return ← scalarSize args[2]!
  if [``Int.cast, ``Nat.cast, ``Rat.cast, ``RatCast.ratCast, ``Int.ofNat,
      ``Int.negOfNat, ``Rat.ofInt].any (fun name => op == some name) && !args.isEmpty then
    return ← scalarSize args.back!
  if e.isAppOfArity ``Int.negSucc 1 then
    let (n, d) ← scalarSize args[0]!
    return ← bounded (n + 1) d
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any
      (fun name => op == some name) && args.size == 6 then
    let (a, d) ← scalarSize args[4]!
    let (b, e) ← scalarSize args[5]!
    if op == some ``HMul.hMul then return ← bounded (a + b) (d + e)
    if op == some ``HDiv.hDiv then return ← bounded (a + e) (d + b)
    return ← bounded (max (a + e) (b + d) + 1) (d + e)
  if e.isAppOfArity ``HPow.hPow 6 then
    let some k ← getNatValue? args[5]!
      | abort (.unsupported source "scalar powers require literal natural exponents")
    charge .exponent k
    let (n, d) ← scalarSize args[4]!
    return ← bounded (n * k + 1) (d * k + 1)
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    let some k ← getNatValue? args[4]!
      | abort (.unsupported source "scientific notation requires a literal exponent")
    charge .exponent k
    let (n, _) ← scalarSize args[2]!
    return ← bounded (n + 4 * k + 1) (4 * k + 1)
  abort (.unsupported source "expected rational literal arithmetic")

private def scalar (e : Expr) : ReifyM (Rat × Arithmetic) := do
  let _ ← (scalarSize e).run' 0
  let eQ : Q(ℝ) := e
  let result : Option (Rat × Expr) ← liftM <| observing? do
    let ⟨value, _, _, proof⟩ ← Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
    pure (value, proof)
  let some (value, proof) := result
    | abort (.unsupported e "expected a rational literal")
  charge .coefficientBits (max (value.num.natAbs.log2 + 1) (value.den.log2 + 1))
  return (value, ⟨realInt value.num, value.den,
    ← mkAppM ``Denominator.scalar #[proof]⟩)

private def positive (n : Nat) : MetaM Expr := do
  let n : Q(ℕ) := toExpr n
  mkDecideProof q(0 < $n)

mutual

/-- Recognize only polynomial operations and literal scalar casts. Unknown
functions are rejected before ring reflection can hide them as opaque atoms.
Results are cached by source pointer, so a DAG-shaped source is walked once
per distinct subterm. The budget charges skipped on a cache hit are maxima
(`exponent`, `coefficientBits`) that the first visit already recorded. -/
partial def arithmetic (coords : Array Expr) (source : Expr) : ReifyM Arithmetic := do
  let key : Sym.ExprPtr := { expr := source }
  if let some (cs, r) := (← get).arithmeticCache[key]? then
    if cs == coords then return r
  let r ← arithmeticStep coords source
  modify fun s => { s with arithmeticCache := s.arithmeticCache.insert key (coords, r) }
  return r

/-- One step of `arithmetic`, recursing through the cache. -/
partial def arithmeticStep (coords : Array Expr) (source : Expr) : ReifyM Arithmetic := do
  let e := source.consumeMData
  if e.isFVar then
    unless coords.contains e do
      abort (.unsupported source "undeclared real parameter")
    return ⟨e, 1, ← mkAppM ``Denominator.leaf #[e]⟩
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if op == some ``HAdd.hAdd || op == some ``HSub.hSub || op == some ``HMul.hMul then
    unless args.size == 6 do abort (.unsupported source "malformed arithmetic application")
    let a ← arithmetic coords args[4]!
    let b ← arithmetic coords args[5]!
    charge .coefficientBits (a.denominator.log2 + b.denominator.log2 + 2)
    let (num, rule) := if op == some ``HMul.hMul then
        (realMul a.numerator b.numerator, ``Denominator.mul)
      else if op == some ``HSub.hSub then
        (realSub (realMul a.numerator (realNat b.denominator))
          (realMul b.numerator (realNat a.denominator)), ``Denominator.sub)
      else
        let l : Q(ℝ) := realMul a.numerator (realNat b.denominator)
        let r : Q(ℝ) := realMul b.numerator (realNat a.denominator)
        (q($l + $r), ``Denominator.add)
    return ⟨num, a.denominator * b.denominator, ← mkAppM rule #[a.proof, b.proof]⟩
  if op == some ``Neg.neg then
    unless args.size == 3 do abort (.unsupported source "malformed negation")
    let a ← arithmetic coords args[2]!
    return ⟨realNeg a.numerator, a.denominator, ← mkAppM ``Denominator.neg #[a.proof]⟩
  if op == some ``HPow.hPow then
    unless args.size == 6 do abort (.unsupported source "malformed power")
    unless ← isDefEq (← inferType args[5]!) (mkConst ``Nat) do
      abort (.unsupported source
        "power exponent must have type Nat: a power with a real exponent is unsupported")
    let some k ← getNatValue? args[5]!
      | abort (.unsupported source "power exponent must be a literal natural number")
    charge .exponent k
    let a ← arithmetic coords args[4]!
    charge .coefficientBits (if a.denominator ≤ 1 then 1 else (a.denominator.log2 + 1) * k)
    let num : Q(ℝ) := a.numerator
    let kQ : Q(ℕ) := toExpr k
    return ⟨q($num ^ $kQ), a.denominator ^ k, ← mkAppM ``Denominator.pow #[a.proof, kQ]⟩
  if op == some ``HDiv.hDiv then
    unless args.size == 6 do abort (.unsupported source "malformed division")
    let a ← arithmetic coords args[4]!
    if coords.any fun x => args[5]!.containsFVar x.fvarId! then
      abort (.unsupported source "division by a non-constant expression is unsupported")
    -- Validate the divisor's syntax too: a closed non-polynomial expression
    -- is not accepted merely because a simplifier knows its value.
    let _ ← arithmetic #[] args[5]!
    let (value, b) ← scalar args[5]!
    if value == 0 then abort (.unsupported source "division by zero is unsupported")
    let k := value.num.natAbs
    charge .coefficientBits (a.denominator.log2 + k.log2 + 2)
    let num := realMul (if value < 0 then realNeg a.numerator else a.numerator)
      (realNat value.den)
    let divisorProof ← mkAppM
      (if value < 0 then ``Denominator.negative else ``Denominator.natural) #[b.proof]
    let proof ← mkAppM (if value < 0 then ``Denominator.div_neg else ``Denominator.div_pos)
      #[a.proof, divisorProof, ← positive k]
    return ⟨num, a.denominator * k, proof⟩
  if op == some ``OfNat.ofNat || op == some ``Int.cast || op == some ``Nat.cast ||
      op == some ``Rat.cast || op == some ``RatCast.ratCast || op == some ``OfScientific.ofScientific then
    if e.hasFVar then
      abort (.unsupported source
        "a cast of a variable is unsupported: only casts of numeric literals are read")
    if e.hasMVar then
      abort (.unsupported source "scalar casts must contain literal coefficients")
    return (← scalar e).2
  if op == some ``Inv.inv && e.hasFVar then
    abort (.unsupported source "inverse of a non-constant expression is unsupported")
  if let some f := op then
    abort (.unsupported source s!"unsupported polynomial expression: `{f}` is not a polynomial \
      operation")
  abort (.unsupported source "unsupported polynomial expression")

end

end Hex.RealFormula.Reify
