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

/-- The reifier's limits: the ring budgets and the formula-node guard. -/
structure Config where
  ring : Reflect.Config := {}
  /-- The *uninterruptible-evaluation guard* on the size of the collected formula after
  biconditional expansion (`Tree.nodeCount`). See `formulaNodesName`. -/
  formulaNodes : Nat := 20000
  reference : Syntax := .missing

/-- The name reported when `Config.formulaNodes` declines.

The collection walk polls `Core.checkSystem` at every node it visits, so `maxHeartbeats`
bounds the collected tree. A biconditional is a single node of that tree, but each of its
consumers expands it, copying both sides: `Tree.prefix`, `Scoped.toPrenex` and the
compiled passes over the evaluated `QF` (`QF.nnf`, `QF.kernelBody`, the atom and sign
lists of the search and its certificates) take time at least linear in `Tree.nodeCount`,
which doubles with each nested biconditional while the walk grows by a constant. Those passes
are pure compiled code that neither heartbeats nor cancellation can stop, so the expanded
size is guarded before any of them runs. -/
def formulaNodesName : String := "formula nodes after biconditional expansion \
  (uninterruptible-evaluation guard)"

/-- Provider diagnostics retain their original structured reason and usage. -/
inductive Error where
  | unsupported (source : Expr) (reason : String)
  | budget (reason : Reflect.BudgetExhausted)
  /-- A consumer's own named limit, outside the ring budget: `consumed` of it
  was already in use when `requested` more would exceed `limit`. -/
  | exceeded (name : String) (limit consumed requested : Nat)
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
  inputs : Array Expr := #[]
  /-- The index in `inputs` of each numerator, so that equal atom numerators
  share one ring batch entry. -/
  inputIds : Std.HashMap Expr Nat := {}
  binders : Array Expr := #[]
  /-- Proved valuation equalities `F = V`, shared by every atom of a scope. -/
  coordinates : Std.HashMap (Expr × Expr) Expr := {}
  /-- The valuation of each binder scope, built once and shared by every atom
  of the scope. -/
  valuations : Std.HashMap (Array Expr) Expr := {}
  /-- The projection of sealed ring atoms into a binder scope, by atoms and
  scope, built once and shared by every atom of the scope, together with the
  sealed atoms with each coordinate outside the scope replaced by zero. -/
  projections : Std.HashMap (Array Expr × Array Expr) (Expr × Array Expr) := {}
  /-- Polynomial views already computed, by source pointer, with the coordinates
  they were computed against. A shared source subterm is viewed once, so the
  walk follows the size of the source as a DAG, and equal subterms get the
  same numerator and proof, keeping the output shared too. -/
  arithmeticCache : Std.HashMap Sym.ExprPtr (Array Expr × Arithmetic) := {}

abbrev ReifyM := StateRefT State (ExceptT Error MetaM)

def abort (e : Error) : ReifyM α := throwThe Error e

/-- Check one step against an uninterruptible-evaluation guard of the ring
budget and record it. The reifier charges `coefficientBits` with the size of
every rational it evaluates (a scalar, a denominator, or a power of either)
before Lean's `Nat` and `Rat` arithmetic, `norm_num` or the kernel computes it
in single bignum operations. -/
def charge (dimension : Reflect.BudgetDimension) (amount : Nat) : ReifyM Unit := do
  match (← get).budget.charge dimension amount with
  | .error e => abort (.budget e)
  | .ok b => modify fun s => { s with budget := b }

/-- Decline a formula whose size after biconditional expansion is above
`Config.formulaNodes`: the guard named `formulaNodesName`. -/
def checkNodes (nodes : Nat) : ReifyM Unit := do
  let limit := (← get).config.formulaNodes
  if nodes > limit then abort (.exceeded formulaNodesName limit 0 nodes)

/-- A cooperative heartbeat and cancellation point in a quoting or reification
loop. Proof construction is bounded by `maxHeartbeats` and the cancellation
token rather than by a reflection budget; every loop that builds proofs calls
this once per step so that neither limit is observed late. -/
def checkpoint (loop : String) : ReifyM Unit :=
  Core.checkSystem loop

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
its sizes alone. The walk therefore follows the same tree and polls
`Core.checkSystem` at every node, so it stops at `maxHeartbeats`; normalization
then walks a tree that this walk has already visited. -/
private partial def scalarSize (source : Expr) : ReifyM (Nat × Nat) := do
  checkpoint "real-formula scalar"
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
    let (n, d) ← scalarSize args[4]!
    return ← bounded (n * k + 1) (d * k + 1)
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    let some k ← getNatValue? args[4]!
      | abort (.unsupported source "scientific notation requires a literal exponent")
    let (n, _) ← scalarSize args[2]!
    let d := 4 * k + 1
    return ← bounded (n + d) d
  abort (.unsupported source "expected rational literal arithmetic")

/-- Evaluate a closed scalar to a rational literal with `norm_num`. Like
`scalarSize`, this walks the scalar as a tree, so its cost is the scalar's tree
size, not its DAG size; a scalar with exponentially many tree nodes stops at
`maxHeartbeats` with a heartbeat error rather than being declined. -/
private def scalar (e : Expr) : ReifyM (Rat × Arithmetic) := do
  let _ ← scalarSize e
  let eQ : Q(ℝ) := e
  let result : Option (Rat × Expr) ← liftM <| observing? do
    let ⟨value, _, _, proof⟩ ← Mathlib.Meta.NormNum.deriveRat eQ (_inst := q(inferInstance))
    pure (value, proof)
  let some (value, proof) := result
    | abort (.unsupported e "expected a rational literal")
  charge .coefficientBits (max (value.num.natAbs.log2 + 1) (value.den.log2 + 1))
  return (value, ⟨realInt value.num, value.den,
    ← mkAppM ``Denominator.scalar #[proof]⟩)

/-- `Denominator.pow`, with `d ^ k = n` closed by `rfl`. The step is assembled
without unification: the elaborator refuses to evaluate a literal power above
`exponentiation.threshold`, while the kernel evaluates it directly. -/
private def powProof (h k : Expr) (n : Nat) : ReifyM Expr := do
  let some (_, lhs, rhs) := (← instantiateMVars (← inferType h)).eq?
    | abort (.internal "denominator proof is not an equality")
  let nQ := toExpr n
  let f := mkAppN (mkConst ``Denominator.pow)
    #[lhs.appFn!.appArg!, rhs, lhs.appArg!.appArg!, h, k, nQ]
  let .forallE _ hn _ _ ← inferType f
    | abort (.internal "unexpected type of the power rule")
  return mkApp f (← mkExpectedTypeHint (← mkEqRefl nQ) hn)

/-- `Denominator.add` or `Denominator.sub` at the common denominator `l`, with
`d * u = l` and `e * v = l` closed by `rfl` and assembled without unification,
as in `powProof`. -/
private def lcmProof (rule : Name) (ha hb : Expr) (u v l : Nat) : ReifyM Expr := do
  let some (_, la, p) := (← instantiateMVars (← inferType ha)).eq?
    | abort (.internal "denominator proof is not an equality")
  let some (_, lb, q) := (← instantiateMVars (← inferType hb)).eq?
    | abort (.internal "denominator proof is not an equality")
  let a := la.appFn!.appArg!
  let d := la.appArg!.appArg!
  let b := lb.appFn!.appArg!
  let e := lb.appArg!.appArg!
  let lQ := toExpr l
  let uQ := toExpr u
  let vQ := toExpr v
  let refl ← mkEqRefl lQ
  let hu ← mkExpectedTypeHint refl (← mkEq (mkNatMul d uQ) lQ)
  let hv ← mkExpectedTypeHint refl (← mkEq (mkNatMul e vQ) lQ)
  return mkAppN (mkConst rule) #[a, b, p, q, d, e, lQ, uQ, vQ, ha, hb, hu, hv]

/-- Whether a closed divisor contains a division. `norm_num` evaluates a real
division by zero to zero, so such a divisor is first checked node by node. One
`Expr.find?` call visits each distinct subterm once. -/
private def hasDivision (e : Expr) : Bool :=
  (e.find? fun s => s.isAppOfArity ``HDiv.hDiv 6).isSome

/-- Whether `e` mentions one of the coordinates, in one `Expr.find?` call, which
visits each distinct subterm once. -/
private def mentionsCoordinate (coords : Array Expr) (e : Expr) : Bool :=
  e.hasFVar && !coords.isEmpty &&
    let ids : FVarIdSet := coords.foldl (fun s x => s.insert x.fvarId!) {}
    (e.find? fun s => s.isFVar && ids.contains s.fvarId!).isSome

private def positive (n : Nat) : MetaM Expr := do
  let n : Q(ℕ) := toExpr n
  mkDecideProof q(0 < $n)

mutual

/-- Recognize only polynomial operations and literal scalar casts. Unknown
functions are rejected before ring reflection can hide them as opaque atoms.
Results are cached by source pointer, so a DAG-shaped source is walked once
per distinct subterm. The `coefficientBits` charges skipped on a cache hit are
maxima that the first visit already recorded. -/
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
    if op == some ``HMul.hMul then
      return ⟨realMul a.numerator b.numerator, a.denominator * b.denominator,
        ← mkAppM ``Denominator.mul #[a.proof, b.proof]⟩
    -- A sum or difference is cleared by the least common multiple of the two
    -- denominators, so that repeatedly adding terms with a common denominator
    -- does not square it.
    let l := Nat.lcm a.denominator b.denominator
    let u := l / a.denominator
    let v := l / b.denominator
    let lhs : Q(ℝ) := realMul a.numerator (realNat u)
    let rhs : Q(ℝ) := realMul b.numerator (realNat v)
    let (num, rule) := if op == some ``HSub.hSub then (q($lhs - $rhs), ``Denominator.sub)
      else (q($lhs + $rhs), ``Denominator.add)
    return ⟨num, l, ← lcmProof rule a.proof b.proof u v l⟩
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
    let a ← arithmetic coords args[4]!
    charge .coefficientBits (if a.denominator ≤ 1 then 1 else (a.denominator.log2 + 1) * k)
    let num : Q(ℝ) := a.numerator
    let kQ : Q(ℕ) := toExpr k
    let d := a.denominator ^ k
    return ⟨q($num ^ $kQ), d, ← powProof a.proof kQ d⟩
  if op == some ``HDiv.hDiv then
    unless args.size == 6 do abort (.unsupported source "malformed division")
    let a ← arithmetic coords args[4]!
    if mentionsCoordinate coords args[5]! then
      abort (.unsupported source "division by a non-constant expression is unsupported")
    -- `scalar` validates the divisor against the closed rational grammar, so a
    -- closed non-polynomial expression is not accepted merely because a
    -- simplifier knows its value, and evaluates it. A divisor that itself
    -- contains a division is first walked by `arithmetic`, which declines an
    -- inner real division by zero that `norm_num` would evaluate to zero. A
    -- division under a scalar cast is read by `scalar` in both walks, as it was
    -- when the divisor was always walked.
    if hasDivision args[5]! then
      let _ ← arithmetic #[] args[5]!
    let (value, b) ← scalar args[5]!
    if value == 0 then abort (.unsupported source "division by zero is unsupported")
    let k := value.num.natAbs
    charge .coefficientBits (a.denominator.log2 + k.log2 + 2)
    let negative := decide (value < 0)
    let num := realMul (bif negative then realNeg a.numerator else a.numerator)
      (realNat value.den)
    let divisorProof ← mkAppM
      (bif negative then ``Denominator.negative else ``Denominator.natural) #[b.proof]
    let proof ← mkAppM (bif negative then ``Denominator.div_neg else ``Denominator.div_pos)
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
