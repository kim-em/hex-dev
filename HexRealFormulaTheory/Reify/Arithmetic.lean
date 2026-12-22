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
  /-- The ring-reflection configuration passed to the batch. Its `coefficientBits`
  budget also bounds every rational the reifier evaluates. -/
  ring : Reflect.Config := {}
  /-- The *uninterruptible-evaluation guard* on the size of the collected formula, each
  biconditional with a quantified operand counted as its expansion (`Tree.nodeCount`).
  See `formulaNodesName`. -/
  formulaNodes : Nat := 20000
  /-- The syntax at which a decline is reported. -/
  reference : Syntax := .missing

/-- The name reported when `Config.formulaNodes` declines.

The collection walk polls `Core.checkSystem` at every node it visits, so `maxHeartbeats`
bounds the collected tree. A biconditional is a single node of that tree and of the
evaluated `QF`, but `Tree.prefix` and `Scoped.toPrenex` expand one with a quantified
operand, copying both sides, so their time can be linear in `Tree.nodeCount`, which counts
such a biconditional as its expansion and so doubles with each nested one while the walk
grows by a constant. Those passes are pure compiled code that neither heartbeats nor
cancellation can stop, so the expanded size is guarded before any of them runs. The walk
itself declines as soon as it has visited more nodes than the limit (`visitNodes`). A
biconditional of quantifier-free operands stays one node through prenex conversion, and
counts as one: no compiled consumer copies a chain of them, since virtual substitution's
simplifier expands a biconditional only when both simplified operands are
biconditional-free. -/
def formulaNodesName : String := "formula nodes after biconditional expansion \
  (uninterruptible-evaluation guard)"

/-- Provider diagnostics retain their original structured reason and usage. -/
inductive Error where
  /-- The expression `source` lies outside the accepted fragment, for `reason`. -/
  | unsupported (source : Expr) (reason : String)
  /-- A charge against the ring budget, or a numeral-size guard, declined. -/
  | budget (reason : Reflect.BudgetExhausted)
  /-- A consumer's own named limit, outside the ring budget: `consumed` of it
  was already in use when `requested` more would exceed `limit`. -/
  | exceeded (name : String) (limit consumed requested : Nat)
  /-- The ring provider declined the batch, with its usage and pending conditions. -/
  | providerDeclined (reason : Reflect.Decline) (usage : Reflect.BudgetUsage)
      (conditions : Array Reflect.Condition)
  /-- The ring provider failed, with its pending conditions. -/
  | providerFailure (reason : Reflect.Failure) (conditions : Array Reflect.Condition)
  /-- The ring provider succeeded but left side conditions undischarged; they are not
  accepted as hidden assumptions. -/
  | providerConditions (conditions : Array Reflect.Condition)
  /-- A proof-reconstruction invariant failed: a reifier bug, not an unsupported input. -/
  | internal (reason : String)

/-- A denominator-cleared view of a real source expression: an integer-coefficient numerator,
a positive natural denominator, and a proof of `source * denominator = numerator`. -/
structure Cleared where
  /-- The cleared real expression: a polynomial in the scope's coordinates with integer
  literal coefficients, which the ring batch reifies. -/
  numerator : Expr
  /-- The positive denominator. -/
  denominator : Nat
  /-- A proof of `source * (denominator : ℝ) = numerator`. -/
  proof : Expr

/-- A binder scope's identity: its size and its last coordinate. Scopes extend
by pushing fresh binders, so these determine the scope. -/
abbrev ScopeKey := Nat × Option FVarId

/-- The `ScopeKey` of `scope`. -/
def scopeKey (scope : Array Expr) : ScopeKey := (scope.size, scope.back?.map (·.fvarId!))

/-- The reifier's state during one reification: its configuration, the remaining ring
budget, the ring batch inputs, the opened binders, and caches shared across binder
scopes. -/
structure State where
  /-- The reifier's limits. -/
  config : Config
  /-- The ring budget, charged by the reifier's own rational evaluations and by the batch. -/
  budget : Reflect.BudgetState
  /-- The distinct atom numerators, in order of first occurrence: the ring batch inputs. -/
  inputs : Array Expr := #[]
  /-- The index in `inputs` of each numerator, so that equal atom numerators
  share one ring batch entry. -/
  inputIds : Std.HashMap Expr Nat := {}
  /-- The real local constants of the source binders, in the order `collect` opened them;
  a binder's index here is its `Binder.id`. -/
  binders : Array Expr := #[]
  /-- The position of each coordinate in its binder scope. Scopes extend by
  pushing fresh binders, so a coordinate `x` with position `i` belongs to a scope
  `c` exactly when `c[i]` is `x`. -/
  positions : Std.HashMap FVarId Nat := {}
  /-- The number of leading scope coordinates the current polynomial view uses,
  maintained by `clearedCached`. -/
  need : Nat := 0
  /-- The number of formula nodes the collection walk has visited (`visitNodes`). -/
  visited : Nat := 0
  /-- Proved valuation equalities `F = V`, shared by every atom of a scope. -/
  coordinates : Std.HashMap (Expr × Expr) Expr := {}
  /-- The valuation of each binder scope, built once and shared by every atom
  of the scope. -/
  valuations : Std.HashMap ScopeKey Expr := {}
  /-- The projection of sealed ring atoms into a binder scope, by
  scope, built once and shared by every atom of the scope, together with the
  zero substitution of each sealed atom outside the scope. -/
  projections : Std.HashMap ScopeKey (Expr × Std.HashMap FVarId Expr) := {}
  /-- Polynomial views already computed, by source pointer, with the number of
  leading scope coordinates each uses and the coordinate at the last of those
  positions. Since scopes in one state extend each other by pushing binders, a
  view stays valid in every scope with that coordinate at that position, so a shared source subterm is viewed once across scopes, the walk
  follows the size of the source as a DAG, and equal subterms get the same
  numerator and proof, keeping the output shared too. -/
  clearedCache : Std.HashMap Sym.ExprPtr (Nat × Option Expr × Cleared) := {}

/-- The reifier's monad: `MetaM` with a structured decline (`Error`) and the `State`. -/
abbrev ReifyM := StateRefT State (ExceptT Error MetaM)

/-- Decline with the structured reason `e`. -/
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

/-- Decline by name a value of `bits` bits that Lean computes natively and the
kernel then checks, when `bits` is above `Reflect.kernelNumeralBits`, as
`Reflect.guardPower` declines a literal power: native `Nat.pow` may panic and the
kernel may refuse the numeral. -/
private def guardNumeral (bits : Nat) (step : String) : ReifyM Unit := do
  if bits > Reflect.kernelNumeralBits then
    abort (.budget {
      dimension := .coefficientBits, limit := Reflect.kernelNumeralBits,
      consumed := (← get).budget.consumed.get .coefficientBits, requested := bits,
      step := s!"{step}: its size bound exceeds {Reflect.kernelNumeralBits} bits, past \
        which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)" })

/-- `charge` for a value of at most `amount` bits that Lean computes natively and
the kernel then checks: `guardNumeral` applies whatever the budget. -/
private def chargeNumeral (amount : Nat) (step : String) : ReifyM Unit := do
  if (← get).budget.fits .coefficientBits amount then guardNumeral amount step
  charge .coefficientBits amount

/-- Decline `base ^ k` by name when the kernel would refuse to evaluate it: it
evaluates `Nat.pow` of a base above `1` only while the base's size in bytes times
the exponent is at most `2 ^ 27` (`reports/bench-results/hex-reflect-kernel-limits/`),
and a proof by `rfl` or `norm_num` replays the power. -/
private def guardKernelPow (base k : Nat) (step : String) : ReifyM Unit := do
  let bytes := 8 * (base.log2 / 64 + 1)
  if base > 1 && bytes * k > 2 ^ 27 then
    let s := (← get).budget
    abort (.budget {
      dimension := .coefficientBits, limit := 2 ^ 27 / bytes,
      consumed := s.consumed.get .coefficientBits, requested := k,
      step := s!"{step}: the kernel refuses `Nat.pow` of a base of {bytes} bytes \
        past the exponent {2 ^ 27 / bytes}" })

/-- Decline a formula whose size after prenex biconditional expansion is above
`Config.formulaNodes`: the guard named `formulaNodesName`. -/
def checkNodes (nodes : Nat) : ReifyM Unit := do
  let limit := (← get).config.formulaNodes
  if nodes > limit then abort (.exceeded formulaNodesName limit 0 nodes)

/-- Record that the collection walk visits `nodes` more nodes of the formula, and decline by
`formulaNodesName` as soon as it has visited more than `Config.formulaNodes`. Each node of the
collected tree counts at least once in `Tree.nodeCount`, so the number visited never exceeds the
size that `checkNodes` checks after the walk, and a formula that `checkNodes` accepts is never
declined here. The count bounds the walk while it runs: its continuations nest once per node
visited, and a formula much larger than the limit is not read. -/
def visitNodes (nodes : Nat) : ReifyM Unit := do
  let visited := (← get).visited + nodes
  let limit := (← get).config.formulaNodes
  if visited > limit then abort (.exceeded formulaNodesName limit 0 visited)
  modify fun s => { s with visited }

/-- A cooperative heartbeat and cancellation point in a quoting or reification
loop. Proof construction is bounded by `maxHeartbeats` and the cancellation
token rather than by a reflection budget; every loop that builds proofs calls
this once per step so that neither limit is observed late. -/
def checkpoint (loop : String) : ReifyM Unit :=
  Core.checkSystem loop

/-- The position of the coordinate `x` in `scope`, if `x` belongs to it: one
lookup, since every coordinate of `scope` is placed (see `clearedCached`). -/
def position? (scope : Array Expr) (x : Expr) : ReifyM (Option Nat) := do
  let some i := (← get).positions[x.fvarId!]? | return none
  return if scope[i]? == some x then some i else none

/-- Record that `x` is the coordinate at position `i` of its scope. -/
def place (x : Expr) (i : Nat) : ReifyM Unit :=
  modify fun s => { s with positions := s.positions.insert x.fvarId! i }

/-- The real `(n : ℝ)`, a cast of the natural literal `n`. -/
def realNat (n : Nat) : Expr :=
  let n : Q(ℕ) := toExpr n
  q(($n : ℝ))

/-- The real `(n : ℝ)`, a cast of the integer literal `n`. -/
def realInt (n : Int) : Expr :=
  let n : Q(ℤ) := toExpr n
  q(($n : ℝ))

/-- The real product `a * b`. -/
def realMul (a b : Expr) : Expr :=
  let a : Q(ℝ) := a; let b : Q(ℝ) := b
  q($a * $b)

/-- The real difference `a - b`. -/
def realSub (a b : Expr) : Expr :=
  let a : Q(ℝ) := a; let b : Q(ℝ) := b
  q($a - $b)

/-- The real negation `-a`. -/
def realNeg (a : Expr) : Expr :=
  let a : Q(ℝ) := a
  q(-$a)

/-- The bit-size bounds `numerator` and `denominator` of a closed scalar, returned unchanged
after the larger is charged against the coefficient-size budget and the kernel numeral-size
guard is applied to it. -/
private def bounded (numerator denominator : Nat) : ReifyM (Nat × Nat) := do
  chargeNumeral (max numerator denominator) "closed scalar"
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
    let size ← bounded (n + d) d
    -- `norm_num` replays `10 ^ k` directly only for a positive exponent.
    unless args[3]!.isConstOf ``Bool.true do
      guardKernelPow 10 k s!"scientific literal with exponent {k}"
    return size
  abort (.unsupported source "expected rational literal arithmetic")

/-- Evaluate a closed scalar to a rational literal with `norm_num`. Like
`scalarSize`, this walks the scalar as a tree, so its cost is the scalar's tree
size, not its DAG size; a scalar with exponentially many tree nodes stops at
`maxHeartbeats` with a heartbeat error rather than being declined. -/
private def scalar (e : Expr) : ReifyM (Rat × Cleared) := do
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

/-- `Denominator.pow`, with `d ^ k = n` closed by `rfl`, or `Denominator.pow_unit`
when the denominator `d` is `1`: the kernel declines `Nat.pow` at an exponent of
`2 ^ 32` or more even for the base `1`, and under the default `coefficientBits`
limit only that base reaches such an exponent. The step is assembled without
unification: the elaborator refuses to evaluate a literal power above
`exponentiation.threshold`, while the kernel evaluates one whose exponent is below
`2 ^ 32`. -/
private def powProof (h k : Expr) (d n : Nat) : ReifyM Expr := do
  let some (_, lhs, rhs) := (← instantiateMVars (← inferType h)).eq?
    | abort (.internal "denominator proof is not an equality")
  if d == 1 then
    let dE := lhs.appArg!.appArg!
    let f := mkAppN (mkConst ``Denominator.pow_unit) #[lhs.appFn!.appArg!, rhs, dE, h]
    let .forallE _ hd _ _ ← inferType f
      | abort (.internal "unexpected type of the unit power rule")
    return mkApp2 f (← mkExpectedTypeHint (← mkEqRefl (toExpr (1 : Nat))) hd) k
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

/-- Whether `e` mentions one of the coordinates, in one `Expr.findExt?` call,
which visits each distinct subterm once and, like `Expr.containsFVar`, skips
subterms without free variables. Membership is one position lookup. -/
private def mentionsCoordinate (coords : Array Expr) (e : Expr) : ReifyM Bool := do
  unless e.hasFVar && !coords.isEmpty do return false
  let positions := (← get).positions
  let inScope (x : Expr) : Bool :=
    match positions[x.fvarId!]? with
    | some i => coords[i]? == some x
    | none => false
  return (e.findExt? fun s =>
    if !s.hasFVar then .done
    else if s.isFVar && inScope s then .found
    else .visit).isSome

/-- A proof of `0 < n` for a literal `n`, by `decide`. -/
private def positive (n : Nat) : MetaM Expr := do
  let n : Q(ℕ) := toExpr n
  mkDecideProof q(0 < $n)

mutual

/-- The cached denominator-cleared view of `source` under the scope `coords`, for
`reify` and the recursion. Results are cached by source pointer, so a
DAG-shaped source is walked once per distinct subterm. Precondition: every
coordinate of `coords` is placed, and within one state every scope extends the
others' common prefix by pushing fresh binders, as `reify`'s scopes do. A cached
view is then reused wherever its last coordinate is at the same position, at
the cost of one lookup. The `coefficientBits` charges skipped on a cache hit are
maxima that the first visit already recorded. -/
partial def clearedCached (coords : Array Expr) (source : Expr) : ReifyM Cleared := do
  let key : Sym.ExprPtr := { expr := source }
  let outer := (← get).need
  if let some (k, last, r) := (← get).clearedCache[key]? then
    if k == 0 || coords[k - 1]? == last then
      modify fun s => { s with need := max outer k }
      return r
  modify fun s => { s with need := 0 }
  let r ← clearedStep coords source
  let k := (← get).need
  modify fun s => { s with
    need := max outer k
    clearedCache := s.clearedCache.insert key (k, if k == 0 then none else coords[k - 1]?, r) }
  return r

/-- One step of `clearedCached`, recursing through the cache. It polls at every node, so a long
product or sum stops at `maxHeartbeats`. -/
partial def clearedStep (coords : Array Expr) (source : Expr) : ReifyM Cleared := do
  checkpoint "real formula arithmetic"
  let e := source.consumeMData
  if e.isFVar then
    let some i ← position? coords e | abort (.unsupported source "undeclared real parameter")
    modify fun s => { s with need := max s.need (i + 1) }
    return ⟨e, 1, ← mkAppM ``Denominator.leaf #[e]⟩
  let args := e.getAppArgs
  let op := e.getAppFn.constName?
  if op == some ``HAdd.hAdd || op == some ``HSub.hSub || op == some ``HMul.hMul then
    unless args.size == 6 do abort (.unsupported source "malformed arithmetic application")
    let a ← clearedCached coords args[4]!
    let b ← clearedCached coords args[5]!
    let bound := a.denominator.log2 + b.denominator.log2 + 2
    if op == some ``HMul.hMul then
      chargeNumeral bound "denominator product"
      return ⟨realMul a.numerator b.numerator, a.denominator * b.denominator,
        ← mkAppM ``Denominator.mul #[a.proof, b.proof]⟩
    -- A sum or difference is cleared by the least common multiple of the two
    -- denominators, so that repeatedly adding terms with a common denominator
    -- does not square it.
    charge .coefficientBits bound
    let l := Nat.lcm a.denominator b.denominator
    guardNumeral (l.log2 + 1) "least common multiple of denominators"
    let u := l / a.denominator
    let v := l / b.denominator
    let lhs : Q(ℝ) := realMul a.numerator (realNat u)
    let rhs : Q(ℝ) := realMul b.numerator (realNat v)
    let (num, rule) := if op == some ``HSub.hSub then (q($lhs - $rhs), ``Denominator.sub)
      else (q($lhs + $rhs), ``Denominator.add)
    return ⟨num, l, ← lcmProof rule a.proof b.proof u v l⟩
  if op == some ``Neg.neg then
    unless args.size == 3 do abort (.unsupported source "malformed negation")
    let a ← clearedCached coords args[2]!
    return ⟨realNeg a.numerator, a.denominator, ← mkAppM ``Denominator.neg #[a.proof]⟩
  if op == some ``HPow.hPow then
    unless args.size == 6 do abort (.unsupported source "malformed power")
    unless ← isDefEq (← inferType args[5]!) (mkConst ``Nat) do
      abort (.unsupported source
        "power exponent must have type Nat: a power with a real exponent is unsupported")
    let some k ← getNatValue? args[5]!
      | abort (.unsupported source "power exponent must be a literal natural number")
    let a ← clearedCached coords args[4]!
    let step := s!"denominator power with a {a.denominator.log2 + 1}-bit base and exponent {k}"
    chargeNumeral (if a.denominator ≤ 1 then 1 else (a.denominator.log2 + 1) * k) step
    guardKernelPow a.denominator k step
    let num : Q(ℝ) := a.numerator
    let kQ : Q(ℕ) := toExpr k
    let d := a.denominator ^ k
    return ⟨q($num ^ $kQ), d, ← powProof a.proof kQ a.denominator d⟩
  if op == some ``HDiv.hDiv then
    unless args.size == 6 do abort (.unsupported source "malformed division")
    let a ← clearedCached coords args[4]!
    if ← mentionsCoordinate coords args[5]! then
      abort (.unsupported source "division by a non-constant expression is unsupported")
    -- Validate the divisor's syntax too: a closed non-polynomial expression
    -- is not accepted merely because a simplifier knows its value. This walk
    -- also declines an inner real division by zero at its first node, which
    -- `norm_num` would evaluate to zero. It is cached by source pointer, so a
    -- divisor shared across divisions is walked once.
    let _ ← clearedCached #[] args[5]!
    let (value, b) ← scalar args[5]!
    if value == 0 then abort (.unsupported source "division by zero is unsupported")
    let k := value.num.natAbs
    chargeNumeral (a.denominator.log2 + k.log2 + 2) "denominator of a quotient"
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

/-- The denominator-cleared view of `source` under an arbitrary scope `coords`,
recognizing only polynomial operations and literal scalar casts. Unknown
functions are rejected before ring reflection can hide them as opaque atoms. A nonempty `coords` resets the coordinate
positions to exactly `coords` and empties `State.clearedCache`, so each such call
costs Θ(`coords.size`) before the walk and shares no views with earlier calls;
`reify` uses `clearedCached` instead. The empty scope accepts no variable and
reuses only closed views, so it keeps the state and its cache. -/
def cleared (coords : Array Expr) (source : Expr) : ReifyM Cleared := do
  unless coords.isEmpty do
    let mut positions : Std.HashMap FVarId Nat := {}
    for h : i in [:coords.size] do
      positions := positions.insert coords[i].fvarId! i
    modify fun s => { s with positions, clearedCache := {} }
  clearedCached coords source

end Hex.RealFormula.Reify
