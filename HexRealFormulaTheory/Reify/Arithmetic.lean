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
  /-- The ring-reflection configuration for the batch. The reifier also charges its scalar
  and denominator size checks to `coefficientBits`. -/
  ring : Reflect.Config := {}
  /-- The *uninterruptible-evaluation guard* on the size of the collected formula, each
  biconditional with a quantified operand counted as its expansion (`Tree.nodeCount`).
  See `formulaNodesName`. -/
  formulaNodes : Nat := 20000
  /-- The syntax at which a decline is reported. -/
  reference : Syntax := .missing

/-- The name of the formula-node guard.

Collection charges emitted nodes as it goes, charging a quantifier run after recognizing it
(`visitNodes`). Before assembly and prenex conversion, `checkNodes` checks `Tree.nodeCount`,
which accounts for both copies of each operand of a biconditional with a quantified operand. A
biconditional with two binder-free operands counts as one connective and stays a biconditional
during prenex conversion. The guard bounds this syntax count. Virtual substitution's simplifier
considers expanding a biconditional only when both simplified operands are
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

/-- The size and last local-variable id of a scope. These identify the scope within a
reification that starts at one root and extends scopes with fresh binders. -/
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
  /-- The minimum prefix length required by the current cleared view, zero when it uses no
  coordinate, maintained by `clearedCached`. -/
  need : Nat := 0
  /-- The number of collected formula nodes charged by `visitNodes`. -/
  visited : Nat := 0
  /-- Cached valuation-equality proof terms keyed by the pair `(F, V)`, reused when another
  atom requests the same pair. -/
  coordinates : Std.HashMap (Expr × Expr) Expr := {}
  /-- Cached `append` valuations and the valuation locals registered by `withValuation`,
  keyed by scope. -/
  valuations : Std.HashMap ScopeKey Expr := {}
  /-- The projection of sealed ring atoms into a binder scope, by
  scope, built once and shared by every atom of the scope, together with the
  zero substitution of each sealed atom outside the scope. -/
  projections : Std.HashMap ScopeKey (Expr × Std.HashMap FVarId Expr) := {}
  /-- Cleared views keyed by source pointer, with the required prefix length and that
  prefix's last coordinate. A compatible hit reuses the stored numerator and proof. -/
  clearedCache : Std.HashMap Sym.ExprPtr (Nat × Option Expr × Cleared) := {}

/-- The reifier's monad: `MetaM` with a structured decline (`Error`) and the `State`. -/
abbrev ReifyM := StateRefT State (ExceptT Error MetaM)

/-- Decline with the structured reason `e`. -/
def abort (e : Error) : ReifyM α := throwThe Error e

/-- Record `amount` in the given ring budget dimension, or decline if it exceeds the
configured limit. The recorded usage of a dimension is the maximum successful charge. -/
def charge (dimension : Reflect.BudgetDimension) (amount : Nat) : ReifyM Unit := do
  match (← get).budget.charge dimension amount with
  | .error e => abort (.budget e)
  | .ok b => modify fun s => { s with budget := b }

/-- Decline when the supplied bit bound exceeds the project's conservative
`Reflect.kernelNumeralBits` limit. -/
private def guardNumeral (bits : Nat) (step : String) : ReifyM Unit := do
  if bits > Reflect.kernelNumeralBits then
    abort (.budget {
      dimension := .coefficientBits, limit := Reflect.kernelNumeralBits,
      consumed := (← get).budget.consumed.get .coefficientBits, requested := bits,
      step := s!"{step}: its size bound exceeds {Reflect.kernelNumeralBits} bits, past \
        which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)" })

/-- Charge `amount` coefficient bits. If the ring budget permits that charge, first apply the
conservative kernel numeral-size guard `guardNumeral`. -/
private def chargeNumeral (amount : Nat) (step : String) : ReifyM Unit := do
  if (← get).budget.fits .coefficientBits amount then guardNumeral amount step
  charge .coefficientBits amount

/-- For `base > 1`, decline when the estimated base size in bytes times `k` exceeds `2 ^ 27`,
the default kernel byte limit used by the direct `Nat.pow` size check
(`reports/bench-results/hex-reflect-kernel-limits/`). The kernel also checks that the exponent
fits in an unsigned 32-bit integer. -/
private def guardKernelPow (base k : Nat) (step : String) : ReifyM Unit := do
  let bytes := 8 * (base.log2 / 64 + 1)
  if base > 1 && bytes * k > 2 ^ 27 then
    let s := (← get).budget
    abort (.budget {
      dimension := .coefficientBits, limit := 2 ^ 27 / bytes,
      consumed := s.consumed.get .coefficientBits, requested := k,
      step := s!"{step}: the kernel refuses `Nat.pow` of a base of {bytes} bytes \
        past the exponent {2 ^ 27 / bytes}" })

/-- Decline when the supplied formula-node count exceeds `Config.formulaNodes`. -/
def checkNodes (nodes : Nat) : ReifyM Unit := do
  let limit := (← get).config.formulaNodes
  if nodes > limit then abort (.exceeded formulaNodesName limit 0 nodes)

/-- Charge `nodes` collected formula nodes and decline if the total exceeds
`Config.formulaNodes`. Each charged node contributes at least one to the completed tree's
`Tree.nodeCount`. A quantifier run is charged together after recognition. -/
def visitNodes (nodes : Nat) : ReifyM Unit := do
  let visited := (← get).visited + nodes
  let limit := (← get).config.formulaNodes
  if visited > limit then abort (.exceeded formulaNodesName limit 0 visited)
  modify fun s => { s with visited }

/-- Poll for cancellation and the current Core heartbeat limit at an explicit reification
checkpoint. -/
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

/-- Check the accepted literal arithmetic and cast syntax and compute numerator and
denominator bit bounds before `norm_num`. The accepted grammar is rational arithmetic and
literal casts, not arbitrary closed functions that a simplifier might happen to evaluate. This
walk revisits shared operands and polls on each recursive entry. A power with exponent zero can
reset the size bound, so the bound alone does not limit the work of the walk. -/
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
    -- The nonnegative-exponent syntax takes `norm_num`'s direct `10 ^ k` path.
    unless args[3]!.isConstOf ``Bool.true do
      guardKernelPow 10 k s!"scientific literal with exponent {k}"
    return size
  abort (.unsupported source "expected rational literal arithmetic")

/-- Run `scalarSize`, then use `norm_num` to derive a rational literal and a proof. Normalization
can revisit shared operands, and its work also depends on the sizes of the literals and intermediate
results. An exception caught by `observing?` becomes an unsupported-scalar decline; interrupt and
resource-limit exceptions propagate. On success, charge the larger bit size of the resulting
numerator and denominator. -/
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

/-- Build `Denominator.pow` with a reflexivity proof hinted at `d ^ k = n`, leaving the power
equality to the kernel. For `d = 1`, build `Denominator.pow_unit`, which needs only the
denominator equality `d = 1`. This avoids asking elaborator unification to evaluate the power,
and the unit rule avoids the kernel's 32-bit exponent check for direct `Nat.pow`. -/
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

/-- Check whether `e` mentions a coordinate by searching with `Expr.findExt?`. Prune subtrees
without free variables when the callback sees them, and test a free variable by looking up its
position and checking the corresponding coordinate. -/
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

/-- Get the denominator-cleared view of `source` in `coords`. All coordinates must be placed,
and a state must use scopes that branch from a common root by pushing fresh binders. A
pointer-cache hit is reused when the required prefix is empty or its last coordinate matches at
the recorded position. A miss or incompatible entry runs `clearedStep` and stores the result.
Coefficient-bit charges from the cached computation have already contributed to the recorded
maximum. -/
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

/-- Compute an uncached denominator-cleared view, polling on entry and using `clearedCached`
for recursive clearing. Divisor checks and scalar normalization perform their own walks. -/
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
    -- Validate the divisor through `clearedCached` in the empty scope: a closed non-polynomial
    -- expression is not accepted merely because a simplifier knows its value. A real division
    -- encountered by clearing declines if its normalized divisor is zero, even though
    -- `norm_num` can evaluate division by zero. This call can reuse a cleared view. The
    -- following `scalar` call still normalizes the divisor for this quotient.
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

/-- Clear a supported polynomial expression over `coords`, an array of real local constants,
allowing division by accepted closed rational expressions and casts of closed literal
arithmetic. Unsupported heads are declined before ring reflection. A nonempty scope rebuilds the
position map in expected linear time in `coords.size` and clears the view cache before walking
`source`; `reify` uses `clearedCached` instead. The empty scope keeps the cache and can use
entries whose required prefix is empty. -/
def cleared (coords : Array Expr) (source : Expr) : ReifyM Cleared := do
  unless coords.isEmpty do
    let mut positions : Std.HashMap FVarId Nat := {}
    for h : i in [:coords.size] do
      positions := positions.insert coords[i].fvarId! i
    modify fun s => { s with positions, clearedCache := {} }
  clearedCached coords source

end Hex.RealFormula.Reify
