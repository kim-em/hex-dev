/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRCF.Tactic
public meta import HexRealCoefficients.Reify
public meta import HexRealCoefficients.AlgebraicBounds
public meta import HexRealCoefficients.Relations
public meta import HexRealCoefficients.PolynomialLiteral
public import HexRealCoefficients.Registration
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.NormNum.RealSqrt

public meta section

/-! Finite supplied-bound proof construction. This path uses containment only,
not a partial order as a field instance. It makes no completeness claim. Search
executes caller approximations; checking examines frozen bounds and ordinary
proofs, and does not call approximation or root search. -/

namespace Hex.RCF.RealCoefficients.Finite

open Lean Meta Qq Hex.OrderedFn.Oracle
open Retry (retryTag depthTag taggedWith throwRetry throwDepth depthError limit? namingDepth
  spent recover tagging replayed final)
open Hex.RCF (throwInvariant)

initialize registerTraceClass `Hex.RCF.Finite

/-- A frozen callback result and its checked identity/containment. Replay binds
it to the exact declaration, subject, version and positive request. -/
structure Observation where
  /-- The registered provider declaration that produced the bounds. -/
  declaration : Name
  /-- The registered real subject the provider approximates. -/
  subject : Expr
  /-- The provider's `Registration.version` at the time of the call. -/
  version : Nat
  /-- The positive precision request passed to the provider's approximation. -/
  request : Rat
  /-- The bounds returned by the provider's approximation. -/
  bounds : Bounds
  /-- Proof that the provider's approximation at `request` equals the bounds literal. -/
  identity : Expr
  /-- Proof that the bounds literal contains `subject`. -/
  containment : Expr
  deriving BEq

/-- Frozen rational bounds for a real source term, with a proof that they contain it
and the provider observations frozen for replay. -/
structure Enclosure where
  /-- The real term being enclosed. -/
  source : Expr
  /-- The rational interval enclosing `source`. -/
  bounds : Bounds
  /-- The `Bounds` literal expression denoting `bounds`. -/
  literal : Expr
  /-- Proof of `Contains literal source`. -/
  proof : Expr
  /-- Provider claims frozen for replay, at most one per provider. -/
  observations : Array Observation := #[]
  deriving BEq

/-- A reified source together with frozen enclosures of its coefficients, an optional
witness and its divisors, and proofs that every divisor is nonzero. -/
structure Prepared where
  /-- The reified source sentence. -/
  source : Reify.Source
  /-- The registered providers used by the source, each with its version literal. -/
  registry : Array (Name × Expr)
  /-- The positive precision request used for every provider call. -/
  request : Rat
  /-- One enclosure per source coefficient, in order. -/
  coefficients : Array Enclosure
  /-- Frozen bounds for a default existential witness, matching the recomputed
  named source. Universal and explicit-equality goals use `none`. A hand-built
  default-witness preparation must supply this checked enclosure. -/
  witness : Option Enclosure := none
  /-- The second pass of `handle`: split coordinates, square-root and reciprocal
  real-power enclosures of registered non-algebraic bases and the quadratic
  routing rule. The
  first pass, with this `false`, is the method selection without them. -/
  extended : Bool := false
  /-- Each source divisor paired with a proof that it is nonzero. -/
  guards : Array (Expr × Expr)
  /-- One enclosure per source divisor, in order. Preparation produces enclosures that
  exclude zero; replay checks their containment and verifies nonvanishing from `guards`. -/
  guardBounds : Array Enclosure

/-- The proposed proof is ordinary Lean evidence. All source guard proofs are
checked separately, even if the conclusion's proof does not use them. -/
structure Certificate where
  /-- The prepared source, enclosures and guard proofs. -/
  prepared : Prepared
  /-- Proof of the prenex form of the source formula under its valuation. -/
  proof : Expr

private def ratExpr (q : Rat) : MetaM Expr :=
  mkAppM ``mkRat #[mkIntLit q.num, mkNatLit q.den]

private def boundsExpr (b : Bounds) : MetaM Expr := do
  let lower ← ratExpr b.lower
  let upper ← ratExpr b.upper
  let ordered ← mkDecideProof (← mkAppM ``LE.le #[lower, upper])
  mkAppM ``Bounds.mk #[lower, upper, ordered]

private unsafe def evalBoundsUnsafe (e : Expr) : MetaM Bounds :=
  evalExpr Bounds (mkConst ``Bounds) e

@[implemented_by evalBoundsUnsafe]
private opaque evalBounds (e : Expr) : MetaM Bounds

private unsafe def evalNatUnsafe (e : Expr) : MetaM Nat :=
  evalExpr Nat (mkConst ``Nat) e

@[implemented_by evalNatUnsafe]
private opaque evalNat (e : Expr) : MetaM Nat

/-- Run `action` as a transaction. On success only the metavariable state is rolled
back, so auxiliary declarations remain; on failure or interruption the entire
saved state is restored. -/
private def transaction (action : MetaM α) : MetaM α := do
  let saved ← saveState
  let (result, _) ← tryFinally' action fun result => do
    match result with
    | some _ => modify fun state => { state with
        mctx := saved.meta.mctx, postponed := saved.meta.postponed,
        zetaDeltaFVarIds := saved.meta.zetaDeltaFVarIds }
    | none => saved.restore
  return result

/-- Check and close proof auxiliaries while retaining their transitive ordinary
axiom dependencies. Disable the auxiliary cache: another proof of the same type
must not validate this candidate. With `replay`, a failure of the kernel check fails
only the provider request (`replayed`); a validation failure stands
(`Hex.RCF.invariantTag`), even inside `retryable`. -/
private def ordinary (proof : Expr) (expected : Expr) (replay := false) : MetaM Expr := do
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwInvariant "rcf: unresolved finite evidence"
  unless ← withNewMCtxDepth (isDefEq (← inferType proof) expected) do
    throwInvariant "rcf: finite evidence proves the wrong proposition"
  Hex.RCF.checkAxioms `Hex.RCF.RealCoefficients.Finite proof
  if (← getEnv).hasUnsafe proof then throwInvariant "rcf: unsafe finite evidence"
  let kernel := withOptions (fun opts => debug.skipKernelTC.set (Elab.async.set opts false) false) do
    mkAuxTheorem expected proof (zetaDelta := true) (cache := false)
  if replay then replayed kernel else kernel

/-- Marks a cell failure that no provider request can change. -/
private def repeatedTag : Name := `rcfRepeatedRoot

/-- Marks a remainder-chain work failure, which `buildCore` reports when direct
containment also fails. -/
private def chainWorkTag : Name := `rcfChainWork

/-- The tag of the failure of a quotient whose divisor's bounds contain zero, by which a caller
recognizes it, rather than by its text. -/
private def separationTag : Name := `Hex.RCF.RealCoefficients.Finite.separation

/-- Fail for a quotient whose divisor's bounds contain zero. -/
private def throwSeparation : MetaM α := do
  throw (.error (← getRef)
    (.tagged separationTag m!"rcf: supplied bounds do not separate a divisor from zero"))

/-- Whether `error` is the failure of one provider request, the only errors the
handler retries or falls back on: `retryTag`, the maximum recursion depth (raw or
`depthTag`), a repeated root, a remainder-chain work failure or bounds that do not
separate a divisor from zero (`separationTag`). Every other exception stands. -/
private def retried (error : Exception) : Bool :=
  depthError error ||
    [retryTag, repeatedTag, chainWorkTag, separationTag].any (taggedWith · error)

/-- `failure` with `note` appended, keeping its tag. -/
private def appendNote (failure : Exception) (note : MessageData) : Exception :=
  match failure with
  | .error ref (.tagged tag message) => .error ref (.tagged tag m!"{message}\n{note}")
  | .error ref message => .error ref m!"{message}\n{note}"
  | other => other

/-- `failure` with `note` appended, as a failure caused by the maximum recursion depth
(`depthTag`), unless it already is one. -/
private def deepen (failure : Exception) (note : MessageData) : Exception :=
  match failure with
  | .error ref message =>
    if depthError failure then failure else .error ref (.tagged depthTag m!"{message}\n{note}")
  | other => other

/-- Once the caller's heartbeat counter is spent, by `error` or by a poll, stop with
`failure` and `note`, as exhaustion of that counter. -/
private def stopIfSpent (failure : Exception) (note : MessageData)
    (error : Exception := .error .missing "") : MetaM Unit := do
  unless ← spent error do return
  let .error ref message := failure | throw failure
  throw <| .error ref (.tagged `runtime.maxHeartbeats m!"{message}\n{note}")

/-- Run `action` after `first` failed its request. If `first` reached the maximum
recursion depth and `action` fails its request too, report `first`. -/
private def after (first : Exception) (action : MetaM α) : MetaM α :=
  tryCatchRuntimeEx action fun error => do
    recover error
    if depthError first && retried error then throw first
    throw error

/-- Run a search or proposal step of one provider request whose every ordinary
failure is a failure of that request (`tagging`). A final verdict and a failure
`retried` already recognises propagate unchanged. -/
private def retryable (action : MetaM α) : MetaM α :=
  tagging (fun error => return retried error && !error.isMaxRecDepth) action

/-- `EvalGuard.bits` at the endpoint limit. Endpoints depend on the request, so a
declined enclosure fails only its request. -/
private def endpointGuard (bits : Nat) : MetaM Unit :=
  retryable (EvalGuard.bits bits EvalGuard.maxEndpointBits)

/-- The larger of the two endpoints' combined numerator and denominator bits. Each endpoint
of a product of two enclosures is a product of their endpoints, of at most the sum of
their bits. -/
private def endpointBits (bounds : Bounds) : Nat :=
  let bits (q : Rat) := Nat.log2 q.num.natAbs + 1 + Nat.log2 q.den + 1
  max (bits bounds.lower) (bits bounds.upper)

/-- Decline an interval product or quotient whose endpoints could exceed
`EvalGuard.maxEndpointBits`, before the native rational arithmetic runs. A quotient's
corners are products with the divisor's endpoints inverted, of the same bits. -/
private def guardProduct (x y : Bounds) : MetaM Unit :=
  endpointGuard (endpointBits x + endpointBits y)

/-- The checked enclosure of `source` in `bounds`. `proof` proves containment in
the literal `computed` (by default the quoted bounds); it is transported to the
quoted literal along an identity decided in the kernel. The enclosure is
declined first when its endpoints exceed the endpoint guard. -/
private def checked (source : Expr) (bounds : Bounds) (proof : Expr)
    (observations : Array Observation := #[]) (computed : Option Expr := none) :
    MetaM Enclosure := do
  -- Every enclosure is bounded before a later operation, or the kernel's check of its
  -- endpoint identity, uses it.
  endpointGuard (endpointBits bounds)
  -- Native arithmetic proposes the endpoints; explicit equality reduction
  -- checks them. Do not rely on elaborator definitional equality of fractions.
  -- Their `Decidable` instances are synthesized per request (`retryable`).
  let (literal, identity) ← retryable do
    let literal ← boundsExpr bounds
    return (literal, ← mkDecideProof (← mkAppM ``Eq #[computed.getD literal, literal]))
  let expected ← mkAppM ``Contains #[literal, source]
  let predicate ← withLocalDeclD `bounds (mkConst ``Bounds) fun b => do
    mkLambdaFVars #[b] (← mkAppM ``Contains #[b, source])
  let transported ← mkAppM ``Eq.mp
    #[← mkAppM ``congrArg #[predicate, identity], proof]
  return ⟨source, bounds, literal, ← ordinary transported expected true, observations⟩

/-- Run tactic `code` on `goal` without error recovery and return the goals it
leaves open. A tactic error is thrown, not recovered from. -/
private def runStrict (goal : MVarId) (code : Syntax) : MetaM (List MVarId) := do
  instantiateMVarDeclMVars goal
  let action : Elab.TermElabM (List MVarId) :=
    Elab.Term.withSynthesize do
      Elab.Tactic.run goal <| Elab.Tactic.withoutRecover
        (Elab.Tactic.evalTactic code *> Elab.Tactic.pruneSolvedGoals)
  action.run' {} {}

/-- The exact enclosure of a source with a rational value: `norm_num` computes the
value and proves containment in its singleton bounds, and the enclosure is
checked. An ordinary search failure fails this request; interruption and
exhaustion of the caller's heartbeats propagate. -/
private def rational (source : Expr) : MetaM Enclosure := do
  let source : Q(ℝ) := source
  -- Both searches fail only the request, by a thrown error or by residual goals.
  let ⟨value, _, _, _⟩ ← retryable <|
    Mathlib.Meta.NormNum.deriveRat source (_inst := q(inferInstance))
  let bounds := Bounds.singleton value
  let literal ← boundsExpr bounds
  let expected ← mkAppM ``Contains #[literal, source]
  let goal ← mkFreshExprMVar expected
  let rest ← retryable <| runStrict goal.mvarId!
    (← `(tactic| norm_num [Contains, Bounds.mk, mkRat]))
  unless rest.isEmpty do throwRetry "rcf: could not quote rational containment"
  checked source bounds (← instantiateMVars goal)

/-- Checked enclosures of closed algebraic coefficients, shared by every
provider request, pass and reduced target of one `handle` call. Each is proved
once, at the finest request, outside every attempt's transaction, so its proof
auxiliaries survive the restores of failed attempts. An attempt that meets an
algebraic coefficient without one records it in `pending` and fails; `handle`
then proves the pending enclosures and runs again. If the finest enclosure
fails, each attempt encloses that coefficient at its own request, as without
sharing. -/
private structure Shared where
  /-- Bounds, containment proof, and the type of every constant the proof uses. -/
  enclosures : IO.Ref (ExprMap (Option (Bounds × Expr × Array (Name × Expr))))
  pending : IO.Ref (Array Expr)
  /-- Whether a shared enclosure reached the maximum recursion depth. -/
  depth : IO.Ref Bool

/-- The declarations `proof` uses, with their types. A restore that dropped an
auxiliary can be followed by a different auxiliary under the same name. -/
private def Shared.signature (proof : Expr) : MetaM (Array (Name × Expr)) :=
  proof.getUsedConstants.mapM fun name => return (name, (← getConstInfo name).type)

/-- Whether the optional shared cache has pending enclosure requests, which
`handle` can prove before running again when the outcome permits another
round. -/
private def Shared.deferred (shared : Option Shared) : MetaM Bool := do
  let some shared := shared | return false
  return !(← shared.pending.get).isEmpty

/-- The enclosure cache of one preparation, which fixes the registry and the
request. Entries are keyed by the exact source expression, preserving subject
and embedding identity; the cache never enters a certificate. -/
private structure Cache where
  map : IO.Ref (ExprMap Enclosure)
  /-- Whether the extensions of the second, split pass apply (`Prepared.extended`). -/
  extended : Bool
  /-- The enclosures of `handle`'s algebraic coefficients; `none` encloses in place. -/
  shared : Option Shared := none

/-- Dyadic bounds for `√x` from bounds for `x`, rounded outward to a grid of
width at most `request / 4`, finer when needed to keep a positive lower bound
positive. An endpoint is exact only when its root lies on the grid. -/
private def sqrtBounds (request : Rat) (a : Bounds) : Bounds :=
  -- The least `e` with `2 ^ e ≥ 4 / request`.
  let target := (4 / request).ceil.toNat
  let grid := if 2 ^ target.log2 < target then target.log2 + 1 else target.log2
  -- A positive lower bound `x ≥ 2 ^ (-s)` has `√x ≥ 2 ^ (-(s + 1) / 2)`; a finer
  -- grid keeps it positive.
  let small := if 0 < a.lower then (a.lower.den.log2 + 1) - a.lower.num.natAbs.log2 else 0
  let scale : Nat := 2 ^ max grid (small / 2 + 2)
  let lower : Rat := if a.lower ≤ 0 then 0 else
    (Nat.sqrt (a.lower * (scale * scale : Nat)).floor.toNat : Rat) / scale
  -- `√x = 0` for `x ≤ 0`; a radicand bound at most zero gives exactly zero.
  let n := (a.upper * (scale * scale : Nat)).ceil.toNat
  let root := Nat.sqrt n
  let upper : Rat := (if root * root == n then root else root + 1 : Nat) / scale
  if h : lower ≤ upper then ⟨lower, upper, h⟩ else .singleton upper

/-- The base and exponent of a real power `Real.rpow x y` or `x ^ y` with a real
exponent `y`; `none` for any other term. -/
private def realPowerParts? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Real.rpow 2 then return some (e.getArg! 0, e.getArg! 1)
  if ← RationalRoot.isRealPower e then return some (e.getArg! 4, e.getArg! 5)
  return none

/-- Whether `e` mentions a registered subject outside the exact algebraic syntax,
such as `π`, other than inside the base of a literal zero natural power, which the
exact frontends read as `1` without that base. -/
private def mentionsNonAlgebraic (entries : Array (Name × Expr)) (e : Expr) :
    MetaM Bool := do
  let found ← IO.mkRef false
  discard <| Meta.transform e (pre := fun s => do
    if ← found.get then return .done s
    for (_, subject) in entries do
      if ← Registration.sameSubject s subject then
        unless ← Registration.exactSyntax s do found.set true
        return .done s
    let t := s.consumeMData
    if t.isAppOfArity ``HPow.hPow 6 then
      let exponent := t.getArg! 5
      if (← isNatExponent exponent) && (← natExponent? exponent) == some 0 then
        return .done s
    return .continue)
  found.get

/-- A square root or real power the extended pass encloses as one coordinate: its
base mentions a registered subject, and the root is outside both the
rational-root and the exact algebraic syntax, as for `√π` or `π ^ (1 / 3 : ℝ)`.
For a real power a registered subject outside the exact algebraic syntax must
occur outside the base of a zero natural power (`mentionsNonAlgebraic`), so a
base that is algebraic once that power is read as `1` keeps the algebraic
enclosure.
As for `deferExact`, the goal's syntax decides, so a registered algebraic alias
keeps the exact route. Matching is read-only; the providers used are validated
during preparation. -/
private def rootCoordinate (entries : Array (Name × Expr)) (source : Expr) : MetaM Bool := do
  let e := source.consumeMData
  let base ← if e.isAppOfArity ``Real.sqrt 1 then pure e.appArg! else
    match ← realPowerParts? e with
    | some (base, _) =>
      unless ← mentionsNonAlgebraic entries base do return false
      pure base
    | none => return false
  if ← RationalRoot.hasSyntax source then return false
  if (← Registration.matching entries #[base]).isEmpty then return false
  return !(← Registration.exactSyntax base)

/-- Bounds for `√x` from an enclosure of `x`, rounded outward by `sqrtBounds`. -/
private def sqrtOf (request : Rat) (source : Expr) (inner : Enclosure) : MetaM Enclosure := do
  let bounds := sqrtBounds request inner.bounds
  endpointGuard (endpointBits bounds)
  let literal ← boundsExpr bounds
  let lower ← mkAppM ``Bounds.lower #[literal]
  let upper ← mkAppM ``Bounds.upper #[literal]
  let lowerSide ← mkDecideProof (← mkAppM ``Or
    #[← mkAppM ``LE.le #[lower, ← ratExpr 0],
      ← mkAppM ``LE.le #[← mkAppM ``HMul.hMul #[lower, lower],
        ← mkAppM ``Bounds.lower #[inner.literal]]])
  let upperSide ← mkDecideProof (← mkAppM ``And
    #[← mkAppM ``LE.le #[← ratExpr 0, upper],
      ← mkAppM ``LE.le #[← mkAppM ``Bounds.upper #[inner.literal],
        ← mkAppM ``HMul.hMul #[upper, upper]]])
  checked source bounds
    (← mkAppM ``Contains.sqrt #[inner.proof, literal, lowerSide, upperSide]) inner.observations

/-- An approximation from above of the floor of the `n`-th root of `m`, for `0 < n`:
integer Newton iteration from `2 ^ (⌊log₂ m⌋ / n + 1)`, which exceeds the root and
decreases to its floor. Fuel bounds the iterations, so the result is at least the
floor of the root, and equal to it unless the fuel ran out; `rootBounds` checks
which. -/
private def natRoot (n m : Nat) : Nat :=
  if n ≤ 1 || m ≤ 1 then m else
    go (4 * n + 2 * m.log2 + 8) (2 ^ (m.log2 / n + 1))
where
  go : Nat → Nat → Nat
    | 0, x => x
    | fuel + 1, x =>
      let y := ((n - 1) * x + m / x ^ (n - 1)) / n
      if y < x then go fuel y else x

/-- The binary exponent `e` of the grid `2 ^ (-e)` of `rootBounds`: of width at most
`request / 4`, finer when needed to keep a positive lower bound of `x` positive. -/
private def rootGrid (request : Rat) (n : Nat) (a : Bounds) : Nat :=
  -- The least `e` with `2 ^ e ≥ 4 / request`.
  let target := (4 / request).ceil.toNat
  let grid := if 2 ^ target.log2 < target then target.log2 + 1 else target.log2
  -- A positive lower bound `x ≥ 2 ^ (-s)` has `x ^ (1 / n) ≥ 2 ^ (-s / n)`; a finer
  -- grid keeps it positive.
  let small := if 0 < a.lower then (a.lower.den.log2 + 1) - a.lower.num.natAbs.log2 else 0
  max grid (small / n + 2)

/-- Dyadic bounds for `x ^ (1 / n : ℝ)` from bounds for `x` with a nonnegative lower
bound, rounded outward to the grid of `rootGrid`. -/
private def rootBounds (request : Rat) (n : Nat) (a : Bounds) : Bounds :=
  let scale : Nat := 2 ^ rootGrid request n a
  -- `natRoot` is at least the floor of the root: it is a lower endpoint when its
  -- power is at most the scaled bound, and otherwise `0` is.
  let lower : Rat := if a.lower ≤ 0 then 0 else
    let m := (a.lower * (scale ^ n : Nat)).floor.toNat
    let root := natRoot n m
    (if root ^ n ≤ m then root else 0 : Nat) / scale
  let m := (a.upper * (scale ^ n : Nat)).ceil.toNat
  let root := natRoot n m
  let upper : Rat := (if m ≤ root ^ n then root else root + 1 : Nat) / scale
  if h : lower ≤ upper then ⟨lower, upper, h⟩ else .singleton upper

/-- The degree `n` of a reciprocal root exponent `1 / n`, admitted by
`Coefficients.rootDegree`; any refusal fails the request. -/
private def rootDegree (exponent : Expr) : MetaM Nat := do
  let config : Hex.RealFormula.Reify.Config := {}
  let action := Coefficients.rootDegree (← Reify.lowerSources #[] exponent)
  match ← (action.run {config, budget := .ofBudget config.ring.budget}).run with
  | .ok (degree, _) => return degree
  | .error error => throwRetry m!"rcf: {Hex.RealFormula.Reify.Error.toMessageData error}"

/-- Bounds for the real power `source` of base `x` and exponent `exponent` from an
enclosure of `x`, rounded outward by `rootBounds`. The exponent is proved equal to
`1 / n` by `norm_num`, and the base enclosure must have a nonnegative lower bound
(`Contains.rpow`); otherwise the request fails. -/
private def rootOf (request : Rat) (source exponent : Expr) (inner : Enclosure) :
    MetaM Enclosure := do
  let n ← rootDegree exponent
  unless 0 ≤ inner.bounds.lower do
    throwRetry m!"rcf: the base of a real root has no nonnegative lower bound{indentExpr source}"
  -- The scaled base endpoints, whose roots `rootBounds` computes, are bounded first.
  endpointGuard (endpointBits inner.bounds + n * (rootGrid request n inner.bounds + 1))
  let bounds := rootBounds request n inner.bounds
  endpointGuard (endpointBits bounds)
  let literal ← boundsExpr bounds
  let a : Q(Bounds) := inner.literal
  let b : Q(Bounds) := literal
  let k : Q(ℕ) := mkNatLit n
  let positive ← mkDecideProof q(0 < $k)
  let base ← mkDecideProof q(0 ≤ ($a).lower)
  let lowerSide ← mkDecideProof q(0 ≤ ($b).lower ∧ ($b).lower ^ $k ≤ ($a).lower)
  let upperSide ← mkDecideProof q(0 ≤ ($b).upper ∧ ($a).upper ≤ ($b).upper ^ $k)
  let root ← mkAppM ``Contains.rpow #[inner.proof, positive, literal, base, lowerSide, upperSide]
  -- The source exponent is `1 / n` up to closed rational arithmetic.
  let y : Q(ℝ) := exponent
  let equality ← mkFreshExprMVar q((1 : ℝ) / ($k : ℝ) = $y)
  let rest ← retryable <| runStrict equality.mvarId! (← `(tactic| norm_num))
  unless rest.isEmpty do throwRetry "rcf: failed to prove the root exponent"
  let x : Q(ℝ) := inner.source
  let predicate ← withLocalDeclD `exponent q(ℝ) fun z => do
    let z : Q(ℝ) := z
    mkLambdaFVars #[z] (← mkAppM ``Contains #[b, q($x ^ $z)])
  let proof ← mkAppM ``Eq.mp
    #[← mkAppM ``congrArg #[predicate, ← instantiateMVars equality], root]
  checked source bounds proof inner.observations

/-- Whether `e` is a rational literal of the source: a numeral, a decimal literal, a cast to `ℝ`
of a natural, integer or rational term built from numerals, negation and division, or the
negation of one. Its value is decided exactly, so
a divisor that is a rational literal has its guard decided in the original pass, even when a
provider is registered for it. -/
private partial def rationalLiteral (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?.isSome
  | (``OfScientific.ofScientific, #[_, _, m, _, d]) => m.rawNatLit?.isSome && d.rawNatLit?.isSome
  | (``Nat.cast, #[_, _, a]) | (``Int.cast, #[_, _, a]) | (``Rat.cast, #[_, _, a]) =>
    payload a
  | (``Neg.neg, #[_, _, a]) => rationalLiteral a
  | _ => false
where
  /-- A natural, integer or rational term built from numerals, negation and division. -/
  payload (e : Expr) : Bool :=
    let e := e.consumeMData
    match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?.isSome
    | (``OfScientific.ofScientific, #[_, _, m, _, d]) => m.rawNatLit?.isSome && d.rawNatLit?.isSome
    | (``Neg.neg, #[_, _, a]) => payload a
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) => payload a && payload b
    | _ => false

/-- Whether every ring operation, negation and inversion of the real term `e` is the standard
one, also over a reducible alias of `ℝ`. -/
private def standardArithmetic (e : Expr) : MetaM Bool := do
  let standard ← IO.mkRef true
  discard <| Meta.transform e (pre := fun s => do
    unless ← standard.get do return .done s
    let (op, args) := s.getAppFnArgs
    let canonical? : Option Expr ← match op, args.size with
      | ``HAdd.hAdd, 6 | ``HSub.hSub, 6 | ``HMul.hMul, 6 | ``HDiv.hDiv, 6 =>
        if (← whnfR args[0]!).isConstOf ``Real then do
          let a : Q(ℝ) := args[4]!
          let b : Q(ℝ) := args[5]!
          pure <| some <| if op == ``HAdd.hAdd then q($a + $b)
            else if op == ``HSub.hSub then q($a - $b)
            else if op == ``HMul.hMul then q($a * $b) else q($a / $b)
        else pure none
      | ``Neg.neg, 3 | ``Inv.inv, 3 =>
        if (← whnfR args[0]!).isConstOf ``Real then do
          let a : Q(ℝ) := args[2]!
          pure <| some <| if op == ``Neg.neg then q(-$a) else q($a⁻¹)
        else pure none
      | _, _ => pure none
    if let some canonical := canonical? then
      unless ← withNewMCtxDepth (isDefEq s canonical) do
        standard.set false
        return .done s
    return .continue)
  standard.get

/-- The observations of two subterms, each provider once. A registration fixes
one subject, so at one request any of its claims serves every occurrence,
including a reducibly equal alias; the first is kept. -/
private def union (left right : Array Observation) : Array Observation :=
  right.foldl (init := left) fun acc o =>
    if acc.any (·.declaration == o.declaration) then acc else acc.push o

mutual
/-- `encloseCore`, memoized in the preparation's cache by source expression. -/
private partial def enclose (cache : Cache) (entries : Array (Name × Expr)) (request : Rat)
    (source : Expr) : MetaM Enclosure := do
  if let some evidence := (← cache.map.get)[source]? then return evidence
  let evidence ← encloseCore cache entries request source
  cache.map.modify (·.insert source evidence)
  return evidence

/-- Replace `evidence.observations` by the claims of the providers that
`Registration.used` selects for its source, stopping descent at whole-subject
matches. Each selected subject is enclosed at `request`, with one observation
per provider; the containment proof is unchanged, and registry and enclosure
failures propagate. -/
private partial def observed (cache : Cache) (entries : Array (Name × Expr)) (request : Rat)
    (evidence : Enclosure) : MetaM Enclosure := do
  -- Exact leaf containment does not use a registered subterm's bounds.
  -- Still freeze each matched provider claim for source/registry binding.
  let mut observations := #[]
  for (_, subject) in ← Registration.used entries #[evidence.source] do
    let child ← enclose cache entries request subject
    observations := union observations child.observations
  return {evidence with observations}

/-- A divisor's enclosure. For a rational literal, the exact enclosure, with the claims of
the matching registered providers still frozen: a provider for the whole divisor takes
precedence, and a matched subterm is not searched further (`Registration.used`). Interruptions, heartbeat exhaustion
(`recover`), runtime and invariant errors propagate. Any other failure anywhere in that
attempt, including while collecting provider observations, restores the saved Lean state
(updates to the `IO.Ref` enclosure cache persist) and falls back to the ordinary enclosure,
which other divisors use directly. -/
private partial def literalOrEnclose (cache : Cache) (entries : Array (Name × Expr))
    (request : Rat) (divisor : Expr) : MetaM Enclosure := do
  if rationalLiteral divisor then
    let saved ← saveState
    try
      return ← observed cache entries request (← rational divisor)
    catch ex =>
      recover ex
      if ex.isRuntime || Hex.RCF.invariant ex then throw ex
      saved.restore
  enclose cache entries request divisor

/-- The enclosure of an algebraic coefficient. A shared enclosure is reused only if
every constant in its proof signature still has the recorded type; otherwise it
is an error. A shared-cache miss records the source as pending and fails the
request so that it can be retried. With no shared cache, or after the finest
shared enclosure failed, `AlgebraicBounds.enclose` runs at this request. The
enclosure is checked and the provider observations attached. -/
private partial def algebraic (cache : Cache) (entries : Array (Name × Expr)) (request : Rat)
    (source : Expr) : MetaM Enclosure := do
  -- An enclosure at this request, or its deferral, fails only this request.
  let (bounds, proof) ← match cache.shared with
    | none => retryable (AlgebraicBounds.enclose source request)
    | some shared => match (← shared.enclosures.get)[source]? with
      | some (some (bounds, proof, signature)) =>
        let env ← getEnv
        unless signature.all fun (name, type) =>
            (env.find? name).any (·.type == type) do
          throwError "rcf: a shared algebraic enclosure lost its proof auxiliaries"
        pure (bounds, proof)
      -- The finest enclosure failed: enclose at this request, as before.
      | some none => retryable (AlgebraicBounds.enclose source request)
      | none =>
        shared.pending.modify (·.push source)
        throwRetry "rcf: algebraic enclosure deferred to the shared enclosures"
  observed cache entries request (← checked source bounds proof)

/-- Bounds for `√x` or `x ^ (1 / n : ℝ)` from bounds for `x`, rounded outward by
`sqrtBounds` or `rootBounds`. -/
private partial def root (cache : Cache) (entries : Array (Name × Expr)) (request : Rat)
    (source : Expr) : MetaM Enclosure := do
  let e := source.consumeMData
  if e.isAppOfArity ``Real.sqrt 1 then
    return ← sqrtOf request source (← enclose cache entries request e.appArg!)
  let some (base, exponent) ← realPowerParts? e |
    throwInvariant "rcf: a root coordinate is neither a square root nor a real power"
  -- An algebraic enclosure the shared cache already holds, which `algebraic` reuses,
  -- takes precedence, as before this root enclosure existed.
  if let some shared := cache.shared then
    if let some (some _) := (← shared.enclosures.get)[source]? then
      return ← algebraic cache entries request source
  -- Monotonicity of the root needs a nonnegative base enclosure. After a failure of
  -- this request (`retried`), as before this enclosure existed, the power is enclosed
  -- algebraically, which succeeds when the base is algebraic after source lowering.
  -- Interruptions, heartbeat exhaustion (`recover`), runtime and invariant errors, and
  -- every other failure propagate. On a fallback the Lean state
  -- and the enclosure cache are both restored, so no cached enclosure outlives the
  -- auxiliary declarations of its proof.
  let saved ← saveState
  let map ← cache.map.get
  try
    -- A registered subterm of the exponent is observed too.
    observed cache entries request (← rootOf request source exponent
      (← enclose cache entries request base))
  catch ex =>
    recover ex
    if ex.isRuntime || Hex.RCF.invariant ex || !retried ex then throw ex
    saved.restore
    cache.map.set map
    algebraic cache entries request source

/-- Enclose `source`, using `request` for provider and algebraic enclosures. A
whole-subject provider takes priority; an ordinary failure computing its
approximation or checking its containment fails only this request, and its
version is evaluated afterwards, outside `retryable`. A root outside
rational-root syntax is enclosed algebraically, except for a square root or
reciprocal real power that `rootCoordinate` makes a further coordinate in the
extended pass. For admitted
root syntax, an error from `RationalRoot.parameters?` propagates; for these roots
and real algebraic values, a recognised rational value is enclosed exactly, a
square root of a recognised rational radicand uses that exact radicand, and the
rest are enclosed algebraically. Arithmetic combines operand enclosures under the
endpoint guards, with exact zero for the difference of matching subjects and
square and multiply for powers, which need a literal natural exponent once they
reach that branch. A division whose denominator is enclosed by the singleton
zero is terminal, and one whose denominator interval is not separated from zero
is retryable after the work guard; an inverse is enclosed as `1 / x`.
Expressions that reach the final fallback are enclosed as rationals. -/
private partial def encloseCore (cache : Cache) (entries : Array (Name × Expr)) (request : Rat)
    (source : Expr) : MetaM Enclosure := do
  -- Whole-subject matching precedes arithmetic and rational normalization.
  for (name, subject) in entries do
    if ← Registration.sameSubject source subject then
      let registration := mkConst name
      -- A provider whose approximation or containment fails fails the request,
      -- so a reduced target without its subject is still tried.
      let (bounds, identity, containment) ← retryable do
        let δ ← ratExpr request
        let positive ← mkDecideProof (← mkAppM ``LT.lt #[← ratExpr 0, δ])
        let computation ← mkAppM ``Registration.approximation #[registration, δ]
        -- The provider's approximation runs as written; its bounds are bounded before the
        -- kernel checks their identity.
        let bounds ← evalBounds computation
        endpointGuard (endpointBits bounds)
        let literal ← boundsExpr bounds
        let identity ← mkDecideProof (← mkAppM ``Eq #[computation, literal])
        let identity ← ordinary identity (← mkAppM ``Eq #[computation, literal])
        let containment ← mkAppM ``Registration.containment #[registration, δ, positive]
        let transported ← mkAppM ``Eq.mp
          #[← mkAppM ``congrArg #[← withLocalDeclD `bounds (mkConst ``Bounds) fun b => do
            mkLambdaFVars #[b] (← mkAppM ``Contains #[b, source]), identity], containment]
        return (bounds, identity, ← ordinary transported (← mkAppM ``Contains #[literal, source]))
      let version ← evalNat (← mkAppM ``Registration.version #[registration])
      return ← checked source bounds containment
        #[{ declaration := name, subject := source, version, request, bounds, identity, containment }]
  let e := source.consumeMData
  let (op, args) := e.getAppFnArgs
  let realPower ← RationalRoot.isRealPower e
  if e.isAppOfArity ``RealAlgebraicNumber.toReal 1 ||
      e.isAppOfArity ``Real.sqrt 1 || e.isAppOfArity ``Real.rpow 2 || realPower then
    if (← RationalRoot.isNotation source) || realPower then
      unless ← RationalRoot.hasSyntax source do
        -- `√π` and `π ^ (1 / 3 : ℝ)` have no selected-field presentation: in the
        -- extended pass, enclose them from the base's bounds as one more coordinate.
        if cache.extended && (← rootCoordinate entries source) then
          return ← root cache entries request source
        -- General algebraic bases need checked source authentication before
        -- whole-root rational normalization, even when their value is rational.
        return ← algebraic cache entries request source
      match ← RationalRoot.parameters? source with
      | .error error => throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData error}"
      | .ok _ => pure ()
    if (← (Hex.RCF.Reify.recognizeCoefficient source).run).isOk then
      return ← observed cache entries request (← rational source)
    -- `√q` for a rational `q`: monotonicity from the radicand's exact
    -- enclosure (`Contains.sqrt`), without a selected-field presentation.
    if e.isAppOfArity ``Real.sqrt 1 then
      if (← (Hex.RCF.Reify.recognizeCoefficient e.appArg!).run).isOk then
        -- The exact radicand, even when a provider matches it; its claims are
        -- still frozen as observations.
        return ← observed cache entries request (← sqrtOf request source (← rational e.appArg!))
    return ← algebraic cache entries request source
  if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].contains op && args.size == 6 then
    let left ← enclose cache entries request args[4]!
    -- A divisor that is a rational literal is enclosed exactly, as its guard is decided, even
    -- when a provider is registered for it; the provider's claim is still frozen.
    let right ← if op == ``HDiv.hDiv then literalOrEnclose cache entries request args[5]!
      else enclose cache entries request args[5]!
    if op == ``HSub.hSub then
      if ← Registration.sameSubject left.source right.source then
        let zero ← rational q((0 : ℝ))
        let proof ← mkAppM ``Eq.mp #[← mkAppM ``congrArg
          #[← withLocalDeclD `value q(ℝ) fun x => do
            mkLambdaFVars #[x] (← mkAppM ``Contains #[zero.literal, x]),
            ← mkEqSymm (← mkAppM ``sub_self #[left.source])], zero.proof]
        return ← checked source zero.bounds proof (union left.observations right.observations)
      let operand : Q(ℝ) := right.source
      let negative ← checked q(-$operand) right.bounds.neg
        (← mkAppM ``Contains.neg #[right.proof]) right.observations
        (some (← mkAppM ``Bounds.neg #[right.literal]))
      let x : Q(ℝ) := left.source
      let y : Q(ℝ) := right.source
      let sum ← checked q($x + -$y) (left.bounds.add negative.bounds)
        (← mkAppM ``Contains.add #[left.proof, negative.proof]) #[]
        (some (← mkAppM ``Bounds.add #[left.literal, negative.literal]))
      let equality ← mkAppM ``Eq.symm #[← mkAppM ``sub_eq_add_neg #[x, y]]
      let literal ← boundsExpr (left.bounds.add negative.bounds)
      let predicate ← withLocalDeclD `value q(ℝ) fun value => do
        mkLambdaFVars #[value] (← mkAppM ``Contains #[literal, value])
      let transported ← mkAppM ``Eq.mp
        #[← mkAppM ``congrArg #[predicate, equality], sum.proof]
      return ← checked source (left.bounds.add negative.bounds) transported (union left.observations right.observations)
    if op == ``HAdd.hAdd then
      return ← checked source (left.bounds.add right.bounds)
        (← mkAppM ``Contains.add #[left.proof, right.proof]) (union left.observations right.observations)
        (some (← mkAppM ``Bounds.add #[left.literal, right.literal]))
    if op == ``HMul.hMul then
      guardProduct left.bounds right.bounds
      return ← checked source (left.bounds.mul right.bounds)
        (← mkAppM ``Contains.mul #[left.proof, right.proof]) (union left.observations right.observations)
        (some (← mkAppM ``Bounds.mul #[left.literal, right.literal]))
    -- A divisor enclosed by the singleton `0` is exactly zero, which no finer request
    -- changes: the guard fails before the quotient's work guard and its retryable diagnostic.
    if right.bounds.lower == 0 && right.bounds.upper == 0 then
      throwError Hex.RCF.Reify.zeroDivisor
    guardProduct left.bounds right.bounds
    let some bounds := left.bounds.div? right.bounds | throwSeparation
    let divided ← mkAppM ``Contains.div
      #[left.proof, right.proof, ← mkDecideProof
        (← mkAppM ``Eq #[← mkAppM ``Bounds.div? #[left.literal, right.literal],
          ← mkAppM ``Option.some #[← boundsExpr bounds]])]
    return ← checked source bounds (← mkAppM ``And.left #[divided]) (union left.observations right.observations)
  if op == ``Neg.neg && args.size == 3 then
    let child ← enclose cache entries request args[2]!
    return ← checked source child.bounds.neg (← mkAppM ``Contains.neg #[child.proof]) child.observations
      (some (← mkAppM ``Bounds.neg #[child.literal]))
  if op == ``Inv.inv && args.size == 3 then
    let x : Q(ℝ) := args[2]!
    let quotient ← enclose cache entries request q((1 : ℝ) / $x)
    let predicate ← withLocalDeclD `value q(ℝ) fun value => do
      mkLambdaFVars #[value] (← mkAppM ``Contains #[quotient.literal, value])
    let proof ← mkAppM ``Eq.mp #[← mkAppM ``congrArg
      #[predicate, ← mkAppM ``one_div #[x]], quotient.proof]
    return ← checked source quotient.bounds proof quotient.observations
  if op == ``HPow.hPow && args.size == 6 then
    unless ← isNatExponent args[5]! do
      throwError "rcf: supplied bounds support natural coefficient powers"
    let some exponent ← natExponent? args[5]! |
      throwError "rcf: supplied bounds support natural coefficient powers"
    let base ← enclose cache entries request args[4]!
    let mul (x y : Enclosure) : MetaM Enclosure := do
      guardProduct x.bounds y.bounds
      let a : Q(ℝ) := x.source
      let b : Q(ℝ) := y.source
      checked q($a * $b) (x.bounds.mul y.bounds)
        (← mkAppM ``Contains.mul #[x.proof, y.proof]) base.observations
        (some (← mkAppM ``Bounds.mul #[x.literal, y.literal]))
    -- Square and multiply over the binary digits after the leading one.
    let digits := Id.run do
      let mut digits := #[]
      let mut m := exponent
      while 1 < m do
        digits := digits.push (m % 2 == 1)
        m := m / 2
      return digits.reverse
    let mut result ← if exponent = 0 then
        pure { (← rational q((1 : ℝ))) with observations := base.observations }
      else pure base
    for digit in digits do
      result ← mul result result
      if digit then result ← mul result base
    let equality ← mkFreshExprMVar (← mkAppM ``Eq #[result.source, source])
    let rest ← retryable <| runStrict equality.mvarId! (← `(tactic| ring))
    unless rest.isEmpty do throwRetry "rcf: failed to reconstruct coefficient power"
    let predicate ← withLocalDeclD `value q(ℝ) fun x => do
      mkLambdaFVars #[x] (← mkAppM ``Contains #[result.literal, x])
    let proof ← mkAppM ``Eq.mp #[← mkAppM ``congrArg
      #[predicate, ← instantiateMVars equality], result.proof]
    return ← checked source result.bounds proof result.observations
  observed cache entries request (← rational source)
end

/-- Prefer the witness fixed by an equality in an existential conjunction.
Coefficient traversal order need not put that value first. -/
private partial def equalityWitness? (expression : Expr) : Option Expr := do
  let expression := expression.consumeMData
  if expression.isAppOfArity ``And 2 then
    let args := expression.getAppArgs
    return ← equalityWitness? args[0]! <|> equalityWitness? args[1]!
  unless expression.isAppOfArity ``Eq 3 do none
  let args := expression.getAppArgs
  for (candidate, value) in [(args[1]!.consumeMData,args[2]!),
      (args[2]!.consumeMData,args[1]!)] do
    if candidate == .bvar 0 && !value.hasLooseBVars && !value.hasMVar then
      return value
  none

/-- The body of a direct `Exists` application whose predicate is a lambda, with the
witness as loose bound variable zero, after removing outer metadata; `none` for
any other form. -/
private def existentialBody? (expression : Expr) : Option Expr := do
  let expression := expression.consumeMData
  unless expression.isAppOfArity ``Exists 2 do none
  let .lam _ _ body _ := expression.getAppArgs[1]!.consumeMData | none
  return body

/-- Recognize an equation requiring root construction before either solver
runs. Definitional identities at the designated witness retain direct bounds.
This is syntax/identity recognition, not a failed proof search. -/
private partial def needsRoot (statement witness : Expr) : MetaM Bool := do
  let statement := statement.consumeMData
  if statement.isAppOfArity ``And 2 || statement.isAppOfArity ``Or 2 ||
      statement.isAppOfArity ``Iff 2 then
    return (← needsRoot statement.getAppArgs[0]! witness) ||
      (← needsRoot statement.getAppArgs[1]! witness)
  if statement.isAppOfArity ``Not 1 then return ← needsRoot statement.appArg! witness
  -- An implication is a nondependent binder; its body sees the witness at
  -- de Bruijn index 1, so lower it back to index 0.
  if let .forallE _ premise conclusion _ := statement then
    if !conclusion.hasLooseBVar 0 then
      return (← needsRoot premise witness) ||
        (← needsRoot (conclusion.lowerLooseBVars 1 1) witness)
  unless statement.isAppOfArity ``Eq 3 && statement.hasLooseBVars do return false
  let arguments := statement.getAppArgs
  return !(← withNewMCtxDepth <| withTransparency .reducible <|
    isDefEq (arguments[1]!.instantiate1 witness) (arguments[2]!.instantiate1 witness))

/-- Recognize a conjunct strict inequality whose sides are definitionally equal
at the designated witness, such as `x ^ 2 < π ^ 2` at `x = π`. Bounds enclose
the two sides independently and cannot see the tie; the witness is refuted. -/
private partial def strictTie (statement witness : Expr) : MetaM Bool := do
  let statement := statement.consumeMData
  if statement.isAppOfArity ``And 2 then
    return (← strictTie statement.getAppArgs[0]! witness) ||
      (← strictTie statement.getAppArgs[1]! witness)
  unless (statement.isAppOfArity ``LT.lt 4 || statement.isAppOfArity ``GT.gt 4) &&
      statement.hasLooseBVars do return false
  let arguments := statement.getAppArgs
  withNewMCtxDepth <| withTransparency .reducible <|
    isDefEq (arguments[2]!.instantiate1 witness) (arguments[3]!.instantiate1 witness)

/-- Maximum degree of the selected coordinate over equation atoms. Negated
equations are disequations after normalization and still name roots. -/
private def equationDegree (i : Fin n) : Hex.RealFormula.QF n → Nat
  | .atom a => if a.cmp == .eq || a.cmp == .ne then a.p.degreeOf i else 0
  | .tt | .ff => 0
  | .not p => equationDegree i p
  | .and p q | .or p q | .iff p q => max (equationDegree i p) (equationDegree i q)

/-- For an existential without an equality witness, the first named or registered
subject in its coefficients in source order, keeping a quotient or inverse
whole when it contains one. `none` when no candidate is found, the existential
body is unavailable, or an equality already supplies the witness. -/
private def witnessSource? (source : Reify.Source) (entries : Array (Name × Expr)) :
    MetaM (Option Expr) := do
  let some statement := existentialBody? source.original | return none
  if (equalityWitness? statement).isSome then return none
  Reify.firstNamed? (entries.map Prod.snd) source.coefficients

/-- Freeze supplied bounds and discharge every source guard before proof search.
An exact zero is invalid; a nonseparating bound is unresolved. -/
private def prepareCore (target : Expr) (request : Rat := 1 / 16)
    (source? : Option Reify.Source := none) (extended : Bool := false)
    (shared : Option Shared := none) : MetaM Prepared := do
  unless 0 < request do throwError "rcf: bound request must be positive"
  let candidates ← Registration.candidates
  let source ← match source? with
    | some source => pure source
    | none => match ← Reify.prepare target {} (candidates.map Prod.snd) with
      | .ok source => pure source
      | .error error => throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData error}"
  let entries ← Registration.used candidates (source.coefficients ++ source.divisors)
  let cache : Cache := { map := ← IO.mkRef {}, extended, shared }
  let mut guards := #[]
  let mut guardBounds := #[]
  -- A rational literal's guard is decided exactly, even when a provider is registered for the
  -- literal; the provider's claim is still frozen as an observation. Every divisor is
  -- enclosed before any is reported, so the verdict does not depend on their order.
  let mut enclosures : Array (Except Exception Enclosure) := #[]
  for divisor in source.divisors do
    -- A failure is held and rethrown below unless a divisor is zero, the first that no
    -- request retries before the first retryable one; a deferral is rethrown too, after
    -- the later divisors have recorded theirs. So is the
    -- maximum recursion depth, which fails only this request. Interruptions and exhaustion
    -- of the caller's heartbeat counter propagate at once (`recover`).
    enclosures := enclosures.push <| ← tryCatchRuntimeEx
        (.ok <$> literalOrEnclose cache entries request divisor)
      fun ex => do recover ex; pure (.error ex)
  if enclosures.any fun | .ok e => e.bounds.lower == 0 && e.bounds.upper == 0 | _ => false then
    throwError Hex.RCF.Reify.zeroDivisor
  -- A divisor whose enclosure fails or contains zero may still be exactly zero, as a ring
  -- identity in its atoms or through an exact algebraic value (`π - (π + 1) + 1`), which no
  -- finer request separates. The collector reads arithmetic as standard, so the divisor's
  -- instances are checked first.
  if enclosures.any fun | .ok e => !e.bounds.separated | .error _ => true then
    if ← source.divisors.anyM fun d => do
        unless ← standardArithmetic d do return false
        Relations.zero? entries #[d] #[[([1], 1)]] (formal := true) then
      throwError Hex.RCF.Reify.zeroDivisor
  -- A failure that no request retries is reported before a retryable one, a deferral
  -- included, whatever the divisors' order.
  if let some (.error ex) := enclosures.find? fun | .error ex => !retried ex | .ok _ => false then
    throw ex
  for divisor in source.divisors, enclosure in enclosures do
    let evidence ← match enclosure with
      | .ok evidence => pure evidence
      | .error ex => throw ex
    unless evidence.bounds.separated do
      throwRetry "rcf: original closed divisor remains unresolved in supplied bounds"
    let separated ← retryable <| mkDecideProof (← mkAppM ``Eq
      #[← mkAppM ``Bounds.separated #[evidence.literal], mkConst ``Bool.true])
    let nonzero ← mkAppM ``Contains.ne_zero #[evidence.proof, separated]
    guardBounds := guardBounds.push evidence
    guards := guards.push (divisor, ← ordinary nonzero (← mkAppM ``Ne #[divisor, q((0 : ℝ))]) true)
  let coefficients ← source.coefficients.mapM (enclose cache entries request)
  let witness ← match ← witnessSource? source entries with
    | some value => some <$> enclose cache entries request value
    | none => pure none
  let registry ← entries.mapM fun (name, _) => do
    return (name, mkNatLit (← evalNat (← mkAppM ``Registration.version #[mkConst name])))
  return { source, registry, request, coefficients, witness, guards, guardBounds, extended }

/-- Prepare transactionally, preserving caller metavariables on success and
restoring the complete saved state on every failure or interruption. -/
def prepare (target : Expr) (request : Rat := 1 / 16) : MetaM Prepared :=
  transaction (prepareCore target request)

/-- Introduce universal binders, split conjunctions, and prove an existential at its
equality witness when there is one, otherwise at `witness`. Each remaining goal
is normalized with `norm_num only [mkRat, div_eq_mul_inv]` and any goal still
open is passed to `nlinarith`; a failed search fails the request. -/
private partial def prove (target : Expr) (witness : Expr) : MetaM Expr := do
  let target := target.consumeMData
  let goal ← mkFreshExprMVar target
  if target.isForall then
    let (_, body) ← goal.mvarId!.intro1
    let proof ← body.withContext <| prove (← body.getType) witness
    body.assign proof
  else if target.isAppOfArity ``And 2 then
    let args := target.getAppArgs
    goal.mvarId!.assign (← mkAppM ``And.intro #[← prove args[0]! witness, ← prove args[1]! witness])
  else if target.isAppOfArity ``Exists 2 then
    let body := target.getAppArgs[1]!
    let selected := match body.consumeMData with
      | .lam _ _ statement _ => equalityWitness? statement
      | _ => none
    let witness := selected.getD witness
    let proof ← prove (mkApp body witness).headBeta witness
    goal.mvarId!.assign (← mkAppOptM ``Exists.intro
      #[some (← inferType witness), some body, some witness, some proof])
  else
    -- Keep polynomial containment facts polynomial: unrestricted simp can
    -- replace a squared lower bound by an absolute-value inequality.
    let normalized ← retryable <| runStrict goal.mvarId!
      (← `(tactic| norm_num only [mkRat, div_eq_mul_inv] at *))
    for subgoal in normalized do
      -- A failed search is a diagnostic of this method, not a linarith trace; the
      -- maximum recursion depth keeps its own.
      let rest ← tryCatchRuntimeEx (runStrict subgoal (← `(tactic| nlinarith))) fun error => do
        recover error
        if (← limit? error) == some depthTag then
          throwDepth (← namingDepth error.toMessageData)
        throwRetry "rcf: supplied bounds did not establish the goal"
      unless rest.isEmpty do throwRetry "rcf: supplied bounds did not establish the goal"
  return ← instantiateMVars goal

/-- The largest estimated work (`PolynomialBuild.chainWork`) of one pseudo-division of a
signed remainder chain. Chains over coefficient variables are built without content
removal, so their coefficients can grow exponentially along the chain. The limit gives
an early, named failure; `chainTick` stops a long division on heartbeats. On the measured
chains a division estimated at `4.5 * 10 ^ 9` took 0.8 s, and one at `1.2 * 10 ^ 9`
took 0.17 s. -/
def maxChainWork : Nat := 10000000000

/-- Poll heartbeats and cancellation, then refuse a pseudo-division whose estimated work
exceeds `maxChainWork`, by name. -/
def chainGuard {n : Nat} (prev cur : DensePoly (PolynomialBounds.Poly n)) : MetaM Unit := do
  Core.checkSystem "rcf remainder chain"
  let work := PolynomialBuild.chainWork prev cur
  if work > maxChainWork then
    throw <| .error (← getRef) (.tagged chainWorkTag
      m!"rcf: remainder-chain work {work} of one pseudo-division exceeds the limit \
        {maxChainWork}")

/-- Poll heartbeats and cancellation between two coefficient products of a
pseudo-division, so that `maxHeartbeats` and cancellation stop a long division. -/
def chainTick : MetaM Unit :=
  Core.checkSystem "rcf pseudo-division"

/-- Whether the radical of the non-linear atoms' product has a repeated root at
the source valuation, shown by the signed remainder chain of the radical and its
derivative: every element up to some `Cⱼ₋₁` of positive degree has a leading
coefficient with a nonzero sign in `bounds`, and every coefficient of `Cⱼ` is
exactly zero (`Relations.zero?`). The pseudo-remainder multipliers are powers
of those leading coefficients, so at the valuation `Cⱼ₋₁` is the gcd of the
radical and its derivative. Replay requires a nonzero leading coefficient on
every element of the radical's squarefree chain, so neither the whole-product
cells nor the linear-atom split, whose other atoms have the same radical, can be
certified at any provider request, singleton bounds included. -/
private def repeatedRoot {n : Nat} (bounds : Fin n → Bounds)
    (formula : Hex.RealFormula.QF (n + 1)) (coordinates : Array Expr) : MetaM Bool := do
  let (linear, _) := LinearAtoms.classify formula
  let polys := formula.polys.filter fun p => (LinearAtoms.find linear p).isNone
  let product := RepresentationCarrier.product (polys.map PolynomialBuild.query)
  let some radical := PolynomialRadical.build () product | return false
  let sign := fun q => (PolynomialBounds.sign? bounds q).getD 0
  let signM := fun q => return ((← PolynomialBounds.sign?M chainTick bounds q).getD 0)
  let chain := (← PolynomialBuild.chainM chainGuard chainTick signM radical.core 1).chain
  let resolved := fun (p : DensePoly (PolynomialBounds.Poly n)) =>
    sign p.leadingCoeff != 0
  let some j := chain.findIdx? (!resolved ·) | return false
  let some previous := chain[j - 1]? | return false
  let some element := chain[j]? | return false
  if j < 2 || previous.natDegree == 0 then return false
  -- A coefficient with a resolved nonzero sign is not zero; one with a
  -- resolved zero sign is.
  if element.coeffs.any (sign · != 0) then return false
  let unresolved := element.coeffs.filter fun q => (PolynomialBounds.sign? bounds q).isNone
  Relations.zero? (← Registration.candidates) coordinates <| unresolved.map fun q =>
    q.toList.map fun (m, c) => (m.toList, c)

/-- Assemble complete real-cell evidence after source, provider and original
divisor preparation. A frozen replay proof supplies the shared source formula.
A failed construction or verdict replay fails only the request (`retryTag`). -/
private def buildPolynomial (prepared : Prepared)
    (formula : Hex.RealFormula.QF (prepared.source.coefficients.size + 1))
    (quantifier : Hex.RealFormula.Quantifier)
    (depthKeys : Option (IO.Ref (Array (Nat × Expr))) := none) : MetaM Certificate := do
  let n := prepared.source.coefficients.size
  if size : prepared.coefficients.size = n then
    let bounds : Fin n → Bounds := fun i => prepared.coefficients[i.val]'(by omega) |>.bounds
    let fallback ← mkAppM ``Bounds.singleton #[← ratExpr 0]
    let boundsExpr ← FieldLiteral.finiteExpr (mkConst ``Bounds)
      (prepared.coefficients.map (·.literal)) fallback
    let sourceExpr ← whnf prepared.source.formula
    unless sourceExpr.isAppOfArity ``Hex.RealFormula.Prenex.quant 3 do
      throwError "rcf: polynomial source is not a quantified shared formula"
    let matrix ← whnf sourceExpr.getAppArgs[2]!
    unless matrix.isAppOfArity ``Hex.RealFormula.Prenex.matrix 2 do
      throwError "rcf: polynomial source has no shared matrix"
    let formulaExpr := matrix.getAppArgs[1]!
    let containmentType ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit n)) fun i => do
      mkForallFVars #[i] (← mkAppM ``Contains
        #[mkApp boundsExpr i, mkApp prepared.source.valuation i])
    let contained ← FieldLiteral.proveFinCases containmentType (prepared.coefficients.map (·.proof))
    let depth := FieldLiteral.rcf.algebraic.directDepth.get (← getOptions)
    -- Exact linear atoms beside the other atoms' cells; the whole product only
    -- when no split is found or `checkLinear` declines it. A false verdict is
    -- reported by `checkLinear` once checked; every other failure propagates.
    if let some split ← LinearAtoms.buildM chainGuard bounds formula depth chainTick then
      if let some proof ← PolynomialLiteral.checkLinear bounds formula quantifier split
          boundsExpr prepared.source.valuation contained formulaExpr then
        return ⟨prepared, proof⟩
    let data ← match ← PolynomialBuild.buildResultM chainGuard bounds formula depth
        (tick := chainTick) with
      | .ok data => pure data
      | .error error =>
        let message := match error with
          | .radical => "rcf: proposed polynomial radical failed replay"
          | .query => "rcf: polynomial query production remains unresolved"
          -- Proposal search reads an unresolved enclosure sign as zero, so search
          -- limits and coarse bounds both end here: an unresolved search.
          | .isolation => "rcf: polynomial root isolation remains unresolved with the current search limits and coefficient bounds"
          | .signs => "rcf: polynomial coefficient signs remain unresolved in supplied bounds"
          | .replay => "rcf: polynomial cell certificate failed replay"
        -- The message is unchanged; the tag tells `handle` to stop refining.
        if ← repeatedRoot bounds formula prepared.source.coefficients then
          throw <| .error (← getRef) (.tagged repeatedTag message)
        throwRetry message
    let proof ← PolynomialLiteral.check bounds formula quantifier data boundsExpr
      prepared.source.valuation contained formulaExpr depthKeys
    return ⟨prepared, proof⟩
  else throwError "rcf: prepared coefficient count differs from the source"

/-- Three-valued truth of one atom from a fixed enclosure of its value. -/
private def atomTruth (value : Bounds) : Hex.RealFormula.Cmp → Option Bool
  | .eq => value.exactSign?.map (· == 0)
  | .ne => value.exactSign?.map (· != 0)
  | .lt => if value.upper < 0 then some true else if 0 ≤ value.lower then some false else none
  | .le => if value.upper ≤ 0 then some true else if 0 < value.lower then some false else none
  | .gt => if 0 < value.lower then some true else if value.upper ≤ 0 then some false else none
  | .ge => if 0 ≤ value.lower then some true else if value.upper < 0 then some false else none

/-- Kleene evaluation of the matrix from atom enclosures. -/
private def formulaTruth {n : Nat} (atom : Hex.RealFormula.Atom n → Option Bool) :
    Hex.RealFormula.QF n → Option Bool
  | .atom a => atom a
  | .tt => some true
  | .ff => some false
  | .not p => (formulaTruth atom p).map (!·)
  | .and p q => match formulaTruth atom p, formulaTruth atom q with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or p q => match formulaTruth atom p, formulaTruth atom q with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .iff p q => match formulaTruth atom p, formulaTruth atom q with
    | some a, some b => some ((!a || b) && (!b || a))
    | _, _ => none

/-- Registered bounds of the source coefficients, when they align. -/
private def coefficientBounds (prepared : Prepared) :
    Option (Fin prepared.source.coefficients.size → Bounds) :=
  if size : prepared.coefficients.size = prepared.source.coefficients.size then
    some fun i => prepared.coefficients[i.val]'(by omega) |>.bounds
  else none

/-- Whether a failed cell construction at the bounds of `prepared` ends its pass
(`repeatedRoot`). -/
def repeated (prepared : Prepared) : MetaM Bool := do
  let some bounds := coefficientBounds prepared | return false
  let sourceFormula ← FieldRuntime.evalFormula prepared.source.coefficients.size
    prepared.source.formula
  let .quant _ (.matrix formula) := sourceFormula | return false
  repeatedRoot bounds formula prepared.source.coefficients

/-- Whether the registered bounds refute the matrix at the designated witness.
Enclosures are sound, so a refuted witness cannot be proved by direct bounds;
an undecided one may still be. A witness that is itself a source coefficient
is substituted exactly, so `x - c` at `x = c` is zero rather than an enclosure
of width twice `c`'s. -/
private def witnessFails (prepared : Prepared)
    (formula : Hex.RealFormula.QF (prepared.source.coefficients.size + 1)) : Bool := Id.run do
  let n := prepared.source.coefficients.size
  let some bounds := coefficientBounds prepared | return false
  let some witness := prepared.witness | return false
  let index := (List.finRange n).find? fun i =>
    (prepared.coefficients[i.val]?.map (·.source)) == some witness.source
  let value := fun (atom : Hex.RealFormula.Poly (n + 1)) =>
    match index with
    | some i =>
      let σ : Fin (n + 1) → Fin (n + 1) := fun j => if j = Fin.last n then i.castSucc else j
      PolynomialBounds.enclose bounds
        ((PolynomialBuild.query (MvPoly.rename Hex.Mono.lex σ atom)).coeff 0)
    | none =>
      (PolynomialBuild.query atom).coeffs.foldr
        (fun c acc => (PolynomialBounds.enclose bounds c).add (witness.bounds.mul acc))
        (Bounds.singleton 0)
  return formulaTruth (fun a => atomTruth (value a.p) a.cmp) formula == some false

/-- A quadratic atom with a rational leading coefficient, a constant term in
the coordinates and a formally zero discriminant touches the axis at a double
root, as in
`x ^ 2 - 2 * π * x + π ^ 2` once `π` is one coordinate. Bounds cannot certify
the tangency; exact cells can. -/
private def tangent {n : Nat} (formula : Hex.RealFormula.QF (n + 1)) : Bool :=
  formula.polys.any fun atom =>
    let q := PolynomialBuild.query atom
    q.natDegree == 2 && q.coeff 1 * q.coeff 1 - 4 * q.coeff 0 * q.coeff 2 == 0 &&
      -- A rational tangent such as `x ^ 2`, or an explicit square with a
      -- coordinate leading coefficient such as `(x * c) ^ 2`, is a square
      -- that direct bounds prove.
      (q.coeff 2).totalDegree == 0 && (q.coeff 0).totalDegree != 0

/-- The universal quadratics the extended pass sends to cells: a tangent, or a
normalized matrix with exactly one atom occurrence, under any Boolean
connectives and constants, quadratic with a coefficient in the coordinates, as
in `x ^ 2 - π * x + 3`. Direct containment proves such an atom only when
`norm_num` and `nlinarith` do. With several atom occurrences this is true only through
`tangent`. -/
private def cellQuadratic {n : Nat} (formula : Hex.RealFormula.QF (n + 1)) : Bool :=
  tangent formula || match formula.polys with
    | [atom] =>
      let q := PolynomialBuild.query atom
      q.natDegree == 2 && q.coeffs.any fun c => c.totalDegree != 0
    | _ => false

/-- A universal statement whose body is a disjunction, such as
`∀ x, x ^ 2 - π > 0 ∨ x < 2 ∨ x = 1 / 7`, with linear atoms beside other atoms.
Direct containment has no disjunction case, so it cannot prove one; the
linear-atom split can. -/
private def disjunctive {n : Nat} (original : Expr)
    (formula : Hex.RealFormula.QF (n + 1)) : Bool :=
  let body := match original.consumeMData with
    | .forallE _ _ body _ => body.consumeMData
    | other => other
  let linear := (LinearAtoms.classify formula).1
  body.isAppOfArity ``Or 2 && !linear.isEmpty &&
    !(LinearAtoms.symbolic linear formula).polys.isEmpty

/-- Select proof construction before search. The direct containment path uses
ordinary nonlinear arithmetic; the cell path checks a complete finite proposal. -/
private def buildCore (prepared : Prepared) (skipCells : Bool := false)
    (cellsFailed : Option (IO.Ref Bool) := none)
    (depthKeys : Option (IO.Ref (Array (Nat × Expr))) := none) : MetaM Certificate := do
  let sourceFormula ← FieldRuntime.evalFormula prepared.source.coefficients.size prepared.source.formula
  let .quant quantifier (.matrix formula) := sourceFormula |
    throwError "rcf: expected one real quantifier over a matrix"
  let degree := formula.degree (Fin.last prepared.source.coefficients.size)
  let statement := existentialBody? prepared.source.original
  let explicitWitness := (statement.bind equalityWitness?).isSome
  let rootEquation ← match statement, prepared.witness with
    | some body, some witness => needsRoot body witness.source
    | some _, none => pure (!explicitWitness)
    | _, _ => pure false
  let tie ← match statement, prepared.witness with
    | some body, some witness => strictTie body witness.source
    | _, _ => pure false
  -- Choose before either proof search starts. Retain quadratic default-witness
  -- bounds, including identities such as x² = c² at x = c.
  -- Only a nonlinear equation names a root the designated witness may miss;
  -- a linear equation beside a quadratic inequality keeps direct bounds.
  let equations := equationDegree (Fin.last prepared.source.coefficients.size) formula
  -- Inequalities do not name roots, but the designated witness must still
  -- satisfy them: if the bounds or a strict tie refute the matrix there,
  -- use cells.
  let cells := !explicitWitness && (2 < degree ||
    (quantifier == .existsReal && 1 < equations && rootEquation) ||
    (quantifier == .existsReal && 1 < degree && (tie || witnessFails prepared formula)))
  if cells then
    return ← buildPolynomial prepared formula quantifier depthKeys
  -- Cells first for an extended-pass quadratic, and for a universal disjunction with
  -- linear atoms and no retained caller hypothesis, as below; only a failure of the
  -- request (`retried`), the maximum recursion depth and a repeated root included, is
  -- returned for a fallback to direct containment. An interruption, heartbeat
  -- exhaustion, a final verdict and a failed validation or invariant stand.
  let cellsFirst : MetaM (Except Exception Certificate) := do
    let saved ← saveState
    tryCatchRuntimeEx (Except.ok <$> buildPolynomial prepared formula quantifier depthKeys)
      fun error => do
        if ← final error then throw error
        recover error
        -- Only a failure of the request falls back; an invariant or validation
        -- failure stands.
        unless retried error do throw error
        saved.restore
        pure (Except.error error)
  -- A quadratic's cells fail, for instance, when monomial-wise interval evaluation of
  -- a sign key such as `16 c ^ 2 - (224/5) c + 784/25` (that is, `16 (c - 7/5) ^ 2`)
  -- over the bounds of `c` contains zero: with a fixed-width registration finer
  -- requests leave the provider's interval, and so this dependency, in place; direct
  -- containment needs only the bounds of `c`. A successful
  -- quadratic certificate is returned before direct containment is set up. A failure
  -- of the cells fails the request, recorded in `cellsFailed`, so the next request
  -- tries them again; direct containment runs once, after the last request or after a
  -- repeated root, which ends the requests (`skipCells`, see `handleCore`).
  let quadratic := !explicitWitness && prepared.extended && quantifier == .forallReal &&
    cellQuadratic formula
  if quadratic && !skipCells then
    match ← cellsFirst with
    | .ok certificate => return certificate
    | .error error =>
      if let some failed := cellsFailed then failed.set true
      throw error
  -- Preserve only source variables and the hypotheses used by its checked
  -- alias equivalence. Unrelated caller hypotheses cannot settle the search.
  let roots := #[prepared.source.original, prepared.source.proof,
    prepared.source.formula, prepared.source.valuation]
  let used ← (roots.foldl (fun used e => Lean.collectFVars used e) {}).addDependencies
  -- Without retained hypotheses the bound facts are consistent, so direct
  -- containment can prove a disjunction only if `norm_num` removes it.
  let mut failure : Option Exception := none
  if !quadratic then
    let assumes ← used.fvarIds.anyM fun fvarId => do isProp (← fvarId.getType)
    if quantifier == .forallReal && !assumes && disjunctive prepared.source.original formula then
      match ← cellsFirst with
      | .ok certificate => return certificate
      | .error error => failure := some error
  -- If direct containment then fails its request too without reaching the maximum
  -- recursion depth, a remainder-chain work failure of the disjunction's cells is
  -- reported; see the final match.
  let mut guarded : Option Exception := none
  let mut exhausted : Option Exception := none
  if let some error := failure then
    if depthError error then exhausted := some error
    if taggedWith chainWorkTag error then guarded := some error
  -- Its searches fail only the request (`prove`); an invariant failure stands.
  let contain : MetaM Certificate := do
    let vars := (← getLCtx).getFVarIds.map mkFVar
    let (lctx, instances, _) ← removeUnused vars used
    withLCtx lctx instances do
      let extra := prepared.witness.toArray.filter fun witness =>
        !prepared.coefficients.contains witness
      let enclosures := prepared.coefficients ++ extra
      let facts ← enclosures.flatMapM fun e => do
        return #[← mkAppM ``And.left #[e.proof], ← mkAppM ``And.right #[e.proof]]
      let witness := prepared.witness.map (·.source) |>.getD q((0 : ℝ))
      -- Prove the statement with `sources` replaced by variables, then apply the
      -- proof to the sources and their bound facts.
      let close (sources : Array Expr) : MetaM Expr := do
        let types ← sources.mapM inferType
        withLocalDeclsDND (types.mapIdx fun j t => (Name.mkSimple s!"coefficient{j}", t))
          fun values => do
            let abstract := fun (e : Expr) => if sources.isEmpty then e else
              e.replace fun s => (sources.idxOf? s).map (values[·]!)
            let target := abstract prepared.source.original
            let witness := abstract witness
            let factTypes ← facts.mapM fun f => return abstract (← inferType f)
            -- Replacement also reaches dependent arguments, which can leave an
            -- ill-typed statement; it fails here, inside the attempt. A well-typed
            -- one gives back the original syntax when the sources are applied.
            unless sources.isEmpty do
              retryable do for e in factTypes ++ #[target, witness] do Meta.check e
            withLocalDeclsDND (factTypes.mapIdx fun i t => (Name.mkSimple s!"bound{i}", t))
              fun parameters => do
                let proof ← prove target witness
                return mkAppN (← mkLambdaFVars (values ++ parameters) proof) (sources ++ facts)
      -- `ring` inside `nlinarith` normalises a coefficient source as a tree, so a
      -- source with shared subterms costs its unshared size. Try the statement
      -- over coefficient variables first; their bounds are the only facts the
      -- search receives. Relations between coefficients, such as `π` and `π ^ 2`,
      -- are visible only in the original statement, which is tried next, as
      -- before, after a failure of the request in the first attempt, the maximum
      -- recursion depth included. Both attempts share the caller's heartbeat budget.
      let sources := enclosures.foldl (init := #[]) fun acc e =>
        if acc.contains e.source then acc else acc.push e.source
      let saved ← saveState
      let direct : MetaM Expr := if sources.isEmpty then close #[] else
        tryCatchRuntimeEx (close sources) fun error => do
          recover error
          unless retried error do throw error
          saved.restore
          trace[Hex.RCF.Finite] "direct bounds over coefficient variables failed; retrying the original statement"
          after error (close #[])
      return ⟨prepared, ← mkAppM ``Iff.mpr #[prepared.source.proof, ← direct]⟩
  -- A saved cell failure (`guarded`) is reported if direct containment fails the
  -- request, from its setup on; the maximum recursion depth of direct containment and
  -- an error that stands are reported themselves. When there is no guarded failure,
  -- after the maximum recursion depth in construction or verdict replay, the first is
  -- reported if direct containment fails its request (`after`).
  match guarded, exhausted with
  | some guard, _ => tryCatchRuntimeEx contain fun error => do
      recover error
      if depthError error || !retried error then throw error
      throw guard
  | none, some first => after first contain
  | none, none => contain

/-- Construct a finite proof transactionally from checked preparation data. With
`skipCells`, an extended-pass universal quadratic skips its cells for direct
containment; a failure of its cells sets `cellsFailed`. `depthKeys` holds the keys
of the polynomial certificates whose replay reached the maximum recursion depth
(`PolynomialLiteral.check`). -/
def build (prepared : Prepared) (skipCells : Bool := false)
    (cellsFailed : Option (IO.Ref Bool) := none)
    (depthKeys : Option (IO.Ref (Array (Nat × Expr))) := none) : MetaM Certificate :=
  transaction (buildCore prepared skipCells cellsFailed depthKeys)

/-- Whether the extended pass of `handle` could build a different certificate
from the same coordinates: a universal quadratic the routing rule sends to cells,
or a square root or real power that `enclose` would treat as one coordinate. Like
`enclose`, the scan stops at whole registered subjects and at other roots. -/
private def extensible (entries : Array (Name × Expr)) (source : Reify.Source) :
    MetaM Bool := do
  let sourceFormula ← FieldRuntime.evalFormula source.coefficients.size source.formula
  if let .quant .forallReal (.matrix formula) := sourceFormula then
    -- Above degree two cells are selected anyway.
    if formula.degree (Fin.last source.coefficients.size) ≤ 2 && cellQuadratic formula then
      return true
  (source.coefficients ++ source.divisors).anyM fun coefficient => do
    let found ← IO.mkRef false
    discard <| Meta.transform coefficient (pre := fun e => do
      if ← found.get then return .done e
      for (_, subject) in entries do
        if ← Registration.sameSubject e subject then return .done e
      if ← rootCoordinate entries e then
        found.set true
        return .done e
      -- Other roots and real powers are leaves of `enclose`.
      if e.isAppOfArity ``RealAlgebraicNumber.toReal 1 || e.isAppOfArity ``Real.sqrt 1 ||
          e.isAppOfArity ``Real.rpow 2 || (← RationalRoot.isRealPower e) then
        return .done e
      return .continue)
    found.get

/-- Check `evidence` against the registry and the request. Its literal must agree
definitionally with its bounds, and it must have exactly one observation per
matched provider, at this request, with the registered subject and current
version. Each provider's approximation equality and containment proof is
checked, and so is the containment proof of the enclosure itself. -/
private def checkEnclosure (entries : Array (Name × Expr)) (request : Rat)
    (evidence : Enclosure) : MetaM Unit := do
  let literal ← boundsExpr evidence.bounds
  unless ← withNewMCtxDepth (isDefEq evidence.literal literal) do
    throwError "rcf: enclosure has a different bounds literal"
  let expected ← Registration.used entries #[evidence.source]
  let observed := evidence.observations.map (·.declaration) |>.qsort Name.lt |>.eraseReps
  unless expected.map Prod.fst == observed do
    throwError "rcf: enclosure omits or transplants provider observations"
  unless evidence.observations.size == observed.size do
    throwError "rcf: enclosure repeats a provider observation"
  for observation in evidence.observations do
    unless observation.request == request do
      throwError "rcf: enclosure has a different provider precision request"
    let some (_, subject) := entries.find? (fun entry => entry.1 == observation.declaration) |
      throwError "rcf: enclosure uses an unregistered provider"
    unless ← Registration.sameSubject subject observation.subject do
      throwError "rcf: enclosure has a different provider subject"
    let registration := mkConst observation.declaration
    unless ← withNewMCtxDepth <| withTransparency .default <|
        isDefEq (mkNatLit observation.version)
          (← mkAppM ``Registration.version #[registration]) do
      throwError "rcf: enclosure has a stale provider version"
    let literal ← boundsExpr observation.bounds
    let computation ← mkAppM ``Registration.approximation #[registration, ← ratExpr request]
    let _ ← ordinary observation.identity (← mkAppM ``Eq #[computation, literal]) true
    let _ ← ordinary observation.containment
      (← mkAppM ``Contains #[literal, observation.subject]) true
  let _ ← ordinary evidence.proof (← mkAppM ``Contains #[literal, evidence.source]) true

/-- Check exact source/registry/guard bindings and every proof. The divisor
inventory is recovered from the original sentence by source preflight. Frozen
enclosure proofs suffice: replay does not evaluate any approximation procedure.
A binding or validation failure stands; a failed kernel check of a proof fails
only the request (`ordinary`). -/
private def checkCore (source : Reify.Source) (certificate : Certificate)
    (request : Rat) : MetaM Expr := do
  let prepared := certificate.prepared
  unless prepared.request == request && 0 < request do
    throwError "rcf: finite certificate has a different precision request"
  unless source.original == prepared.source.original && source.formula == prepared.source.formula &&
      source.valuation == prepared.source.valuation && source.coefficients == prepared.source.coefficients &&
      source.divisors == prepared.source.divisors do
    throwError "rcf: finite certificate has a different source binding"
  let candidates ← Registration.candidates
  -- Recover the divisor inventory from the original sentence rather than
  -- trusting the one the source records. The scan's cache follows expression
  -- sharing, so compare the inventories as sets of divisor expressions.
  match ← Reify.guards source.original {} (candidates.map Prod.snd) with
  | .error error => throwError "rcf: {Hex.RealFormula.Reify.Error.toMessageData error}"
  | .ok original =>
    unless original.all source.divisors.contains && source.divisors.all original.contains do
      throwError "rcf: finite certificate source differs from the original divisor inventory"
  let entries ← Registration.used candidates (source.coefficients ++ source.divisors)
  unless entries.map Prod.fst == prepared.registry.map Prod.fst do
    throwError "rcf: finite certificate has a stale registry"
  for (name, version) in prepared.registry do
    unless ← withNewMCtxDepth <| withTransparency .default <|
        isDefEq version (← mkAppM ``Registration.version #[mkConst name]) do
      throwError "rcf: finite certificate has a stale provider version"
  unless prepared.coefficients.size == source.coefficients.size && prepared.guards.size == source.divisors.size && prepared.guardBounds.size == source.divisors.size do
    throwError "rcf: finite certificate omits source evidence"
  let witness ← witnessSource? source entries
  unless witness == prepared.witness.map (·.source) do
    throwError "rcf: finite certificate has a different witness subject"
  for (coefficient, evidence) in source.coefficients.zip prepared.coefficients do
    unless evidence.source == coefficient do
      throwError "rcf: finite certificate swaps coefficient subjects"
    checkEnclosure entries request evidence
  if let some evidence := prepared.witness then
    -- Identical coefficient evidence has just been checked. A different frozen
    -- claim for the same source must still be checked independently.
    unless prepared.coefficients.contains evidence do checkEnclosure entries request evidence
  for (expected, (divisor, proof)) in source.divisors.zip prepared.guards do
    unless divisor == expected do throwError "rcf: finite certificate swaps divisor subjects"
    let _ ← ordinary proof (← mkAppM ``Ne #[divisor, q((0 : ℝ))]) true
  for (divisor, evidence) in source.divisors.zip prepared.guardBounds do
    unless divisor == evidence.source do throwError "rcf: finite certificate swaps guard enclosures"
    checkEnclosure entries request evidence
  let schema ← mkAppM ``Hex.RealFormula.Prenex.toProp #[source.formula, source.valuation]
  let proof ← ordinary certificate.proof schema true
  ordinary (← mkAppM ``Iff.mp #[source.proof, proof]) source.original true

/-- Replay frozen evidence with the expected source and precision request.
Approximation search is not repeated. Failure restores all caller state. -/
def check (source : Reify.Source) (certificate : Certificate)
    (request : Rat := 1 / 16) : MetaM Expr := transaction (checkCore source certificate request)

/-- Provider requests tried in order by the tactic, each the square of the
previous one. -/
def requests : Array Rat := #[1 / 2 ^ 4, 1 / 2 ^ 8, 1 / 2 ^ 16, 1 / 2 ^ 32, 1 / 2 ^ 64]

/-- Every bound a preparation froze, in a fixed order. -/
private def frozenBounds (prepared : Prepared) : Array Bounds :=
  prepared.coefficients.map (·.bounds) ++ (prepared.witness.map (·.bounds)).toArray ++
    prepared.guardBounds.map (·.bounds)

/-- Whether `e` is rational syntax for the shared polynomial reifier. -/
private def rationalSyntax (e : Expr) : MetaM Bool := do
  try pure (← (Hex.RCF.Reify.recognizeCoefficient e).run).isOk
  catch error =>
    recover error
    pure false

/-- Whether `e` divides by, or inverts, something other than a rational
literal, including the real-algebraic carrier divisions that source admission
inventories (`Conversion.divisor?`). Such a subterm keeps its original divisor
guard. -/
private def hasDivisor (e : Expr) : MetaM Bool := do
  let candidates ← Registration.candidates
  -- Only a rational literal, whose guard the original pass decides exactly and which is no
  -- registered subject, may lose its division in a rewrite.
  let exempt (divisor : Expr) : MetaM Bool := do
    unless rationalLiteral divisor do return false
    if ← candidates.anyM fun (_, subject) => Registration.sameSubject divisor subject then
      return false
    match ← (Hex.RCF.Reify.recognizeCoefficient divisor).run with
    | .ok value => return value != 0
    | .error _ => return false
  let found ← IO.mkRef false
  discard <| Meta.transform e (pre := fun s => do
    if ← found.get then return .done s
    if (← Conversion.divisor? s).isSome then
      found.set true
      return .done s
    let divisor? := if s.isAppOfArity ``HDiv.hDiv 6 || s.isAppOfArity ``Div.div 4 ||
        s.isAppOfArity ``Inv.inv 3 then some s.appArg! else none
    if let some divisor := divisor? then
      unless ← exempt divisor do
        found.set true
        return .done s
    return .continue)
  found.get

/-- Select closed algebraic subterms without registered subjects whose minimal
polynomial is linear, replacing each selected occurrence by a metadata marker
recorded with its rational literal and a proof of equality. Only the outermost
such subterm is taken. The search stops at whole registered subjects, descends
through ring operations, through subterms containing registered subjects and
into numerators, and stops at any other leaf. A subterm with an original divisor
is never selected, so every divisor keeps its guard. `memo` caches each probe. -/
private partial def selectRational (entries : Array (Name × Expr)) (key : Name)
    (memo : IO.Ref (ExprMap (Option (Expr × Expr))))
    (holes : IO.Ref (Array (Expr × Expr × Expr × Expr))) (target : Expr) : MetaM Expr :=
  Meta.transform target (skipConstInApp := true) (pre := fun e => do
    -- A whole registered subject is a leaf; its interior is not a coefficient.
    for (_, subject) in entries do
      if ← Registration.sameSubject e subject then return .done e
    if e.isAppOfArity ``HDiv.hDiv 6 then
      let numerator ← selectRational entries key memo holes e.appFn!.appArg!
      return .done (mkApp2 e.appFn!.appFn! numerator e.appArg!)
    if e.isAppOfArity ``Inv.inv 3 then return .done e
    if e.hasLooseBVars || e.hasFVar || e.hasMVar then return .continue
    unless (← whnfR (← inferType e)).isConstOf ``Real do return .continue
    if ← rationalSyntax e then return .done e
    unless (← Registration.matching entries #[e]).isEmpty do return .continue
    let probe ← match (← memo.get)[e]? with
      | some probe => pure probe
      | none =>
          let probe ← if ← hasDivisor e then pure none else AlgebraicBounds.rational? e
          memo.modify (·.insert e probe)
          pure probe
    if let some (value, proof) := probe then
      -- A metadata marker survives binder abstraction unchanged, unlike a
      -- metavariable created under the binder.
      let index := (← holes.get).size
      let hole := mkMData (KVMap.empty.insert key (.ofNat index)) (mkConst ``Real.pi)
      holes.modify (·.push (hole, e, value, proof))
      return .done hole
    let (op, args) := e.getAppFnArgs
    if ([``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].contains op && args.size == 6) ||
        (op == ``Neg.neg && args.size == 3) ||
        (op == ``HPow.hPow && args.size == 6 && !(← RationalRoot.isRealPower e)) then
      return .continue
    return .done e)

/-- Replace exactly the occurrences `selectRational` selects by their rational
values: the minimal polynomial is linear, so the reduction is exact and needs no
coordinate. Returns the reduced target and a map from its proofs back to proofs
of `target`, by one congruence over all selected occurrences. -/
private def reduceRational (entries : Array (Name × Expr)) (target : Expr) :
    MetaM (Expr × (Expr → MetaM Expr)) := do
  let memo ← IO.mkRef {}
  let holes ← IO.mkRef #[]
  -- A key fresh for this call cannot collide with metadata already in `target`.
  let key ← mkFreshUserName `rcfHole
  let body ← selectRational entries key memo holes target
  let holes ← holes.get
  if holes.isEmpty then return (target, pure)
  withLocalDeclsDND (holes.map fun _ => (`value, mkConst ``Real)) fun values => do
    let body := body.replace fun s => match s with
      | .mdata data _ => (data.find key).bind fun
          | .ofNat i => values[i]?
          | _ => none
      | _ => none
    let motive ← mkLambdaFVars values body
    -- An occurrence in a dependent position would give an ill-typed motive.
    unless ← isTypeCorrect motive do return (target, pure)
    -- The congruence's left endpoint must be exactly the original target.
    unless (mkAppN motive (holes.map (·.2.1))).headBeta == target do
      return (target, pure)
    -- `equality : motive e₁ … eₖ = motive q₁ … qₖ`, i.e. `target = reduced`.
    let mut equality ← mkEqRefl motive
    for (_, _, _, proof) in holes do
      equality ← mkCongr equality proof
    let reduced := (mkAppN motive (holes.map (·.2.2.1))).headBeta
    return (reduced, fun proof => mkAppM ``Eq.mpr #[equality, proof])

/-- Heads of real syntax that an exact route interprets: the operations, roots,
powers, literals and casts of the closed coefficient grammar (`scalar`,
HexRealCoefficients/Reify.lean:185-327, which subsumes
`RationalRoot.rationalSyntaxStep`, HexRealCoefficients/RationalRoot.lean:102-124),
the real-valued operations the rational frontend bounds (`closedBits`,
HexRCF/Reify.lean:315-414), and the casts `norm_num` evaluates for it
(`Mathlib.Tactic.NormNum`). A closed real term with one of these heads is never
named as an unregistered constant. The list only selects the diagnostic of a
final decline, so an omission changes a message, never what is provable.
`Real.pi` and `Real.exp 1` are subjects, not operations: only a registration
encloses them. -/
private def interpreted : List Name :=
  [``Hex.RealAlgebraicNumber.toReal, ``Real.sqrt, ``Real.rpow, ``HAdd.hAdd, ``HSub.hSub,
    ``HMul.hMul, ``HDiv.hDiv, ``Neg.neg, ``Inv.inv, ``HPow.hPow, ``Max.max, ``Min.min,
    `abs, ``OfNat.ofNat, ``OfScientific.ofScientific, ``Nat.cast, ``Int.cast, ``Rat.cast,
    ``NNRat.cast, ``NatCast.natCast, ``IntCast.intCast, ``RatCast.ratCast,
    ``NNRatCast.nnratCast]

/-- The rejection of a goal over an unregistered closed constant. -/
private def unregistered (e : Expr) : Hex.RCF.HandlerResult :=
  .failed m!"rcf: unregistered constant {e}; register it with @[rcf_constant]"

/-- The first closed term of type ℝ in `e`, reached through interpreted
operations, whose head is a constant outside `interpreted` and which matches no
registered subject. The walk is depth-first and left to right, a binder's
proposition before its body, through explicit arguments only. It skips proofs,
types and sorts, but not propositions; in ℝ it descends only beneath an
interpreted head, and stops at any other open term, such as a variable or
`Real.cos (x + Real.log 2)`. A term with loose bound variables or metavariables
is skipped before inference. -/
private partial def firstUnregistered (entries : Array (Name × Expr)) (e : Expr) :
    MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.hasLooseBVars || e.hasMVar then return none
  let type ← inferType e
  -- A proof, or a type or sort that is not a proposition.
  if ← isProp type then return none
  let sort ← whnfD type
  if sort.isSort && !sort.isProp then return none
  match e with
  | .forallE name domain body info | .lam name domain body info =>
    if ← isProp domain then
      if let some found ← firstUnregistered entries domain then return some found
    withLocalDecl name info domain fun x => firstUnregistered entries (body.instantiate1 x)
  | .letE _ _ value body _ => firstUnregistered entries (body.instantiate1 value)
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if ← isDefEq type (mkConst ``Real) then
      if ← entries.anyM (fun (_, subject) => Registration.sameSubject e subject) then
        return none
      let some head := fn.constName? | return none
      unless interpreted.contains head do
        if e.hasFVar then return none
        return some e
    let infos := (← getFunInfoNArgs fn args.size).paramInfo
    for i in [:args.size] do
      -- An argument past the known binders is skipped.
      unless infos[i]?.any (·.isExplicit) do continue
      if let some found ← firstUnregistered entries args[i]! then return some found
    return none

/-- Enclosure-based proof for one target. `exhausted` is set exactly when the
thrown exception ends the passes on failed provider requests (`retried`: an
unresolved sign or guard, a failed proof search, construction or replay): every
request failed, a repeated root stopped a pass after its request, or an attempt
met a deferred shared enclosure, which `handle` proves before running again. A
registration, validation, elaboration or other error outside those steps
propagates, so it is never mistaken for that failure. -/
private def handleCore (exhausted : IO.Ref Bool) (shared : Option Shared) :
    Hex.RCF.Handler := fun target => do
  let entries ← Registration.candidates
  let source ← match ← Reify.prepare target {} (entries.map Prod.snd) with
    | .ok source => pure source
    | .error (.unsupported _ _) => return .declined
    | .error error => return .failed (Hex.RealFormula.Reify.Error.toMessageData error)
  let mut status : Bool × Option Expr := (false, none)
  for coefficient in source.coefficients ++ source.divisors do
    let (_, next) ← (Meta.transformWithCache (m := StateRefT (Bool × Option Expr) MetaM)
      coefficient {} (pre := fun e => do
        for (_, subject) in entries do
          if ← Registration.sameSubject e subject then
            modify fun (_, missing) => (true, missing)
            return .done e
        if e.isConstOf ``Real.pi || e.isAppOfArity ``Real.exp 1 then
          modify fun (used, _) => (used, some e)
          return .done e
        return .continue) (skipInstances := true)).run status
    status := next
  if let some missing := status.2 then return unregistered missing
  unless status.1 do return .declined
  -- Refine the provider request until the proof settles. Each certificate
  -- binds the request it was built at, and is checked at that request. Each
  -- attempt is one transaction, so a failed attempt leaves no auxiliaries.
  let depth ← IO.mkRef false
  let refine (source : Reify.Source) (extended := false) :
      MetaM (Except Exception Expr) := do
    let tried ← IO.mkRef (none : Option (Array Bounds))
    -- A polynomial certificate whose replay reached the maximum recursion depth is not
    -- replayed again at a finer request; that request fails at once, as at the depth.
    let depthKeys ← IO.mkRef (#[] : Array (Nat × Expr))
    let mut failure : Option Exception := none
    -- The finest request at which an extended-pass quadratic's cells failed, with
    -- the cells' failure.
    let mut finest : Option (Rat × Exception) := none
    for request in requests do
      let cellsFailed ← IO.mkRef false
      let attempt : MetaM (Option Expr) := transaction do
        let prepared ← prepareCore target request (some source) extended shared
        let bounds := frozenBounds prepared
        -- A provider may return the same bounds for a finer request; the
        -- certificate would not change, so skip it but keep refining.
        if (← tried.get) == some bounds then return none
        tried.set (some bounds)
        let certificate ← build prepared (cellsFailed := some cellsFailed)
          (depthKeys := some depthKeys)
        return some (← check prepared.source certificate prepared.request)
      let saved ← saveState
      let outcome ← tryCatchRuntimeEx (Except.ok <$> attempt) fun error => do
        -- A replayed false verdict or a zero divisor is final.
        if ← final error then throw error
        recover error
        pure (.error error)
      match outcome with
      | .ok (some proof) => return .ok proof
      | .ok none => saved.restore
      | .error error =>
        -- Only the failure of this request is retried; any other exception stands, even
        -- while an enclosure is deferred.
        unless retried error do throw error
        -- `handle` reruns once the deferred enclosures are proved.
        if ← Shared.deferred shared then
          failure := some error
          break
        -- A raw depth error becomes an ordinary one, so the passes and reduced
        -- targets after it still run.
        failure := some <| match error with
          | .error ref message => if error.isMaxRecDepth then .error ref (.tagged depthTag message)
            else error
          | other => other
        if depthError error then depth.set true
        if ← cellsFailed.get then finest := (request, ·) <$> failure
        -- A repeated root of the cell radical fails at every request.
        if taggedWith repeatedTag error then break
    -- Direct containment once, at the finest request whose cells failed, the request
    -- of a repeated root included. If it fails its request too, the cells' failure is
    -- reported, or the maximum recursion depth that direct containment reached.
    -- `handle` reruns once the deferred enclosures are proved.
    if ← Shared.deferred shared then finest := none
    if let some (request, cellsFailure) := finest then
      let attempt : MetaM Expr := transaction do
        let prepared ← prepareCore target request (some source) extended shared
        let certificate ← build prepared (skipCells := true)
        check prepared.source certificate prepared.request
      let outcome ← tryCatchRuntimeEx (Except.ok <$> attempt) fun error => do
        if ← final error then throw error
        recover error
        pure (.error error)
      match outcome with
      | .ok proof => return .ok proof
      | .error error =>
        unless retried error do throw error
        failure := some cellsFailure
        if depthError error then
          depth.set true
          failure := some <| match error with
            | .error ref message =>
              if error.isMaxRecDepth then .error ref (.tagged depthTag message) else error
            | other => other
    return .error (failure.getD (.error .missing m!"rcf: no provider request was attempted"))
  -- Maximal coordinates first, so every goal they prove keeps its proof. Only
  -- then split shared registered subjects, which exposes exact identities such
  -- as `(2 * π) ^ 2 = 4 * π ^ 2` but loses the bounds of the whole subterms.
  let firstError ← match ← refine source with
    | .ok proof => return .proved proof
    | .error error => pure error
  -- The reported failure names the maximum recursion depth if it stopped a request
  -- of either pass.
  let report : MetaM Exception := do
    if (← depth.get) && !depthError firstError then
      return deepen firstError "rcf: a provider request reached the maximum recursion depth"
    return firstError
  if ← Shared.deferred shared then
    exhausted.set true
    throw (← report)
  -- The extended pass: shared subjects split, square roots and reciprocal real powers
  -- of registered non-algebraic bases enclosed, and universal quadratics sent to cells.
  let split ← match ← Reify.prepare target {} (entries.map Prod.snd) (split := true) with
    | .ok split => pure split
    | .error _ => pure source
  unless split.coefficients != source.coefficients do
    -- The maximum recursion depth in this check, Lean's or the kernel's (`limit?`), ends
    -- the passes with the maximal coordinates' failure, noting the limit.
    let extendable ← tryCatchRuntimeEx (extensible entries split) fun error => do
      recover error
      unless (← limit? error) == some depthTag do throw error
      exhausted.set true
      let failure ← report
      let note := m!"rcf: the extended-pass check reached the maximum recursion depth"
      throw <| if depthError failure then appendNote failure note else deepen failure note
    unless extendable do
      exhausted.set true
      throw (← report)
  match ← refine split (extended := true) with
  | .ok proof => return .proved proof
  -- Report the maximal coordinates' failure, then the extended pass's when it differs.
  | .error extendedError =>
    exhausted.set true
    let failure ← report
    let message ← extendedError.toMessageData.toString
    if message == (← firstError.toMessageData.toString) then throw failure
    throw <| appendNote failure m!"rcf: the extended pass failed: {extendedError.toMessageData}"

/-- Solve a reduced target without recursing into this handler: by the
enclosure-based proof, or, when the reduction removed every registered
subject, by the rational solver and then the exact algebraic frontends. `last` marks
the last reduced target, and `decorate` adds the notes of earlier steps to the failure
that then propagates. -/
private def solveReduced (shared : Shared) (target : Expr) (last : Bool)
    (decorate : Exception → MetaM Exception) : MetaM (Option Expr) := do
  match ← handleCore (← IO.mkRef false) shared target with
  | .proved proof => return some proof
  | .failed _ => return none
  | .declined =>
    let saved ← saveState
    -- An exact solver's ordinary failure or `.failed` result on a reduced target is
    -- discarded while a later solver or reduced target, or a deferred round, can
    -- still run; on the last solver of the last reduced target, with nothing
    -- deferred, it propagates. An
    -- interruption, heartbeat exhaustion, the maximum recursion depth (`depthTag`),
    -- a final verdict and a failed invariant always propagate.
    let exact (escape : Bool) (action : MetaM Hex.RCF.HandlerResult) :
        MetaM Hex.RCF.HandlerResult :=
      tryCatchRuntimeEx action fun error => do
        recover error
        if Hex.RCF.invariant error || (← final error) then throw error
        if (← limit? error) == some depthTag then
          throwDepth (← namingDepth error.toMessageData)
        if escape then throw (← decorate error)
        pure .declined
    let rational := return .proved (← Hex.RCF.proveRationalGoal target)
    let solvers := #[rational, CommonTactic.handle target, Tactic.handle target]
    for h : i in [0:solvers.size] do
      let escape := last && i + 1 == solvers.size && (← shared.pending.get).isEmpty
      match ← exact escape solvers[i] with
      | .proved proof => return some proof
      | .failed message =>
        -- Its expressions render in the solver's context, before any restore.
        if escape then throw (← decorate (.error (← getRef) (← addMessageContext message)))
        else saved.restore
      | .declined => saved.restore
    return none

/-- One round of `handle` over the shared algebraic enclosures. -/
private def run (shared : Shared) : Hex.RCF.Handler := fun target => do
  let saved ← saveState
  -- Only the failure of every provider request is retried; a decline, a
  -- `.failed` result such as a source-admission error, a final verdict and any
  -- other exception stand.
  let exhausted ← IO.mkRef false
  let failure ← try
      return ← handleCore exhausted shared target
    catch error =>
      recover error
      unless ← exhausted.get do throw error
      pure error
  saved.restore
  -- `handle` reruns once the deferred enclosures are proved.
  if ← Shared.deferred shared then throw failure
  let rational : MetaM (Option Expr) := do
    let (reduced, back) ← reduceRational (← Registration.candidates) target
    if reduced == target then return none
    match ← handleCore (← IO.mkRef false) shared reduced with
    | .proved proof => return some (← back proof)
    | _ => return none
  let depth ← IO.mkRef false
  -- The first collection bound that declined a comparison, named in the reported failure.
  let declined ← IO.mkRef (none : Option Relations.Limit)
  let rewriteNote : MetaM (Option MessageData) := do
    return (← declined.get).map fun l => m!"the coefficient rewrite was declined: {l.describe}"
  -- A failure reported in place of the original names the maximum recursion depth
  -- wherever an earlier step reached it, and the collection bound that declined a
  -- comparison.
  let decorate (error : Exception) : MetaM Exception := do
    let .error ref message := error | return error
    let mut message := message
    if depthError failure then
      message := m!"{message}\nrcf: a provider request reached the maximum recursion depth"
    if ← depth.get then
      message := m!"{message}\nrcf: a reduced-target retry reached the maximum recursion depth"
    if ← shared.depth.get then
      message := m!"{message}\nrcf: a shared algebraic enclosure reached the maximum recursion depth"
    if let some note ← rewriteNote then
      message := m!"{message}\n{note}"
    return .error ref message
  let relations (complete : Bool) : MetaM (Option Expr) := do
    -- The rewrite could remove an original divisor and its guard.
    if ← hasDivisor target then return none
    -- The reduced target may lose a registered subject; validate the
    -- providers of the original target first, so a registration error stands.
    discard <| Registration.used (← Registration.candidates) #[target]
    let (result, limit) ← Relations.reduceLimit? (← Registration.candidates) target complete
    if let some l := limit then declined.modify fun d => d.orElse fun _ => some l
    let some (reduced, back) := result | return none
    let some proof ← solveReduced shared reduced complete decorate | return none
    return some (← back proof)
  for attempt in [rational, relations false, relations true] do
    -- One transaction: a proof keeps its auxiliaries; `none`, an ordinary
    -- failure, interruption or resource exhaustion restores the saved state.
    -- Each reduced target is equal to the original, so its final verdict is the
    -- original's and is reported. A retry that spends the caller's heartbeat
    -- counter ends the retries, noted at once. A failure of a reduced target's
    -- requests passes to the next retry, noted if it reached the maximum
    -- recursion depth; any other error of a retry stands.
    let (proof?, _) ← tryFinally' (do
        tryCatchRuntimeEx attempt fun error => do
          if error.isInterrupt then throw error
          if ← final error then throw error
          stopIfSpent failure "rcf: a reduced-target retry ran out of heartbeats" error
          unless retried error do throw error
          if depthError error then depth.set true
          pure none)
      (fun result => do
        match result with
        | some (some _) => pure ()
        | _ => saved.restore)
    if let some proof := proof? then return .proved proof
    -- A retry can also end without an error, its own catches having absorbed a
    -- timeout; no later retry or enclosure starts then.
    stopIfSpent failure "rcf: a reduced-target retry ran out of heartbeats"
    -- A later retry must not prove the goal before this one could.
    if ← Shared.deferred shared then throw failure
  let failure := match ← rewriteNote with
    | some note => appendNote failure note
    | none => failure
  if ← depth.get then
    throw <| deepen failure "rcf: a reduced-target retry reached the maximum recursion depth"
  throw failure

/-- Registered-constant entry point. The original target is tried first, so
every goal it proves keeps its proof and every final verdict stands. After the
failure of every provider request, three reduced targets are tried in turn:
closed algebraic subterms with a rational value replaced by that value
(`reduceRational`), so `√2 * √2 - 2` is exactly zero; then every comparison
whose collected coefficients have rational exact values rewritten with those
values (`Relations.reduce?`), which uses relations such as `√2 · √2 = 2` that
only appear after polynomial arithmetic; then comparisons quadratic in the
variable with a rational leading coefficient rewritten to their completed
squares when a coefficient of the residue reduces to a rational value
(`Relations.square`, which also declines a shift whose providers do not
validate), which uses relations between coefficients of different monomials,
as in the tangent `x² - 2√2 π x + 2π² ≥ 0`; quartic comparisons are completed
twice (`Relations.quartic`). Each reduced target is equal to the original, so
a replayed false verdict or zero divisor on one is final, as in
`∀ x, x² - 2√2 π x + 2π² > 0`, false at `x = √2 π`. If all fail, the original
failure is reported, with a note when a retry exhausted the heartbeat counter
(then reported as that exhaustion) or reached the maximum recursion depth. A
reduced target is tried only after a request failure. An exact solver's ordinary
failure on one, a refutation included, is discarded while a later solver or reduced
target, or a deferred round, can run; that of the last solver on the last reduced
target, with nothing deferred, an exception or a `.failed` message, is reported
instead, with the depth note of each earlier step that reached the limit. An interruption, heartbeat
exhaustion, a failed validation or invariant (`Hex.RCF.invariantTag`), and any
error of the original target or of a retry that is not a request failure, stand.

Closed algebraic coefficients are enclosed once for all of these attempts
(`Shared`): a round that meets an unenclosed one is discarded, the enclosure is
proved at the finest request, and the attempts run again. Each round encloses a
new coefficient, so the rounds terminate. -/
def handle : Hex.RCF.Handler := fun target => do
  let shared : Shared :=
    { enclosures := ← IO.mkRef {}, pending := ← IO.mkRef #[], depth := ← IO.mkRef false }
  let finest := requests.foldl min (1 / 2 ^ 64)
  repeat
    let saved ← saveState
    let outcome ← try pure (Except.ok (← run shared target))
      catch error =>
        -- A round with pending enclosures runs again. Once the caller's heartbeat
        -- counter is spent the error propagates, naming that exhaustion.
        if error.isInterrupt || error.isMaxHeartbeat then throw error
        stopIfSpent error "rcf: the registered-constant handler ran out of heartbeats" error
        -- Any other error that is not a request failure stands.
        unless retried error do throw error
        pure (.error error)
    let pending ← shared.pending.get
    if let .ok (.proved proof) := outcome then return .proved proof
    -- A final verdict, such as a zero divisor found while enclosures were deferred, is
    -- reported without another round.
    if let .error error := outcome then
      if ← final error then throw error
    if pending.isEmpty then
      match outcome with
      | .ok result => return result
      | .error error =>
        unless ← shared.depth.get do throw error
        throw <| deepen error "rcf: a shared algebraic enclosure reached the maximum recursion depth"
    Core.checkMaxHeartbeats "rcf"
    saved.restore
    shared.pending.set #[]
    -- Only a miss is deferred, so some pending coefficient is new.
    let known ← shared.enclosures.get
    unless pending.any (!known.contains ·) do
      throwError "rcf: deferred algebraic enclosures made no progress"
    for source in pending do
      if (← shared.enclosures.get).contains source then continue
      -- Transactional: a proved enclosure keeps its auxiliaries for every
      -- later round; a failed one leaves no state.
      -- A failed enclosure, the maximum recursion depth included, falls back to
      -- enclosing at each request inside its attempt, as without sharing. Heartbeat
      -- exhaustion propagates (`recover`), and so does any other error.
      let enclosure ← tryCatchRuntimeEx
        (do
          let (bounds, proof) ← retryable (AlgebraicBounds.enclose source finest)
          return some (bounds, proof, ← Shared.signature proof)) fun error => do
          recover error
          unless retried error do throw error
          if depthError error then shared.depth.set true
          pure none
      shared.enclosures.modify (·.insert source enclosure)
  throwError "rcf: unreachable"

end Hex.RCF.RealCoefficients.Finite

namespace Hex.RCF.RealCoefficients.Tactic

/-- Lexical registry order places this after the exact handler
`CommonTactic.dispatch`.
Registering an algebraic alias must not replace its exact cell solver.

A final decline of `Finite.handle` names the first unregistered constant
instead, but only while this is the last registered handler by `Name.lt` (as
among the shipped handlers, `CommonTactic.dispatch < Tactic.supplied`).
`.failed` is terminal: `dispatchHandlers` (HexRCF/Tactic.lean) stops at the
first one. When the dispatcher calls this handler, the decline
would have become the base's final "symbolic or non-rational coefficient"
failure, so naming the constant loses no proof. A caller-installed handler that
sorts before this one and calls it directly receives the failure in place of
the decline. -/
@[rcf_handler] def supplied : Hex.RCF.Handler := fun target => do
  let result ← Finite.handle target
  let .declined := result | return result
  unless (← Hex.RCF.handlerNames).back? == some decl_name% do return .declined
  match ← Finite.firstUnregistered (← Registration.candidates) target with
  | some e => return Finite.unregistered e
  | none => return .declined

end Hex.RCF.RealCoefficients.Tactic
