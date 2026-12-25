/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.NamedConstants
public meta import HexRCF.NamedConstants
public import HexRCF.NormalizedInputs
public meta import HexRCF.NormalizedInputs
public meta import HexRealCoefficients.Basic
public meta import HexRealCoefficients.Fixtures
public meta import HexRCF.ProofEvidence
public import HexRealCoefficients.Fixtures

public section

namespace Hex.RCF.MixedConstants

open Hex RealCoefficients Lean Meta Qq
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem pi_radical : ∀ x : ℝ, x ^ 2 + Real.pi - Real.sqrt 2 > 0 := by rcf

theorem pi_other_radical : ∀ x : ℝ, x ^ 2 + Real.pi - Real.sqrt 3 > 0 := by rcf

theorem exp_radical : ∀ x : ℝ,
    x ^ 2 + Real.exp 1 - (2 : ℝ) ^ (1 / 3 : ℝ) > 0 := by rcf

theorem exp_selected : ∀ x : ℝ,
    x ^ 2 + Real.exp 1 - CubeTwo.realAlgebraic.toReal > 0 := by rcf

theorem exp_normalized : ∀ x : ℝ,
    x ^ 2 + Real.exp 1 - NormalizedInputs.exposed.toReal > 0 := by rcf

@[expose] def selectedField : RealAlgebraicNumber :=
  Selected.field CubeTwo.polynomial CubeTwo.square
    (by decide) (by decide) (by rfl) (by decide) (by decide)
    CubeTwo.checked CubeTwo.squarefree (by decide)
    ((CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 2 - 1) :
      QAdjoin CubeTwo.realAlgebraic.toAlgebraic)

theorem exp_field : ∀ x : ℝ,
    x ^ 2 + Real.exp 1 - selectedField.toReal > 0 := by rcf

@[expose] def negativeField : RealAlgebraicNumber :=
  Selected.field CubeTwo.polynomial CubeTwo.square
    (by decide) (by decide) (by rfl) (by decide) (by decide)
    CubeTwo.checked CubeTwo.squarefree (by decide)
    ((1 - CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 2) :
      QAdjoin CubeTwo.realAlgebraic.toAlgebraic)

theorem pi_negative_field : ∀ x : ℝ,
    x ^ 2 + Real.pi + negativeField.toReal > 0 := by rcf

theorem pi_rational_root : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (1 / 2) > 0 := by rcf

theorem pi_inverse_root : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt ((2 : ℝ)⁻¹) > 0 := by rcf

theorem pi_positive_divisor : ∀ x : ℝ,
    x ^ 2 + 1 / (Real.pi - Real.sqrt 2) > 0 := by rcf

theorem pi_negative_divisor : ∀ x : ℝ,
    x ^ 2 - 1 / (Real.sqrt 2 - Real.pi) > 0 := by rcf

theorem pi_cancelled : ∀ x : ℝ,
    x ^ 2 + Real.pi + 0 / (Real.pi - Real.sqrt 2) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + 0 / (Real.sqrt 2 - Real.sqrt 2) > 0 := by rcf

/-- A source divisor inside a rational radicand stays a guard of the original
sentence: the monotone root enclosure does not discharge it. -/
theorem pi_rational_guard : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (2 + 1 / (3 - 1)) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (2 + 0 / (1 - 1)) > 0 := by rcf

/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + 0 / (NamedConstants.unknown - Real.sqrt 2) > 0 := by rcf

theorem false_sentence : ¬ (∀ x : ℝ, x ^ 2 + Real.sqrt 2 - Real.pi > 0) := by
  intro h
  have hzero := h 0
  have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  norm_num at hzero
  linarith [Real.pi_gt_three]

theorem pi_nested : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (Real.sqrt 2) > 0 := by rcf

theorem exp_shifted : ∀ x : ℝ,
    x ^ 2 + Real.exp 1 - Real.sqrt (3 + Real.sqrt 2) > 0 := by rcf

theorem pi_algebraic_rpow : ∀ x : ℝ,
    x ^ 2 + Real.pi - (3 + Real.sqrt 2) ^ (1 / 3 : ℝ) > 0 := by rcf

theorem pi_guarded_root : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (1 / (4 + Real.sqrt 2)) > 0 := by rcf

theorem pi_nested_divisor : ∀ x : ℝ,
    x ^ 2 + 1 / (Real.pi - Real.sqrt (Real.sqrt 2)) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + Real.sqrt (0 / (Real.sqrt 2 - Real.sqrt 2)) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + 0 * Real.sqrt (1 / (Real.sqrt 2 - Real.sqrt 2)) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x ∈ Set.Ioc (1 : ℝ) 0,
    x ^ 2 + Real.pi + Real.sqrt (0 / (Real.sqrt 2 - Real.sqrt 2)) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi +
    0 * (3 + Real.sqrt 2 + 0 / (Real.sqrt 2 - Real.sqrt 2)) ^ (1 / 3 : ℝ) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x ∈ Set.Ioc (1 : ℝ) 0, x ^ 2 + Real.pi +
    (3 + Real.sqrt 2 + 0 / (Real.sqrt 2 - Real.sqrt 2)) ^ (1 / 3 : ℝ) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi +
    0 * Real.rpow (3 + Real.sqrt 2 + 0 / (Real.sqrt 2 - Real.sqrt 2)) (1 / 3) > 0 := by rcf

/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + 0 / (NamedConstants.unknown - Real.sqrt (Real.sqrt 2)) > 0 := by rcf

/-- error: rcf: common-field degree (rcf.algebraic.commonDegree) exceeded: limit 2, consumed 2, requested 4 -/
#guard_msgs in
set_option rcf.algebraic.commonDegree 2 in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (Real.sqrt 2) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi + 0 / (Real.sqrt 4 - 2) > 0 := by rcf

-- The divisor `2 ^ (1 / 3) - ∛2` is exact syntax and exactly zero.
/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + 0 / ((2 : ℝ) ^ (1 / 3 : ℝ) - CubeTwo.realAlgebraic.toReal) > 0 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x ∈ Set.Ioc (1 : ℝ) 0,
    x ^ 2 + Real.pi + 0 / (Real.sqrt 2 - Real.sqrt 2) > 0 := by rcf

private meta def refuses (action : MetaM α) (expected : Option String := none) : MetaM Unit := do
  let before ← getMCtx
  let names := (← (← getEnv).getLocalConstantInfos).map (·.name)
  let failed ← tryCatchRuntimeEx (action *> pure false) (fun error => do
    if error.isRuntime || error.isInterrupt then throw error
    if let some expected := expected then
      unless (← error.toMessageData.toString) == expected do
        throwError "unexpected mixed finite refusal: {error.toMessageData}"
    pure true)
  unless failed do throwError "expected mixed finite evidence rejection"
  unless (← getMCtx).mvarCounter == before.mvarCounter do
    throwError "failed mixed finite API leaked metavariables"
  unless (← (← getEnv).getLocalConstantInfos).map (·.name) == names do
    throwError "failed mixed finite API leaked proof auxiliaries"

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + Real.sqrt ((((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (64 : ℕ)) > 0 := by rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi + Real.sqrt
      (Real.sqrt ((((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (64 : ℕ))) > 0 := by rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.pi +
    Real.sqrt ((2 : ℝ)⁻¹ * 2 * ((((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (64 : ℕ))) > 0 := by rcf

-- Nested powers of an algebraic base: each exponent passes the exponent guard,
-- but the coefficient is `2 ^ (2 ^ 29)`. Fixed-field compilation bounds the
-- coordinates of every operand before native arithmetic uses it.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262146 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + ((((Real.sqrt 2 ^ 64) ^ 64) ^ 64) ^ 64) ^ 64 > 0 := by rcf

-- A zero power is `1` by `pow_zero`, so its base is not evaluated.
example : ∀ x : ℝ,
    x ^ 2 + (((((Real.sqrt 2 ^ 64) ^ 64) ^ 64) ^ 64) ^ 64) ^ 0 > 0 := by rcf

-- An inverse is bounded by its computed coordinates before a product uses it.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 655360 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ,
    x ^ 2 + 1 / (Real.sqrt 2 - (((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (32 : ℕ)) > 0 := by rcf

-- In a field of higher degree, the worst-case bound declines the extended gcd before it
-- runs.
/-- error: rcf: field operation bits (uninterruptible-evaluation guard) exceeded: limit 8388608, requested 33556480 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + 1 / ((2 : ℝ) ^ (1 / 8 : ℝ) -
    (((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (32 : ℕ)) > 0 := by rcf

-- Two levels stay below the guard.
example : ∀ x : ℝ, x ^ 2 + (Real.sqrt 2 ^ 64) ^ 64 > 0 := by rcf

-- The bound is on the computed coordinates, so a nest of powers of `1` passes.
example : ∀ x : ℝ,
    x ^ 2 + ((((Real.sqrt 2 - Real.sqrt 2 + 1) ^ 64) ^ 64) ^ 64) ^ 64 > 0 := by rcf

-- A `QAdjoin` payload is evaluated by the guarded field arithmetic, so nested powers of
-- the generator decline before their coordinates grow: 0.29 s on one core, where
-- evaluating the payload as written computes 357913945 bits in 11 s first.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 349529 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (((((CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 64) ^ 64) ^ 64) ^ 64) ^ 64)).toReal > 0 := by
  rcf

-- A field power has no exponent cap; the bits and field-work guards bound
-- every product of its binary powering.
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 65)).toReal > 0 := by
  rcf

-- So does a carrier power, which lowering turns into a real power of a leaf.
example : ∀ x : ℝ, x ^ 2 + (CubeTwo.realAlgebraic ^ 65).toReal > 0 := by rcf

-- A huge field exponent stops at the bits guard of binary powering.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 406906 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 10000000000)).toReal > 0 := by
  rcf

-- A source real power is checked before its base is evaluated, since a base
-- such as `Real.sqrt 4` evaluates rationally, so the cap applies even when the
-- base is `1`.
/-- error: coefficient exponent (uninterruptible-evaluation guard) exceeded: limit 64, consumed 0, requested 65 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + (Real.sqrt 2 - Real.sqrt 2 + 1) ^ 65 > 0 := by rcf

-- A zero power is pruned when the source is lowered, before its base is
-- authenticated, so the oversized payload above is never evaluated.
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (((((CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 64) ^ 64) ^ 64) ^ 64) ^ 64)).toReal ^ 0
      > 0 := by
  rcf

-- Inside a payload, a zero power is `1` without evaluating its base.
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    ((((((CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 64) ^ 64) ^ 64) ^ 64) ^ 64) ^ 0)).toReal
      > 0 := by
  rcf

-- A payload power with a non-literal exponent, and a coordinate list under
-- `QAdjoin.ofCoeffs`, are leaves evaluated natively as written.
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ (1 + 1 : ℕ))).toReal > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (QAdjoin.ofCoeffs CubeTwo.realAlgebraic.toAlgebraic
      (PolyQuot.coeffs (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 2)))).toReal > 0 := by
  rcf

-- The same payloads under a transcendental constant, on the enclosure route.
example : ∀ x : ℝ, x ^ 2 + Real.pi + (Coefficients.ofField CubeTwo.realAlgebraic
    (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ (1 + 1 : ℕ))).toReal > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + Real.pi + (Coefficients.ofField CubeTwo.realAlgebraic
    (QAdjoin.ofCoeffs CubeTwo.realAlgebraic.toAlgebraic
      (PolyQuot.coeffs (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 2)))).toReal > 0 := by
  rcf

-- The enclosure route evaluates its payload natively again after bounding it,
-- so its guarded pass bounds the base of a zero power too, and declines promptly.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 349529 -/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 20000 in
example : ∀ x : ℝ, x ^ 2 + Real.pi + (Coefficients.ofField CubeTwo.realAlgebraic
    ((((((CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 64) ^ 64) ^ 64) ^ 64) ^ 64) ^ 0)).toReal
      > 0 := by
  rcf

-- The shared reifier's closed-literal guard bounds the base of a zero power as
-- written, since its scalar recognizer runs `norm_num`, which evaluates it.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt (((((2 : ℝ) ^ 64) ^ 64) ^ 64) ^ 64) ^ 0 > 0 := by rcf

-- `let` in a payload is evaluated through its body: 0.26 s.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 349529 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (let g := CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 64; ((g ^ 64) ^ 64) ^ 64)).toReal > 0 := by
  rcf

-- A payload leaf is evaluated as written, with its field powers and inverses bounded
-- and polling through `Hex.EvalLimit`: a definition computing `(1 + γ) ^ (10 ^ 9)`
-- declines at its first oversized product. The exponent is an argument, so the power is
-- computed when the leaf is evaluated, not when this module is initialized.
private def bigCoordinates (n : ℕ) : DensePoly Rat :=
  ((1 + CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin) ^ n).coeffs

/-- error: rcf: field operation bits (uninterruptible-evaluation guard) exceeded: limit 8388608, requested 13784517 -/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 20000 in
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (QAdjoin.ofCoeffs CubeTwo.realAlgebraic.toAlgebraic
      (bigCoordinates (10 ^ 9)))).toReal > 0 := by
  rcf

-- The same for a literal power inside the leaf.
/-- error: rcf: field operation bits (uninterruptible-evaluation guard) exceeded: limit 8388608, requested 9765649 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (QAdjoin.ofCoeffs CubeTwo.realAlgebraic.toAlgebraic
      (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ (10 ^ 10 : ℕ)).coeffs)).toReal > 0 := by
  rcf

-- Leaves with small powers still prove.
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ (1 + 1 : ℕ))).toReal > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (QAdjoin.ofCoeffs CubeTwo.realAlgebraic.toAlgebraic
      (CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 2).coeffs)).toReal > 0 := by
  rcf

-- A huge exponent of a base whose powers stay small still proves: the leaf's exponent
-- halvings are within their bound. `2 ^ 288` is the largest power-of-two exponent for
-- which this goal proves; from `2 ^ 289` its kernel `decide` fails, whatever the bound.
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (QAdjoin.ofCoeffs CubeTwo.realAlgebraic.toAlgebraic
      ((-1 : QAdjoin CubeTwo.realAlgebraic.toAlgebraic) ^ (2 ^ 64 : ℕ)).coeffs)).toReal > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    (QAdjoin.ofCoeffs CubeTwo.realAlgebraic.toAlgebraic
      ((-1 : QAdjoin CubeTwo.realAlgebraic.toAlgebraic) ^ (2 ^ 288 : ℕ)).coeffs)).toReal > 0 := by
  rcf

-- The same through a payload power, whose literal exponent `2 ^ 289` (the largest
-- power-of-two exponent for which this goal proves) bounds its halvings before they run.
example : ∀ x : ℝ, x ^ 2 + (Coefficients.ofField CubeTwo.realAlgebraic
    ((-1 : QAdjoin CubeTwo.realAlgebraic.toAlgebraic) ^
      (994646472819573284310764496293641680200912301594695434880927953786318994025066751066112 : ℕ))).toReal > 0 := by
  rcf

-- A payload under a transcendental constant is bounded before its exact value is
-- evaluated for the enclosure: 0.62 s, where it ran past 70 s unbounded.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 349529 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.pi + (Coefficients.ofField CubeTwo.realAlgebraic
    (((((CubeTwo.realAlgebraic.toAlgebraic.toQAdjoin ^ 64) ^ 64) ^ 64) ^ 64) ^ 64)).toReal > 0 := by
  rcf

-- Exact enclosure powers of a transcendental constant stay below the endpoint guard: 2.1 s
-- on one core, though its interval products exceed 262144 bits.
example : ∀ x : ℝ, x ^ 2 + (Real.pi ^ 64) ^ 64 > 0 := by rcf

private meta def enclosePower (typeArgument : Expr) (direct : Bool := false) : MetaM Unit := do
  let power : Q(ℝ) := q(((((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (1 / 2 : ℝ))
  let source := mkAppN power.getAppFn (power.getAppArgs.set! 1 typeArgument)
  let _ ← Hex.RCF.checkProof `Hex.RCF.MixedConstants.powerType
    (← mkEq source source) (← mkEqRefl source)
  if direct then
    let _ ← AlgebraicBounds.enclose source (1 / 4)
    throwError "expected direct real-power admission exhaustion"
  let source : Q(ℝ) := source
  let _ ← Finite.prepare q(∀ x : ℝ, x ^ 2 + Real.pi + $source > 0)
  throwError "expected real-power admission exhaustion"

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs (whitespace := lax) in
run_elab enclosePower (.mdata {} q(ℝ))

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs (whitespace := lax) in
run_elab enclosePower q(id ℝ)

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs (whitespace := lax) in
run_elab enclosePower q(id ℝ) true

run_elab do
  let before ← getMCtx
  let .ok value ← (Hex.RCF.Reify.recognizeCoefficient q(Real.sqrt 4)).run |
    throwError "rational radical was not recognized"
  unless value == 2 && (← getMCtx).mvarCounter == before.mvarCounter do
    throwError "rational scalar probe changed caller state or value"
  withLocalDeclD `alias q(ℝ) fun symbol => do
    withLocalDeclD `identity (← mkEq symbol q(Real.sqrt 2)) fun _ => do
      let before ← getMCtx
      let .error unsupported ← (Hex.RCF.Reify.recognizeCoefficient symbol).run |
        throwError "irrational alias was classified as rational"
      unless (← getMCtx).mvarCounter == before.mvarCounter &&
          !unsupported.closed.proof.hasMVar do
        throwError "unsupported scalar probe leaked metavariables"
      let _ ← Hex.RCF.checkProof `Hex.RCF.MixedConstants.alias
        (← mkEq unsupported.closed.value symbol) (← mkEqSymm unsupported.closed.proof)
  let prepared ← Finite.prepare q(∀ x : ℝ, x ^ 2 + Real.pi - Real.sqrt 3 > 0)
  let certificate ← Finite.build prepared
  let _ ← Finite.check prepared.source certificate
  unless prepared.registry.map Prod.fst == #[``NamedConstants.piRegistration] do
    throwError "mixed preparation included unused registrations"
  let some evidence := prepared.coefficients[0]? |
    throwError "mixed source lost its coefficient"
  refuses (Finite.check prepared.source {certificate with prepared := {prepared with
    coefficients := prepared.coefficients.set! 0 {evidence with
      bounds := Hex.OrderedFn.Oracle.Bounds.singleton 0}}})
  -- Validate earlier enclosures first, then reject a coherent literal/bounds
  -- forgery whose retained containment proof establishes different bounds.
  let last := prepared.coefficients.size - 1
  let some lastEvidence := prepared.coefficients[last]? |
    throwError "missing final enclosure for tamper test"
  let zero : Q(ℚ) := q(mkRat 0 1)
  let ordered ← mkDecideProof q($zero ≤ $zero)
  let forgedLiteral ← mkAppM ``Hex.OrderedFn.Oracle.Bounds.mk #[zero, zero, ordered]
  let forged := {lastEvidence with
    bounds := Hex.OrderedFn.Oracle.Bounds.singleton 0,
    literal := forgedLiteral}
  refuses (Finite.check prepared.source {certificate with prepared := {prepared with
    coefficients := prepared.coefficients.set! last forged}})
  -- Enclosure must finish before testing false-sentence proof reconstruction.
  let falseInput ← Finite.prepare q(∀ x : ℝ, x ^ 2 + Real.sqrt 2 - Real.pi > 0)
  refuses (Finite.build falseInput)
  let exactInput ← Finite.prepare q(∀ x : ℝ, x ^ 2 + Real.pi + Real.sqrt 4 - 2 > 0)
  let some exactEvidence := exactInput.coefficients.find? (fun e => e.source == q(Real.sqrt 4)) |
    throwError "perfect-square source lost its coefficient"
  unless exactEvidence.bounds.lower == 2 && exactEvidence.bounds.upper == 2 do
    throwError "perfect-square coefficient lost its exact rational bounds"
  let some exactName := exactEvidence.proof.getAppFn.constName? |
    throwError "perfect-square containment proof is not closed"
  if ← Hex.RCF.ProofEvidence.contains exactName
      (fun e => e.isConstOf ``AlgebraicBounds.contains_mkRat) then
    throwError "perfect-square source used approximate algebraic bounds"
  let before ← getMCtx
  let (_, proof) ← AlgebraicBounds.enclose q(Real.sqrt 3) (1 / 16)
  let proofName := proof.getAppFn.constName!
  let .thmInfo _ ← getConstInfo proofName |
    throwError "public algebraic enclosure did not kernel-check its proof"
  unless proofName != ``AlgebraicBounds.contains_mkRat &&
      ((← getEnv).getModuleIdxFor? proofName).isNone do
    throwError "public algebraic enclosure did not close a fresh kernel theorem"
  let _ ← Hex.RCF.checkProof `Hex.RCF.MixedConstants.publicEnclosure (← inferType proof) proof
  unless (← getMCtx).mvarCounter == before.mvarCounter do
    throwError "successful algebraic enclosure changed caller metavariables"
  let (_, rootProof) ← AlgebraicBounds.enclose q((3 : ℝ) ^ (1 / 3 : ℝ)) (1 / 16)
  let rootName := rootProof.getAppFn.constName!
  unless ← Hex.RCF.ProofEvidence.contains rootName
      (fun e => e.isConstOf ``RationalRoot.selected) do
    throwError "higher-root enclosure did not authenticate its selected embedding"
  let _ ← Hex.RCF.checkProof `Hex.RCF.MixedConstants.rootEnclosure
    (← inferType rootProof) rootProof
  let (nestedBounds, nestedProof) ← AlgebraicBounds.enclose q(Real.sqrt (Real.sqrt 2)) (1 / 16)
  let nestedName := nestedProof.getAppFn.constName!
  let .thmInfo _ ← getConstInfo nestedName |
    throwError "nested public enclosure did not produce a fresh ordinary theorem"
  let lower : Q(ℚ) ← pure (← mkAppM ``mkRat
    #[mkIntLit nestedBounds.lower.num, mkNatLit nestedBounds.lower.den])
  let upper : Q(ℚ) ← pure (← mkAppM ``mkRat
    #[mkIntLit nestedBounds.upper.num, mkNatLit nestedBounds.upper.den])
  let ordered ← mkDecideProof q($lower ≤ $upper)
  let literal ← mkAppM ``Hex.OrderedFn.Oracle.Bounds.mk #[lower, upper, ordered]
  let _ ← Hex.RCF.checkProof `Hex.RCF.MixedConstants.nestedEnclosure
    (← mkAppM ``Hex.OrderedFn.Oracle.Contains #[literal, q(Real.sqrt (Real.sqrt 2))])
    nestedProof
  unless ← Hex.RCF.ProofEvidence.contains nestedName
      (fun e => e.isConstOf ``CommonPresentation.checkRoot_sound) do
    throwError "nested public enclosure omitted exact source authentication"
  let nestedFalse ← Finite.prepare q(∀ x : ℝ,
    x ^ 2 + Real.sqrt (Real.sqrt 2) - Real.pi > 0)
  refuses (Finite.build nestedFalse)
  refuses (AlgebraicBounds.enclose
    q(Real.sqrt (0 / (Real.sqrt 2 - Real.sqrt 2))) (1 / 16))
    (some "rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf")
  refuses (withOptions (CommonTactic.rcf.algebraic.commonDegree.set · 2)
    (AlgebraicBounds.enclose q(Real.sqrt (Real.sqrt 2)) (1 / 16)))
    (some "rcf: common-field degree (rcf.algebraic.commonDegree) exceeded: limit 2, consumed 2, requested 4")
  refuses (AlgebraicBounds.enclose q(Real.sqrt Real.pi) (1 / 16))
    (some "rcf: no selected-field environment\n  √Real.pi")
  let shared ← Finite.prepare q(∀ x : ℝ, x ^ 2 + 1 / (Real.pi - Real.sqrt 2) > 0)
  let some guard := shared.guardBounds[0]? | throwError "missing shared guard bound"
  let some coefficient := shared.coefficients[0]? | throwError "missing inverse bound"
  let some guardName := guard.proof.getAppFn.constName? | throwError "guard proof is not closed"
  let some coefficientName := coefficient.proof.getAppFn.constName? |
    throwError "inverse proof is not closed"
  unless ← Hex.RCF.ProofEvidence.contains coefficientName (fun e => e.isConstOf guardName) do
    throwError "inverse coefficient did not reuse the checked guard enclosure"
  let shared ← Finite.prepare q(∀ x : ℝ,
    x / (Real.pi - Real.sqrt 2) = x / (Real.pi - Real.sqrt 2))
  let some guard := shared.guardBounds[0]? | throwError "missing normalized inverse guard"
  let some coefficient := shared.coefficients.find? (fun e => e.source.isAppOfArity ``Inv.inv 3) |
    throwError "variable division did not produce a closed inverse coefficient"
  let some guardName := guard.proof.getAppFn.constName? | throwError "inverse guard is not closed"
  let some coefficientName := coefficient.proof.getAppFn.constName? |
    throwError "normalized inverse proof is not closed"
  unless ← Hex.RCF.ProofEvidence.contains coefficientName (fun e => e.isConstOf guardName) do
    throwError "normalized inverse did not reuse its original guard enclosure"

end Hex.RCF.MixedConstants

open Hex Hex.RCF.RealCoefficients

/-- Constants reached from a theorem's proof and its local auxiliaries, with
imported bodies as leaves: the set that `ProofEvidence.contains` would test
with `isConstOf`, collected once per theorem instead of once per query. -/
private meta structure Reach where
  expressions : Std.HashSet Lean.Expr := {}
  declarations : Lean.NameHashSet := {}
  constants : Lean.NameHashSet := {}

mutual
  private meta partial def reachExpr (e : Lean.Expr) : StateT Reach Lean.MetaM Unit := do
    if (← get).expressions.contains e then return
    modify fun s => {s with expressions := s.expressions.insert e}
    match e with
    | .app f a => reachExpr f; reachExpr a
    | .lam _ t b _ | .forallE _ t b _ => reachExpr t; reachExpr b
    | .letE _ t v b _ => reachExpr t; reachExpr v; reachExpr b
    | .mdata _ b | .proj _ _ b => reachExpr b
    | .const name _ =>
      modify fun s => {s with constants := s.constants.insert name}
      reachDecl name
    | _ => pure ()
  private meta partial def reachDecl (name : Lean.Name) : StateT Reach Lean.MetaM Unit := do
    if (← get).declarations.contains name then return
    modify fun s => {s with declarations := s.declarations.insert name}
    if (← Lean.getEnv).getModuleIdxFor? name |>.isSome then return
    let info ← Lean.getConstInfo name
    let some body := info.value? (allowOpaque := true) | return
    reachExpr body
end

private meta def reached (theoremName : Lean.Name) : Lean.MetaM Lean.NameHashSet :=
  return (← (reachDecl theoremName).run {}).2.constants

private meta def checkRootProof (name : Lean.Name) (seen : Lean.NameHashSet) : Lean.MetaM Unit := do
  for marker in [``CommonPresentation.checkEntry_sound_of_selected,
      ``CommonPresentation.checkRoot_sound, ``FieldCells.forall_formula] do
    unless seen.contains marker do
      throwError "mixed algebraic-base proof omitted ordinary replay {marker}"
  for forbidden in [``rootInterval, ``RealAlgebraicNumber.approxBall, ``Replay.build,
      ``FieldBuild.produceWithin, ``AlgebraicRoot.identify, ``AlgebraicBounds.enclose,
      ``Finite.prepare, ``Finite.build, ``FieldBuild.buildTable, ``Coefficients.root,
      ``Sturm.queryPrepared, ``Sturm.certifyPrepared, ``QAdjoin.common,
      ``RealAlgebraicNumber.ofAlgebraic?, ``PolyQuot.toAlgebraicNumber] do
    if seen.contains forbidden then
      throwError "mixed algebraic-base quotation includes native production {forbidden}"
  Hex.RCF.checkAxioms name (Lean.mkConst name)

run_meta do
  -- A square root of a rational is enclosed by monotonicity from its exact
  -- radicand: no exact frontend, selected-field replay or embedding.
  for name in [`Hex.RCF.MixedConstants.pi_radical, `Hex.RCF.MixedConstants.pi_other_radical,
      `Hex.RCF.MixedConstants.pi_rational_root, `Hex.RCF.MixedConstants.pi_inverse_root,
      `Hex.RCF.MixedConstants.pi_positive_divisor,
      `Hex.RCF.MixedConstants.pi_negative_divisor, `Hex.RCF.MixedConstants.pi_cancelled,
      `Hex.RCF.MixedConstants.pi_rational_guard] do
    let seen ← reached name
    unless seen.contains ``Contains.sqrt do
      throwError "rational square root was not enclosed by monotonicity"
    for forbidden in [``SquareTwo.valuation, ``RationalRoot.selected,
        ``Hex.RCF.RealCoefficients.FieldBuild.Result.checkForall_sound,
        ``Hex.RCF.RealCoefficients.Replay.check_sound,
        ``Hex.RCF.RealCoefficients.rootInterval, ``Hex.RealAlgebraicNumber.approxBall] do
      if seen.contains forbidden then
        throwError "rational square root used the algebraic route {forbidden}"
    Hex.RCF.checkAxioms name (Lean.mkConst name)
  for name in [`Hex.RCF.MixedConstants.exp_radical,
      `Hex.RCF.MixedConstants.exp_selected, `Hex.RCF.MixedConstants.exp_normalized,
      `Hex.RCF.MixedConstants.exp_field, `Hex.RCF.MixedConstants.pi_negative_field,
      `Hex.RCF.MixedConstants.pi_nested, `Hex.RCF.MixedConstants.exp_shifted,
      `Hex.RCF.MixedConstants.pi_algebraic_rpow,
      `Hex.RCF.MixedConstants.pi_guarded_root, `Hex.RCF.MixedConstants.pi_nested_divisor] do
    let seen ← reached name
    unless [``Hex.RCF.RealCoefficients.FieldBuild.Result.checkForall_sound,
        ``Hex.RCF.RealCoefficients.FieldCells.forall_formula,
        ``Hex.RCF.RealCoefficients.FieldCells.exists_formula,
        ``Hex.RCF.RealCoefficients.Replay.check_sound].any seen.contains do
      throwError "mixed constant proof did not use algebraic literal replay"
    for forbidden in [``Hex.RCF.RealCoefficients.rootInterval,
        ``Hex.RealAlgebraicNumber.approxBall, ``Hex.RCF.RealCoefficients.Replay.build,
        ``Hex.RCF.RealCoefficients.FieldBuild.produceWithin] do
      if seen.contains forbidden then
        throwError "mixed constant proof embedded algebraic production"
  for name in [`Hex.RCF.MixedConstants.pi_nested, `Hex.RCF.MixedConstants.exp_shifted,
      `Hex.RCF.MixedConstants.pi_algebraic_rpow,
      `Hex.RCF.MixedConstants.pi_guarded_root, `Hex.RCF.MixedConstants.pi_nested_divisor] do
    checkRootProof name (← reached name)
  for (name, marker) in [(`Hex.RCF.MixedConstants.exp_selected, ``Selected.valuation),
      (`Hex.RCF.MixedConstants.exp_field, ``Selected.field_valuation),
      (`Hex.RCF.MixedConstants.pi_negative_field, ``Selected.field_valuation)] do
    let seen ← reached name
    unless seen.contains marker do
      throwError "mixed proof used the wrong exact frontend"
    if seen.contains ``Replay.check_sound then
      throwError "mixed exact frontend unexpectedly used prepared replay"
  unless (← reached `Hex.RCF.MixedConstants.exp_normalized).contains ``FieldCells.forall_formula do
    throwError "normalized leaf did not use prepared replay"

/-- info: 'Hex.RCF.MixedConstants.pi_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_radical
/-- info: 'Hex.RCF.MixedConstants.pi_other_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_other_radical
/-- info: 'Hex.RCF.MixedConstants.exp_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.exp_radical
/-- info: 'Hex.RCF.MixedConstants.exp_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.exp_selected
/-- info: 'Hex.RCF.MixedConstants.exp_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.exp_normalized
/-- info: 'Hex.RCF.MixedConstants.exp_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.exp_field
/-- info: 'Hex.RCF.MixedConstants.pi_negative_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_negative_field
/-- info: 'Hex.RCF.MixedConstants.false_sentence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.false_sentence
/-- info: 'Hex.RCF.MixedConstants.pi_positive_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_positive_divisor
/-- info: 'Hex.RCF.MixedConstants.pi_negative_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_negative_divisor
/-- info: 'Hex.RCF.MixedConstants.pi_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_cancelled

/-- info: 'Hex.RCF.MixedConstants.pi_rational_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_rational_root

/-- info: 'Hex.RCF.MixedConstants.pi_inverse_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.MixedConstants.pi_inverse_root

/-- info: 'Hex.RCF.MixedConstants.pi_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.MixedConstants.pi_nested
/-- info: 'Hex.RCF.MixedConstants.exp_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.MixedConstants.exp_shifted

/-- info: 'Hex.RCF.MixedConstants.pi_algebraic_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.MixedConstants.pi_algebraic_rpow

/-- info: 'Hex.RCF.MixedConstants.pi_guarded_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.MixedConstants.pi_guarded_root
/-- info: 'Hex.RCF.MixedConstants.pi_nested_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.MixedConstants.pi_nested_divisor

namespace Hex.RCF.MixedConstants

open Lean Meta Qq

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

-- A registered subterm inside a root remains a frozen registry dependency,
-- even when exact algebraic replay proves the outer containment independently.
@[rcf_constant] def innerRegistration : Registration (Real.sqrt 2) where
  version := 1
  approximation _ := ⟨1, 2, by decide⟩
  containment _ _ := by
    simp only [Hex.OrderedFn.Oracle.Contains]
    constructor
    · norm_num [Real.le_sqrt]
    · norm_num [Real.sqrt_le_iff]

theorem pi_registered_base : ∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (Real.sqrt 2) > 0 := by rcf

/-- A reducible alias of `π`, matched by the same registration. -/
private noncomputable abbrev piAlias : ℝ := Real.pi

run_elab do
  let target := q(∀ x : ℝ, x ^ 2 + Real.pi - Real.sqrt (Real.sqrt 2) > 0)
  let prepared ← Finite.prepare target
  let some index := prepared.coefficients.findIdx? fun e =>
      e.source == q(Real.sqrt (Real.sqrt 2)) |
    throwError "missing registered-base enclosure"
  let some evidence := prepared.coefficients[index]? |
    throwError "missing indexed registered-base enclosure"
  unless evidence.observations.map (·.declaration) == #[``innerRegistration] do
    throwError "nested root omitted the matched inner provider"
  let certificate ← Finite.build prepared
  let _ ← Finite.check prepared.source certificate
  let corrupt (observations : Array Finite.Observation) :=
    {certificate with prepared := {prepared with
      coefficients := prepared.coefficients.set! index
        {evidence with observations := observations}}}
  refuses (Finite.check prepared.source (corrupt #[]))
    (some "rcf: enclosure omits or transplants provider observations")
  let some observation := evidence.observations[0]? | throwError "missing inner observation"
  refuses (Finite.check prepared.source (corrupt #[{observation with version := 999}]))
    (some "rcf: enclosure has a stale provider version")
  refuses (Finite.check prepared.source (corrupt #[observation, observation]))
    (some "rcf: enclosure repeats a provider observation")
  -- A subject shared through a DAG keeps one provider claim: doubling `π`
  -- six times would otherwise freeze sixty-four copies.
  let shared := q(Real.pi + Real.pi)
  let shared := q($shared + $shared)
  let shared := q($shared + $shared)
  let shared := q($shared + $shared)
  let shared := q($shared + $shared)
  let shared := q($shared + $shared)
  let doubled ← Finite.prepare q(∀ x : ℝ, x ^ 2 + $shared > 0)
  unless doubled.coefficients.map (·.observations.map (·.declaration)) ==
      #[#[``NamedConstants.piRegistration]] do
    throwError "shared registered subject froze repeated provider claims"
  let _ ← Finite.check doubled.source (← Finite.build doubled)
  -- An alias occurrence is another claim of the same registration.
  let aliased ← Finite.prepare q(∀ x : ℝ, x ^ 2 + (Real.pi + piAlias) > 0)
  unless aliased.coefficients.map (·.observations.map (·.declaration)) ==
      #[#[``NamedConstants.piRegistration]] do
    throwError "aliased registered subject froze repeated provider claims"
  let _ ← Finite.check aliased.source (← Finite.build aliased)

end Hex.RCF.MixedConstants

/-- info: 'Hex.RCF.MixedConstants.pi_registered_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.MixedConstants.pi_registered_base

run_meta do
  checkRootProof `Hex.RCF.MixedConstants.pi_registered_base
    (← reached `Hex.RCF.MixedConstants.pi_registered_base)

namespace Hex.RCF.MixedConstants

open Lean Meta Qq
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

-- `√π` has no selected-field presentation; it is enclosed from `π`'s bounds.
theorem sqrtPi : ∀ x : ℝ, x ^ 2 + Real.sqrt Real.pi > 0 := by rcf

-- `π ^ (1 / 3 : ℝ)` has no selected-field presentation either; it is enclosed from `π`'s
-- bounds by monotonicity of the cube root (`Contains.rpow`).
theorem cubeRootPi : ∀ x : ℝ, x ^ 2 + Real.pi ^ (1 / 3 : ℝ) > 0 := by rcf

-- The registered bounds `3 ≤ π ≤ 63 / 20` give `π ^ (1 / 3) ≥ 3 ^ (1 / 3) ≈ 1.44225`, so
-- this needs a finer rounding grid than the first request's.
theorem cubeRootPiTight : ∀ x : ℝ, x ^ 2 + (Real.pi ^ (1 / 3 : ℝ) - 36 / 25) > 0 := by rcf

-- `Real.rpow`, with an exponent that is `1 / 3` after rational arithmetic.
theorem cubeRootPiRpow : ∀ x : ℝ, x ^ 2 + Real.rpow Real.pi (1 / 6 + 1 / 6) > 0 := by rcf

-- An exponent over a reducible alias of `ℝ`.
theorem cubeRootPiAlias : ∀ x : ℝ,
    x ^ 2 + Real.pi ^ (1 / 3 : Hex.RCF.NamedConstants.AliasReal) > 0 := by rcf

-- Degree 64, the root-degree guard: `π ^ (1 / 64) ≥ 3 ^ (1 / 64) ≈ 1.0173`.
theorem rootPi64 : ∀ x : ℝ, x ^ 2 + (Real.pi ^ (1 / 64 : ℝ) - 1) > 0 := by rcf

-- Degree 65 exceeds the root-degree guard; `2 / 3` is not a reciprocal exponent.
/-- error: coefficient exponent (uninterruptible-evaluation guard) exceeded: limit 64, consumed 0, requested 65 -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.pi ^ (1 / 65 : ℝ) > 0 := by rcf

/-- error: rcf: symbolic or non-rational coefficient
  Real.pi ^ (2 / 3) -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.pi ^ (2 / 3 : ℝ) > 0 := by rcf

-- The base `π - π` is enclosed by the zero singleton, and so is its root.
theorem rootZero : ∀ x : ℝ,
    x ^ 2 + (Real.pi - Real.pi) ^ (1 / 3 : ℝ) ≥ 0 ∧ x ^ 2 + Real.pi ^ (1 / 3 : ℝ) > 0 := by rcf

-- `π ^ (1 / 3) < 3 / 2`: the false sentence is not proved.
example : True := by
  fail_if_success
    have : ∀ x : ℝ, x ^ 2 + (Real.pi ^ (1 / 3 : ℝ) - 3 / 2) > 0 := by rcf
  trivial

-- The root bounds' side conditions are checked: `(3 / 2) ^ 3 > 3` refutes the lower
-- bound `3 / 2` and `(3 / 2) ^ 3 < 4` the upper bound `3 / 2`, while `[1, 2]` is accepted.
/--
error: Tactic `decide` proved that the proposition
  0 ≤ { lower := mkRat 3 2, upper := 2, ordered := ⋯ }.lower ∧
    { lower := mkRat 3 2, upper := 2, ordered := ⋯ }.lower ^ 3 ≤ { lower := 3, upper := 4, ordered := ⋯ }.lower
is false
-/
#guard_msgs in
example (h : Hex.OrderedFn.Oracle.Contains ⟨3, 4, by decide⟩ Real.pi) :
    Hex.OrderedFn.Oracle.Contains ⟨mkRat 3 2, 2, by decide⟩ (Real.pi ^ (1 / ((3 : ℕ) : ℝ))) :=
  Hex.RCF.RealCoefficients.Contains.rpow h (by decide) _ (by decide) (by decide) (by decide)

/--
error: Tactic `decide` proved that the proposition
  0 ≤ { lower := 1, upper := mkRat 3 2, ordered := ⋯ }.upper ∧
    { lower := 3, upper := 4, ordered := ⋯ }.upper ≤ { lower := 1, upper := mkRat 3 2, ordered := ⋯ }.upper ^ 3
is false
-/
#guard_msgs in
example (h : Hex.OrderedFn.Oracle.Contains ⟨3, 4, by decide⟩ Real.pi) :
    Hex.OrderedFn.Oracle.Contains ⟨1, mkRat 3 2, by decide⟩ (Real.pi ^ (1 / ((3 : ℕ) : ℝ))) :=
  Hex.RCF.RealCoefficients.Contains.rpow h (by decide) _ (by decide) (by decide) (by decide)

example (h : Hex.OrderedFn.Oracle.Contains ⟨3, 4, by decide⟩ Real.pi) :
    Hex.OrderedFn.Oracle.Contains ⟨1, 2, by decide⟩ (Real.pi ^ (1 / ((3 : ℕ) : ℝ))) :=
  Hex.RCF.RealCoefficients.Contains.rpow h (by decide) _ (by decide) (by decide) (by decide)

@[rcf_constant] def outerRegistration : Registration (Real.sqrt (Real.sqrt 2)) where
  version := 1
  approximation _ := ⟨1, 2, by decide⟩
  containment _ _ := by
    simp only [Hex.OrderedFn.Oracle.Contains]
    constructor <;> norm_num [Real.le_sqrt, Real.sqrt_le_iff]

run_elab do
  let prepared ← Finite.prepare q(∀ x : ℝ,
    x ^ 2 + Real.pi - Real.sqrt (Real.sqrt 2) > 0)
  let some evidence := prepared.coefficients.find? fun e =>
      e.source == q(Real.sqrt (Real.sqrt 2)) |
    throwError "missing whole registered-root enclosure"
  unless evidence.observations.map (·.declaration) == #[``outerRegistration] do
    throwError "whole-subject registration did not precede the inner provider"
  if ← Hex.RCF.ProofEvidence.contains evidence.proof.getAppFn.constName!
      (fun e => e.isConstOf ``CommonPresentation.checkRoot_sound) then
    throwError "whole registered root invoked exact algebraic replay"
  let certificate ← Finite.build prepared
  let _ ← Finite.check prepared.source certificate

@[rcf_constant] def fourRegistration : Registration (4 : ℝ) where
  version := 1
  approximation _ := Hex.OrderedFn.Oracle.Bounds.singleton 4
  containment _ _ := by
    norm_num [Hex.OrderedFn.Oracle.Contains, Hex.OrderedFn.Oracle.Bounds.singleton]

run_elab do
  let prepared ← Finite.prepare q(∀ x : ℝ, x ^ 2 + Real.pi + Real.sqrt 4 > 0)
  let some evidence := prepared.coefficients.find? fun e => e.source == q(Real.sqrt 4) |
    throwError "missing rational-root enclosure with registered radicand"
  unless evidence.bounds.lower == 2 && evidence.bounds.upper == 2 &&
      evidence.observations.map (·.declaration) == #[``fourRegistration] do
    throwError "registered rational radicand lost singleton bounds or observation"
  let certificate ← Finite.build prepared
  let _ ← Finite.check prepared.source certificate

-- A coarse provider for a rational radicand does not widen the root: the
-- radicand's exact value is used and the provider claim is still observed.
@[rcf_constant] def threeRegistration : Registration (3 : ℝ) where
  version := 1
  approximation _ := ⟨0, 100, by decide⟩
  containment _ _ := by norm_num [Hex.OrderedFn.Oracle.Contains]

theorem pi_coarse_radicand : ∀ x : ℝ, x ^ 2 + Real.pi - Real.sqrt 3 > 0 := by rcf

-- The exponent `1 / 3` mentions the registered `3`, whose claim is observed with the
-- base's.
theorem cubeRootPiObserved : ∀ x : ℝ, x ^ 2 + Real.pi ^ (1 / 3 : ℝ) > 0 := by rcf

run_elab do
  let prepared ← Finite.prepare q(∀ x : ℝ, x ^ 2 + Real.pi - Real.sqrt 3 > 0)
  let some evidence := prepared.coefficients.find? fun e => e.source == q(Real.sqrt 3) |
    throwError "missing rational-root enclosure with a coarse radicand provider"
  -- Outward rounding moves each endpoint by at most one grid step.
  unless evidence.bounds.upper - evidence.bounds.lower ≤ prepared.request / 2 &&
      evidence.observations.map (·.declaration) == #[``threeRegistration] do
    throwError "coarse radicand provider widened the root or lost its observation: \
      {evidence.bounds.lower}, {evidence.bounds.upper}, \
      {evidence.observations.map (·.declaration)}"
  let certificate ← Finite.build prepared
  let _ ← Finite.check prepared.source certificate

end Hex.RCF.MixedConstants

/-- info: 'Hex.RCF.MixedConstants.pi_coarse_radicand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.MixedConstants.pi_coarse_radicand
