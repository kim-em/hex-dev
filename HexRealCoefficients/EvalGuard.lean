/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealFormulaTheory.Reify.Arithmetic

/-!
# Uninterruptible-evaluation guards

Closed real coefficients are evaluated by compiled code: `RealAlgebraicNumber` values
(`FieldRuntime.evalReal`), fixed-field coordinates (`FieldCompile`) and rational enclosure
endpoints (`Finite`). A single `natPow`, root, product or inverse there is one uninterruptible
step: once it starts, neither `maxHeartbeats` nor cancellation stops it, so polling between
steps cannot bound it. These guards bound the steps named below before they run, and
decline by name. Inside caller-supplied definitions evaluated as written, fixed-field
powers and inverses are bounded and poll through `Hex.EvalLimit`
(`FieldRuntime.limited`); their other work is not bounded. A
declined coefficient falls through to the next path, as `(2 : ℝ) ^ (1 / 1000000 : ℝ)` does:
its root degree is declined here, and another method proves the goal without evaluating
that root.

- `exponent`: a natural-power exponent or root degree above `maxExponent` (64), in source
  real syntax and rational or `RealAlgebraicNumber` interpretation, where a power is one
  step. A power of a field element in fixed-field compilation or a `QAdjoin` payload has no
  exponent cap: `bits` and `work` bound each square and product of its binary powering.
- `nodes`: a coefficient tree of more than `maxNodes` (100000) nodes, counted with
  multiplicity, here and before a recognized root's arguments are evaluated
  (`CommonTactic`).
- `bits`: a computed value above `maxBits` (262144) numerator and denominator bits. Fixed-field
  compilation bounds every operand and result (`FieldCompile`), and so does the evaluation of
  a `QAdjoin` payload of `Coefficients.ofField` or `Selected.field` (`FieldCompile.payload`),
  whose subterms other than field arithmetic are evaluated as written and bounded once
  computed. Finite enclosures bound every endpoint and the operands of every interval product
  by the larger `maxEndpointBits` (2^24) (`Finite`). Closed rational
  arithmetic is bounded before it is evaluated, by the shared reifier's literal-power guard
  and coefficient-bit budget (`Hex.RealFormula.Reify.cleared`,
  `Coefficients.boundNumerator`).
- Field operation bits (`FieldCompile.fieldWorkLimit`, 2^23): a worst-case bound on a single
  fixed-field product or inverse, from its operands and the defining polynomial, checked
  before it runs, by `FieldCompile` and, for the squarings of compiled powers and compiled inverses during a native
  evaluation, by `Hex.EvalLimit`.

They are this adapter's own limits, not `Hex.Reflect` budget dimensions. Interruptible
`RealAlgebraicNumber` arithmetic, which would let them go, is issue #11407.
-/

public meta section

namespace Hex.RCF.RealCoefficients.EvalGuard

open Hex.RealFormula.Reify

/-- The largest literal power exponent or root degree of an evaluated coefficient. -/
def maxExponent : Nat := 64

/-- The largest tree of one evaluated coefficient, in arithmetic nodes plus the nodes of
its algebraic-number payloads. A shared subterm counts once per occurrence, since
evaluation follows the tree. -/
def maxNodes : Nat := 100000

/-- The name reported when `maxExponent` declines. -/
def exponentName : String := "coefficient exponent (uninterruptible-evaluation guard)"

/-- The name reported when `maxNodes` declines. -/
def nodesName : String := "coefficient tree nodes (uninterruptible-evaluation guard)"

/-- Decline a power exponent or root degree above `maxExponent`. -/
def exponent (n : Nat) : ReifyM Unit := do
  if n > maxExponent then abort (.exceeded exponentName maxExponent 0 n)

/-- Decline `requested` more nodes once `consumed` are in use, above `maxNodes`. -/
def nodes (consumed requested : Nat) : ReifyM Unit := do
  if consumed + requested > maxNodes then abort (.exceeded nodesName maxNodes consumed requested)

/-- The largest computed value, in numerator and denominator bits: the shared reifier's
default `coefficientBits` budget. -/
def maxBits : Nat := ({} : Config).ring.budget.coefficientBits

/-- The largest enclosure endpoint, in numerator and denominator bits. Exact interval powers
of a transcendental constant's enclosure prove goals with endpoints of several times
`maxBits`, so endpoints get a larger limit than field coordinates. -/
def maxEndpointBits : Nat := 2 ^ 24

/-- Poll for heartbeats and cancellation, then decline `requested` bits above `limit`.
Callers bound each operand before the native operation that uses it. -/
def bits (requested : Nat) (limit : Nat := maxBits) : Lean.Meta.MetaM Unit := do
  Lean.Core.checkSystem "rcf coefficient evaluation"
  if requested > limit then
    let exhausted : Hex.Reflect.BudgetExhausted :=
      { dimension := .coefficientBits, limit, consumed := 0, requested }
    Lean.throwError m!"rcf: {exhausted.toMessageData}"

end Hex.RCF.RealCoefficients.EvalGuard

namespace Hex.RCF.RealCoefficients

open Lean Meta

/-- Whether `exponent` is a natural-number exponent: its type is `ℕ` up to reducible
unfolding, so an exponent typed by `abbrev Count := ℕ` counts and one typed by an
ordinary `def` does not. Every natural-power test of this library uses it. -/
def isNatExponent (exponent : Expr) : MetaM Bool := do
  return (← whnfR (← inferType exponent)).isConstOf ``Nat

/-- Whether `exponent` is a real exponent: its type is `ℝ` up to reducible unfolding, by
the rule of `isNatExponent`, so an exponent typed by `abbrev R := ℝ` counts and one typed
by an ordinary `def` or by `id ℝ` does not. Every real-power recognition test of this
library uses it; `RationalRoot.isRealPower` admits more, only for bounded refusal. -/
def isRealExponent (exponent : Expr) : MetaM Bool := do
  return (← whnfR (← inferType exponent)).isConstOf ``Real

/-- The value of a natural literal exponent, read only when the numeral reduces to it: a
custom `OfNat` instance whose value differs from its index is not read, so the exponent
guard checks the exponent that evaluation uses. -/
def natExponent? (exponent : Expr) : MetaM (Option Nat) := do
  let some n ← getNatValue? exponent | return none
  unless ← withNewMCtxDepth (isDefEq exponent (mkRawNatLit n)) do return none
  return some n

end Hex.RCF.RealCoefficients
