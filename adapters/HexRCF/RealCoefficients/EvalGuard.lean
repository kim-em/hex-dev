/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealFormulaTheory.Reify.Arithmetic

/-!
# Uninterruptible-evaluation guards

A closed real coefficient is evaluated as a `RealAlgebraicNumber` by compiled code
(`FieldRuntime.evalReal`). A single `natPow`, root or `mul` there is the uninterruptible
unit: once it starts, neither `maxHeartbeats` nor cancellation stops it, so polling between
operations cannot bound it. These guards bound each unit before the value is built, and
decline by name. A declined coefficient falls through to the next path, as
`(2 : ℝ) ^ (1 / 1000000 : ℝ)` does: its root degree is declined here, and another
method proves the goal without evaluating that root.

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

end Hex.RCF.RealCoefficients.EvalGuard
