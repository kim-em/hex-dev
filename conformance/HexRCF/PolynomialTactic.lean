/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import HexRealCoefficients.Basic
public meta import HexRealCoefficients.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public section

set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Hex.RCF.PolynomialTactic
open RealCoefficients Hex.OrderedFn.Oracle

/-- Caller-supplied fixed bounds; no requested-width or convergence claim. -/
@[expose] def bounds : Bounds :=
  ⟨mkRat 314159265358979323846 100000000000000000000,
    mkRat 314159265358979323847 100000000000000000000, by decide⟩

@[expose] def registration : Registration Real.pi where
  version := 1
  approximation _ := bounds
  containment _ _ := by
    have lower := Real.pi_gt_d20.le
    have upper := Real.pi_lt_d20.le
    norm_num at lower upper
    norm_num [Contains, bounds, mkRat]
    exact ⟨lower, upper⟩

attribute [rcf_constant] registration

/-- The ordinary tactic constructs and checks the complete polynomial cells. -/
theorem root : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by
  rcf

theorem repeated : ∃ x : ℝ, (x ^ 2 - Real.pi) ^ 2 = 0 ∧ 1 < x ∧ x < 2 := by
  rcf

theorem interval : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = Real.pi := by
  rcf

-- `√2` is enclosed from its exact radicand at each request (`Contains.sqrt`).
theorem mixed : ∃ x : ℝ, x ^ 2 = Real.pi + Real.sqrt 2 ∧ 2 < x ∧ x < 3 := by rcf

-- At those bounds the cells settle a false verdict.
/-- error: rcf: real-coefficient statement is false -/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 = Real.pi + Real.sqrt 2 ∧ 2 < x ∧ x < 21 / 10 := by rcf

-- Atoms `a * x + b` with rational `a` and `b` are decided at their rational
-- roots, outside the carrier of the other atoms (`LinearAtoms`). Here that
-- carrier `x ^ 4 + π` has no real root, and `x - 1` and `x - 2` repeat.
theorem linearNoRoot : ∀ x : ℝ, x ^ 4 + Real.pi > 0 ∨ x < 1 := by rcf
theorem linearRepeated : ∀ x : ℝ, x ≤ 1 ∨ 2 < x ∨ x ^ 4 + Real.pi > 4 ∨ x < 1 := by rcf
-- Direct containment has no disjunction case, so a universal disjunction with
-- linear atoms beside a quadratic atom goes to the split.
theorem linearDisjunction :
    ∀ x : ℝ, x ^ 2 - Real.pi > 0 ∨ x < 2 ∨ x = 1 / 7 ∨ x = 8 / 7 := by rcf
-- A let-bound equation for `a` proved from contradictory hypotheses does not make
-- `a` a coefficient: source preparation does not admit the goal.
/--
error: rcf: symbolic or non-rational coefficient
  Real.pi
-/
#guard_msgs in
example (a b : ℝ) (h₁ : b ≤ 0) (h₂ : 0 < b) :
    ∀ x : ℝ, x ^ 2 - Real.pi + a > 0 ∨ x < 0 := by
  let ha : a = 0 := False.elim ((not_lt_of_ge h₁) h₂)
  rcf
-- The carrier root `2` is a rational point, so bisection cannot separate them
-- and the carrier of all atoms is used.
theorem linearShared : ∃ x : ℝ, (x - 2) * (x ^ 2 - Real.pi) = 0 ∧ 3 / 2 < x ∧ x ≤ 2 := by rcf
/-- error: rcf: real-coefficient statement is false -/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 2 < x := by rcf

/-- `π` under another name, with a provider that repeats a useless bound for
the first two requests and improves only from the third, `2⁻¹⁶`. -/
@[irreducible] noncomputable def late : ℝ := Real.pi

@[expose] def lateBounds (δ : Rat) : Bounds :=
  if δ < 1 / 2 ^ 8 then ⟨3, 4, by decide⟩ else ⟨-4, 4, by decide⟩

@[rcf_constant] def lateRegistration : Registration late where
  version := 1
  approximation := lateBounds
  containment δ _ := by
    have lower := Real.pi_gt_three.le
    have upper := Real.pi_le_four
    unfold lateBounds
    split <;> norm_num [Contains, late] <;> constructor <;> linarith

-- Repeated bounds skip a rebuild but do not stop refinement.
theorem lateSquare : ∀ x : ℝ, x ^ 2 + late > 0 := by rcf

-- An unresolved divisor guard is retried at the next request.
theorem lateInverse : ∀ x : ℝ, x ^ 2 + 1 / late > 0 := by rcf

/-- `1` under another name, with a provider that returns the exact singleton
from the third request, `2⁻¹⁶`. -/
@[irreducible] noncomputable def unit : ℝ := 1

@[expose] def unitBounds (δ : Rat) : Bounds :=
  if δ < 1 / 2 ^ 8 then .singleton 1 else ⟨0, 2, by decide⟩

@[rcf_constant] def unitRegistration : Registration unit where
  version := 1
  approximation := unitBounds
  containment δ _ := by
    unfold unitBounds
    split <;> norm_num [Contains, Bounds.singleton, unit]

-- The cells' remainder chain has an element unresolved at the first requests
-- that no algebraic coefficient shows to be zero, so refinement continues to
-- the singleton bounds.
theorem unitQuartic : ∃ x : ℝ, x ^ 4 - 2 * x ^ 2 + unit < 1 / 100 := by rcf

-- `2 ^ (1 / 3)` and `3 ^ (1 / 3)` are each enclosed once per goal, outside
-- every attempt's transaction. These proofs use those enclosures after the
-- failed requests before `2⁻¹⁶` are restored, and after the original target is
-- restored for a reduced one (`sharedReduced`, where `c * c * c - 2` becomes
-- `0` but `c` remains); a lost auxiliary would leave the proof referring to an
-- unknown declaration, which the kernel rejects.
theorem sharedLate : ∀ x : ℝ, x ^ 2 + late * (2 : ℝ) ^ (1 / 3 : ℝ) > 0 := by rcf
theorem sharedTwo : ∀ x : ℝ,
    x ^ 2 + late * (2 : ℝ) ^ (1 / 3 : ℝ) + late * (3 : ℝ) ^ (1 / 3 : ℝ) > 0 := by rcf
theorem sharedReduced : ∀ x : ℝ, x ^ 2 + (2 : ℝ) ^ (1 / 3 : ℝ) * (Real.pi *
    ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) - 2)) ≥ 0 := by rcf
-- A square root of a rational is not shared: its enclosure from the exact
-- radicand is cheap, so each request rounds it to that request's grid.
theorem directLate : ∀ x : ℝ, x ^ 2 + late * Real.sqrt 2 > 0 := by rcf

-- `2 * π` and `π ^ 2` share `π`, so they are polynomials in one coordinate and
-- the discriminant of this tangent quadratic is formally zero.
theorem tangent : ∀ x : ℝ, x ^ 2 - 2 * Real.pi * x + Real.pi ^ 2 ≥ 0 := by rcf
theorem shared : ∃ x : ℝ, x ^ 2 = 2 * Real.pi ∧ x ^ 4 = 4 * Real.pi ^ 2 ∧ 0 < x := by rcf
-- `√π` is enclosed from `π`'s bounds.
theorem sqrtRoot : ∃ x : ℝ, x ^ 2 = Real.sqrt Real.pi ∧ 1 < x ∧ x < 2 := by rcf

-- A rational tangent such as `x ^ 2` keeps direct bounds.
theorem rationalTangent : ∀ x : ℝ, x ^ 2 ≥ 0 ∧ late ≤ 4 := by rcf
-- Maximal coordinates are tried first, so goals that need the bounds of a
-- whole subterm keep them even when a registered subject is shared.
theorem wholeBounds : ∀ x : ℝ, x ^ 2 + Real.pi ^ 8 > 1 ∧ x + Real.pi > x := by rcf
theorem wholeSign : ∀ x : ℝ, x ^ 4 ≥ 0 ∧ (late - 3) ^ 2 + 1 > 0 ∧ late > 0 := by rcf
-- An explicit square with a coordinate leading coefficient keeps direct bounds.
theorem explicitSquare : ∀ x : ℝ, (x * late) ^ 2 ≥ 0 ∧ late ≤ 4 := by rcf

/-- A registered constant far below `2⁻⁶⁴`. -/
@[irreducible] noncomputable def tiny : ℝ := 1 / 2 ^ 130

@[expose] def tinyBounds (_ : Rat) : Bounds := .singleton (1 / 2 ^ 130)

@[rcf_constant] def tinyRegistration : Registration tiny where
  version := 1
  approximation := tinyBounds
  containment _ _ := by
    unfold tinyBounds
    norm_num [Contains, Bounds.singleton, tiny]

-- `√tiny = 2⁻⁶⁵` keeps a positive lower bound, so the divisor guard holds.
theorem tinyRoot : ∀ x : ℝ, x ^ 2 + 1 / Real.sqrt tiny > 0 := by rcf
@[irreducible] noncomputable def large : ℝ := 2 ^ 32

@[expose] def largeBounds (_ : Rat) : Bounds := .singleton (2 ^ 32)

@[rcf_constant] def largeRegistration : Registration large where
  version := 1
  approximation := largeBounds
  containment _ _ := by
    unfold largeBounds
    norm_num [Contains, Bounds.singleton, large]

-- A tangent the maximal pass proves directly keeps that route: the tangent
-- rule applies only to the extended pass.
theorem largeSquare : ∀ x : ℝ, (x - large) ^ 2 ≥ 0 := by rcf
-- After the original target fails, a closed algebraic subterm with a rational
-- value is reduced to it, so these signs are exact rather than enclosed.
theorem rationalFactor : ∀ x : ℝ, x ^ 2 + Real.pi * (Real.sqrt 2 * Real.sqrt 2 - 2) ≥ 0 := by
  rcf
theorem rationalCancel : ∀ x : ℝ,
    x ^ 2 + Real.pi + Real.sqrt 2 * Real.sqrt 2 - 2 - Real.pi ≥ 0 := by rcf
theorem rationalZero : ∀ x : ℝ,
    x ^ 2 + (Real.sqrt 2 * Real.sqrt 3 - Real.sqrt 6) * Real.pi ≥ 0 := by rcf
-- With `√2 * √2` reduced to `2`, the split pass sees a formal tangent.
theorem algebraicTangent : ∀ x : ℝ,
    x ^ 2 - 2 * Real.pi * x + Real.pi ^ 2 + Real.sqrt 2 * Real.sqrt 2 - 2 ≥ 0 := by rcf
-- Coefficients of a comparison with rational values are used even when they
-- only appear after polynomial arithmetic: `√2 * √2 = 2` and `√2 * √3 = √6`
-- here are coefficients of `π`, and `(x + √2) ^ 2` expands to `x ^ 2 + 2`.
theorem relationProduct : ∀ x : ℝ,
    x ^ 2 + Real.pi * Real.sqrt 2 * Real.sqrt 2 - 2 * Real.pi ≥ 0 := by rcf
theorem relationCross : ∀ x : ℝ,
    x ^ 2 + Real.pi * Real.sqrt 2 * Real.sqrt 3 - Real.pi * Real.sqrt 6 ≥ 0 := by rcf
theorem relationExpand : ∀ x : ℝ,
    (x + Real.sqrt 2) ^ 2 - 2 * Real.sqrt 2 * x - 2 + Real.pi ≥ Real.pi := by rcf
theorem relationResidue : ∀ x : ℝ,
    x ^ 2 + Real.pi * Real.sqrt 2 * Real.sqrt 2 - Real.pi + 1 > 0 := by rcf
theorem relationImplication : ∀ x : ℝ, x > 0 →
    x * Real.sqrt 2 * Real.sqrt 2 + Real.pi > 0 := by rcf
theorem relationWitness : ∃ x : ℝ, x * Real.sqrt 2 * Real.sqrt 2 = 2 * Real.pi := by rcf
-- An opaque registered subject, division by a rational literal and a vacuous
-- quantifier are collected the same way.
theorem relationOpaque : ∀ x : ℝ,
    x ^ 2 + late * Real.sqrt 2 * Real.sqrt 2 - 2 * late ≥ 0 := by rcf
-- An unregistered closed non-algebraic leaf is an opaque monomial, not part of
-- an algebraic coefficient, so the coefficient `√2 * √2 - 2` of `sin 1` is zero.
open Lean Meta Qq in
run_meta do
  let target := q(∀ x : ℝ,
    x ^ 2 + Real.sin 1 * (Real.sqrt 2 * Real.sqrt 2) - 2 * Real.sin 1 ≥ 0)
  let some (reduced, back) ← Relations.reduce? #[] target |
    throwError "the coefficient of an opaque leaf was not reduced"
  if (reduced.find? fun e => e.isConstOf ``Real.sqrt || e.isConstOf ``Real.sin).isSome then
    throwError "reduced target kept the cancelled monomial: {reduced}"
  let proof ← back (← mkFreshExprMVar reduced)
  unless ← isDefEq (← inferType proof) target do
    throwError "reduced target is not mapped back to the original"
-- A real power is a closed leaf: `sin 1 ^ (1 / 2)` is opaque, and
-- `2 ^ (1 / 3)` is algebraic, so `(2 ^ (1 / 3)) ^ 3 - 2` is the zero coefficient.
open Lean Meta Qq in
run_meta do
  for target in #[
      q(∀ x : ℝ, x ^ 2 + Real.sin 1 ^ (1 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) -
        2 * Real.sin 1 ^ (1 / 2 : ℝ) ≥ 0),
      q(∀ x : ℝ, x ^ 2 + Real.sin 1 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 - 2 * Real.sin 1 ≥ 0)] do
    let some (reduced, back) ← Relations.reduce? #[] target |
      throwError "a real-power leaf was not collected: {target}"
    if (reduced.find? fun e => e.isConstOf ``Real.sin || e.isConstOf ``Real.sqrt ||
        e.isConstOf ``Real.rpow).isSome then
      throwError "reduced target kept the cancelled monomial: {reduced}"
    let proof ← back (← mkFreshExprMVar reduced)
    unless ← isDefEq (← inferType proof) target do
      throwError "reduced target is not mapped back to the original"
-- A real power of a negative base has no signed-root reading, so it is an
-- opaque atom: it cancels formally, and the coefficient `√2 * √2 - 2` of the
-- monomial `(-√2) ^ (1 / 2)` is reduced, rather than read with a value.
open Lean Meta Qq in
run_meta do
  let p : Q(ℝ) := q((-Real.sqrt 2) ^ (1 / 2 : ℝ))
  for target in #[
      q(∀ x : ℝ, x ^ 2 + x * Real.pi * Real.sqrt 2 * Real.sqrt 2 - 2 * x * Real.pi +
        x * $p - x * $p ≥ 0),
      q(∀ x : ℝ, x ^ 2 + $p * (Real.sqrt 2 * Real.sqrt 2) - 2 * $p ≥ 0)] do
    let some (reduced, back) ← Relations.reduce? (← Registration.candidates) target |
      throwError "a negative-base real power was not collected as an opaque atom: {target}"
    if (reduced.find? fun e => e == p || e.isConstOf ``Real.pi ||
        e.isConstOf ``Real.sqrt).isSome then
      throwError "reduced target kept a cancelled monomial: {reduced}"
    let proof ← back (← mkFreshExprMVar reduced)
    unless ← isDefEq (← inferType proof) target do
      throwError "reduced target is not mapped back to the original"
-- The bit guard of rational recognition is an error on direct collection: a
-- root degree `((2 ^ 64) ^ 64 …) ^ 64` is never evaluated.
open Lean Meta Qq in
run_meta do
  let ratCast : Q(ℝ) := q(RatCast.ratCast (2 : ℚ))
  let negative : Q(ℝ) := q(IntCast.intCast (Int.negOfNat 2))
  let quotient : Q(ℝ) := q(RatCast.ratCast (mkRat 2 1))
  for two in #[q((2 : ℝ)), ratCast, negative, quotient] do
    let b : Q(ℝ) := q((((((($two ^ 64) ^ 64) ^ 64) ^ 64) ^ 64) ^ 64) ^ 64)
    let target := q(∀ x : ℝ, x ^ 2 + (2 : ℝ) ^ (1 / $b) ≥ 0)
    let outcome ← try
        discard <| Relations.reduce? #[] target
        pure none
      catch error => pure (some (← error.toMessageData.toString))
    let some message := outcome | throwError "an oversized root degree was collected"
    unless message.startsWith
        "rcf: coefficient bits (uninterruptible-evaluation guard) exceeded" do
      throwError "an oversized root degree gave another error: {message}"
    -- Exact-syntax classification never evaluates it, so it is not exact syntax.
    if ← Registration.exactSyntax q((2 : ℝ) ^ (1 / $b)) then
      throwError "an oversized root degree was read as exact syntax"
  -- A root degree with a head the bit bound does not model is not evaluated.
  let choose : Q(ℝ) := q(((Nat.choose 100000 50000 : ℕ) : ℝ))
  if ← Registration.exactSyntax q((2 : ℝ) ^ (1 / $choose)) then
    throwError "an unmodelled root degree was read as exact syntax"
  -- `√4` is a head the bit bound does not model, so `2 ^ (1 / √4)` is not exact
  -- syntax although its value is `√2`: it stays an opaque atom, and
  -- `2 ^ (1 / √4) - √2` is not cancelled, unlike `2 ^ (1 / 2) - √2`.
  let p : Q(ℝ) := q((2 : ℝ) ^ (1 / Real.sqrt 4))
  if ← Registration.exactSyntax p then
    throwError "a root degree with an unmodelled head was read as exact syntax"
  if (← Relations.reduce? #[] q(∀ x : ℝ, x ^ 2 + $p - Real.sqrt 2 ≥ 0)).isSome then
    throwError "a root degree with an unmodelled head was read with a value"
  let some (reduced, _) ← Relations.reduce? #[]
      q(∀ x : ℝ, x ^ 2 + (2 : ℝ) ^ (1 / (2 : ℝ)) - Real.sqrt 2 ≥ 0) |
    throwError "an exact root degree was not reduced"
  if (reduced.find? fun e => e.isConstOf ``Real.sqrt || e.isConstOf ``Real.rpow).isSome then
    throwError "an exact root degree was not cancelled: {reduced}"

/-- A registered constant whose provider cannot be evaluated. -/
@[irreducible] noncomputable def unevaluated : ℝ := 1

@[expose] noncomputable def unevaluatedBounds (_ : Rat) : Bounds := .singleton 1

@[rcf_constant] noncomputable def unevaluatedRegistration : Registration unevaluated where
  version := 1
  approximation := unevaluatedBounds
  containment _ _ := by
    unfold unevaluatedBounds
    norm_num [Contains, Bounds.singleton, unevaluated]

-- A provider whose approximation fails fails every request, so the reduced
-- targets are still tried: the coefficient `√2 * √2 - 2` of the subject is
-- zero, and the reduced target has no registered subject.
theorem relationUnevaluated : ∀ x : ℝ,
    x ^ 2 + unevaluated * (Real.sqrt 2 * Real.sqrt 2 - 2) + 1 > 0 := by rcf

/-- A registered constant whose provider version the kernel cannot read. -/
@[irreducible] noncomputable def unversioned : ℝ := 1

/-- Opaque to the kernel; evaluation reads its default. -/
opaque unknownVersion : Nat

@[expose] def unversionedBounds (_ : Rat) : Bounds := .singleton 1

@[rcf_constant] def unversionedRegistration : Registration unversioned where
  version := unknownVersion
  approximation := unversionedBounds
  containment _ _ := by
    unfold unversionedBounds
    norm_num [Contains, Bounds.singleton, unversioned]

-- A validation failure of the certificate is not a failed provider request: it
-- stands, although the reduced target of `relationUnevaluated`'s shape would prove
-- the goal.
/-- error: rcf: finite certificate has a stale provider version -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + unversioned * (Real.sqrt 2 * Real.sqrt 2 - 2) + 1 > 0 := by rcf

-- A comparison beyond a collection bound is kept, and `reduceLimit?` names the first
-- bound that declined it; at the bound it is reduced with no bound named. The monomial
-- `π · √2 ^ 2 · x ^ 61` has degree 64, the coefficient `2 ^ 4097 - 2` has `Nat.log2`
-- 4096 and `2 ^ 4097` has 4097, and `(x + π) ^ 15 * (x + π) ^ 31` multiplies 16 by 32
-- terms, `(x + π) ^ 18 * (x + π) ^ 26` 19 by 27.
open Lean Meta Qq in
run_meta do
  let p : Q(ℝ) := q(Real.pi * Real.sqrt 2 * Real.sqrt 2)
  let numeral (n : Nat) : MetaM Q(ℝ) := mkNumeral (mkConst ``Real) n
  let (a, b) := (← numeral (2 ^ 4096 - 1), ← numeral (2 ^ 4097 - 2))
  let (c, d) := (← numeral (2 ^ 4096), ← numeral (2 ^ 4097))
  let cases : Array (Q(Prop) × Q(Prop) × String) := #[
    (q(∀ x : ℝ, x ^ 2 + $p * x ^ 61 - 2 * Real.pi * x ^ 61 ≥ 0),
      q(∀ x : ℝ, x ^ 2 + $p * x ^ 62 - 2 * Real.pi * x ^ 62 ≥ 0),
      "collected exponent (Relations.maxExponent) exceeded: limit 64, requested 65"),
    (q(∀ x : ℝ, x ^ 2 + $a * $p - $b * Real.pi ≥ 0),
      q(∀ x : ℝ, x ^ 2 + $c * $p - $d * Real.pi ≥ 0),
      "coefficient bits (Relations.maxBits) exceeded: limit 4096, requested 4097"),
    (q(∀ x : ℝ, (x + Real.pi) ^ 15 * (x + Real.pi) ^ 31 + $p - 2 * Real.pi ≥ 0),
      q(∀ x : ℝ, (x + Real.pi) ^ 18 * (x + Real.pi) ^ 26 + $p - 2 * Real.pi ≥ 0),
      "collected terms (Relations.maxTerms) exceeded: limit 512, requested 513")]
  for (within, beyond, expected) in cases do
    let (result, limit) ← Relations.reduceLimit? (← Registration.candidates) within
    if result.isNone then throwError "a comparison at a collection bound was not reduced: {within}"
    if let some l := limit then throwError "a bound was named at the bound: {l.describe}"
    let (result, limit) ← Relations.reduceLimit? (← Registration.candidates) beyond
    if result.isSome then throwError "a comparison beyond a collection bound was reduced"
    let some l := limit | throwError "no bound was named beyond it: {expected}"
    unless l.describe == expected do throwError "another bound was named: {l.describe}"
  -- A bound met by an optional attempt is not named when the comparison is rewritten:
  -- the quartic's remainder `2 ^ 4097` is beyond `maxBits` for the inner square, and is
  -- kept as a constant.
  let target := q(∀ x : ℝ, x ^ 4 + $c * Real.sqrt 2 * Real.sqrt 2 ≥ 0)
  let (result, limit) ← Relations.reduceLimit? #[] target (complete := true)
  if result.isNone then throwError "the quartic with a constant remainder was not rewritten"
  if let some l := limit then
    throwError "a bound was named for a rewritten comparison: {l.describe}"
-- When the handler then fails, its error names the bound on a final line.
/--
error: rcf: remainder-chain work 141854045760 of one pseudo-division exceeds the limit 10000000000
rcf: the extended pass failed: rcf: remainder-chain work 302727164400 of one pseudo-division exceeds the limit 10000000000
the coefficient rewrite was declined: collected exponent (Relations.maxExponent) exceeded: limit 64, requested 65
-/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 2 + Real.pi * Real.sqrt 2 * Real.sqrt 2 * x ^ 62 - 2 * Real.pi * x ^ 62 ≥ 0 := by rcf
theorem relationHalf : ∀ x : ℝ,
    x ^ 2 + Real.pi * Real.sqrt 2 * Real.sqrt 2 / 2 - Real.pi ≥ 0 := by rcf
theorem relationVacuous : ∀ _ : ℝ,
    Real.pi * Real.sqrt 2 * Real.sqrt 2 = 2 * Real.pi := by rcf
-- A quadratic inequality whose relation links coefficients of different
-- monomials is rewritten to its completed square: in the tangent
-- `x² - 2√2πx + 2π² = (x - √2π)²` the residue `(2 - (√2)²)π²` is zero.
theorem squareTangent : ∀ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 ≥ 0 := by rcf
-- Before that rewrite, the extended pass's cells fail at every request: the
-- remainder chain of `x² - 2√2πx + 2π²` and its derivative ends in a constant
-- with the exactly zero coefficient `8 - 4(√2)²`, a repeated root that no
-- certificate can avoid, so once direct containment fails too the pass stops after
-- its first request. The
-- atom `x² - 2√2πx + 2π² - 1/100` of `nearTangent` has simple roots, so its
-- passes are not stopped.
theorem nearTangent : ∃ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 < 1 / 100 := by rcf
theorem squareMirror : ∀ x : ℝ,
    -x ^ 2 + 2 * Real.sqrt 2 * Real.pi * x - 2 * Real.pi ^ 2 ≤ 0 := by rcf
theorem squareStrict : ∀ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 + Real.pi - 3 > 0 := by rcf
theorem squareScaled : ∀ x : ℝ,
    2 * x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + Real.pi ^ 2 + 1 > 0 := by rcf
theorem squareProduct : ∀ x : ℝ,
    x * (x - Real.sqrt 3 * Real.pi) ≥ -(3 / 4) * Real.pi ^ 2 := by rcf
-- The residue `2π + 1 - π²/4` of `(x - π/2)²` needs `√2 * √2 = 2` and is
-- then positive by enclosure.
theorem squareResidue : ∀ x : ℝ,
    x ^ 2 + Real.pi * Real.sqrt 2 * Real.sqrt 2 - Real.pi * x + 1 > 0 := by rcf
-- Equalities, disequalities and existential targets are completed the same way.
theorem squareRoot : ∃ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 = 0 := by rcf
theorem squareBelow : ∃ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 3 * Real.pi * x + 3 * Real.pi ^ 2 ≤ 0 := by rcf
theorem squareDistinct : ∀ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 + Real.pi - 3 ≠ 0 := by rcf
theorem squareEquation : ∀ x : ℝ,
    x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 = 0 →
      x = Real.sqrt 2 * Real.pi := by rcf
-- A quartic difference is completed twice: `A (x² + a x)²` matches the two
-- leading terms and its quadratic remainder is completed in turn.
theorem quarticSquare : ∀ x : ℝ,
    x ^ 4 - 2 * Real.sqrt 2 * Real.pi * x ^ 3 + 2 * Real.pi ^ 2 * x ^ 2 ≥ 0 := by rcf
theorem quarticProduct : ∀ x : ℝ,
    (x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2) * (x ^ 2 + 1) ≥ 0 := by rcf
theorem quarticRoot : ∃ x : ℝ,
    (x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2) * (x ^ 2 + 1) = 0 := by rcf
-- The second square has a zero residue; this existential is true at `x = 0`.
theorem quarticBelow : ∃ x : ℝ,
    (x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2) * (x ^ 2 - 1) < 0 := by rcf
-- A completed square with a zero residue and a false verdict: the cells refute
-- the reduced target, and its false verdict is reported for the original,
-- whose bounds alone cannot settle `(√2)² = 2`.
/-- error: rcf: real-coefficient statement is false -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 > 0 := by rcf
-- Checks that a reduced-target retry that exhausts the shared heartbeat counter stops
-- the retries with its note. Probed `maxHeartbeats` from 5 to 16000 report Lean's
-- timeout, 20000 to 40000 this note, and 44000 and up refute the goal.
/-- rcf: a reduced-target retry ran out of heartbeats -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 28000 in
example : ∀ x : ℝ, x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 > 0 := by rcf
-- Checks that the reported failure is the true-verdict replay's depth diagnostic.
-- The provider's bounds are fixed, so only the first request builds and replays;
-- the later ones repeat its bounds and are skipped. Probed depths 56 to 100 give
-- this message; 48 fails before replay, and 112 proves the goal.
/-- error: rcf: replay of a true verdict reached the maximum recursion depth -/
#guard_msgs (substring := true) in
set_option maxRecDepth 72 in
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf
/-- error: rcf: real-coefficient statement is false -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 ≠ 0 := by rcf
/-- error: rcf: real-coefficient statement is false -/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 - 2 * Real.sqrt 2 * Real.pi * x + 2 * Real.pi ^ 2 < 0 := by rcf
/-- error: rcf: real-coefficient statement is false -/
#guard_msgs in
example : ∀ x : ℝ,
    x ^ 4 - 2 * Real.sqrt 2 * Real.pi * x ^ 3 + 2 * Real.pi ^ 2 * x ^ 2 > 0 := by rcf
-- An original divisor blocks the rewrite, so the original diagnostic stands.
/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi * Real.sqrt 2 * Real.sqrt 2 - 2 * Real.pi +
    0 / (Real.sqrt 2 * Real.sqrt 2 - 2 + 1 / 10 ^ 60) ≥ 0 := by rcf
-- `√(π - 4) = 0`: the root of a nonpositive radicand bound is exactly zero.
/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / Real.sqrt (Real.pi - 4) ≥ 0 := by rcf

-- An implication does not hide its nonlinear equation from method selection.
theorem implication : ∃ x : ℝ, True → x ^ 2 = Real.pi := by
  rcf

-- The designated witness `π` fails this inequality, so cells choose a sample.
theorem below : ∃ x : ℝ, x ^ 2 < Real.pi - 3 := by rcf
theorem product : ∃ x : ℝ, x ^ 2 - Real.pi * x < 0 := by rcf

-- `π ^ 2` is one coefficient; the strict tie at `x = π` is syntactic.
theorem tie : ∃ x : ℝ, x ^ 2 < Real.pi ^ 2 := by rcf

theorem nonnegative : ∀ x : ℝ, (x ^ 2 - Real.pi) ^ 2 ≥ 0 := by rcf

/-- error: rcf: real-coefficient statement is false -/
#guard_msgs in
example : ∀ x : ℝ, (x ^ 2 - Real.pi) ^ 2 < 0 := by rcf

/-- error: rcf: polynomial root isolation remains unresolved with the current search limits and coefficient bounds -/
#guard_msgs in
set_option rcf.algebraic.directDepth 0 in
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf

-- The Fujiwara fallback proposes root intervals, but bounds this wide cannot
-- certify the atom queries.
@[irreducible] noncomputable def wide : ℝ := Real.pi
@[expose] def wideBounds : Bounds := ⟨1, 2 ^ 62, by decide⟩
@[rcf_constant, expose] def wideRegistration : Registration wide where
  version := 1
  approximation _ := wideBounds
  containment _ _ := by
    norm_num only [Contains, wideBounds, wide, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    constructor
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_lt_four]

/-- error: rcf: polynomial query production remains unresolved -/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 = wide ∧ 1 < x ∧ x < 2 := by rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 0 / (Real.pi - Real.pi) = 0 := by rcf

-- The same subterm inside an original divisor keeps its guard and diagnostic:
-- only the factor of `π` is reduced. Reducing the divisor too would make it the
-- positive rational `10⁻⁶⁰` and the goal would prove.
/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.pi * (Real.sqrt 2 * Real.sqrt 2 - 2) +
    0 / (Real.sqrt 2 * Real.sqrt 2 - 2 + 1 / 10 ^ 60) ≥ 0 := by rcf

-- A broad whole-subject provider for `2 * π` does not displace the original
-- route: the factors of `(√2 * √2) * π` are enclosed separately before any
-- rational reduction would turn it into `2 * π`. Registered last, so earlier
-- goals do not see it.
@[expose] def doubleBounds : Bounds := ⟨-10, 10, by decide⟩
@[rcf_constant, expose] def doubleRegistration : Registration (2 * Real.pi) where
  version := 1
  approximation _ := doubleBounds
  containment _ _ := by
    norm_num only [Contains, doubleBounds, Rat.cast_neg, Rat.cast_ofNat]
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

theorem originalFirst : ∀ x : ℝ, x ^ 2 + (Real.sqrt 2 * Real.sqrt 2) * Real.pi > 0 := by rcf

-- A carrier division keeps its guard inside a registered subject. Bounds for
-- the carrier `1` contain zero, so the guard stays unresolved; reducing
-- `√2 * √2 - 2` to `0` turns the sum into the registered subject below.
@[expose] def carrierOneBounds : Bounds := ⟨0, 2, by decide⟩
@[rcf_constant, expose] def carrierOneRegistration :
    Registration (1 : RealAlgebraicNumber).toReal where
  version := 1
  approximation _ := carrierOneBounds
  containment _ _ := by
    norm_num [Contains, carrierOneBounds, RealAlgebraicNumber.one_toReal]

@[expose] def carrierSubjectBounds : Bounds := ⟨3, 4, by decide⟩
@[rcf_constant, expose] def carrierSubjectRegistration :
    Registration (Real.pi + (0 + (RealAlgebraicNumber.div 0 1).toReal)) where
  version := 1
  approximation _ := carrierSubjectBounds
  containment _ _ := by
    have h : (RealAlgebraicNumber.div 0 1).toReal = 0 := by
      change ((0 : RealAlgebraicNumber) / 1).toReal = 0
      simp
    norm_num [Contains, carrierSubjectBounds, h]
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (Real.pi + ((Real.sqrt 2 * Real.sqrt 2 - 2) +
    (RealAlgebraicNumber.div 0 1).toReal)) > 0 := by rcf

-- The same holds when another occurrence of that subject is already present,
-- and when the subject is reached through a local alias.
/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (Real.pi + ((Real.sqrt 2 * Real.sqrt 2 - 2) +
    (RealAlgebraicNumber.div 0 1).toReal)) +
    (Real.pi + (0 + (RealAlgebraicNumber.div 0 1).toReal)) > 0 := by rcf

/-- error: rcf: original closed divisor remains unresolved in supplied bounds -/
#guard_msgs in
example (p : ℝ) (hp : p = Real.pi) : ∀ x : ℝ, x ^ 2 + (p + ((Real.sqrt 2 * Real.sqrt 2 - 2) +
    (RealAlgebraicNumber.div 0 1).toReal)) > 0 := by rcf

#print axioms root
#print axioms repeated
#print axioms interval
#print axioms mixed
#print axioms lateSquare
#print axioms unitQuartic
#print axioms lateInverse
#print axioms tangent
#print axioms shared
#print axioms sqrtRoot
#print axioms rationalTangent
#print axioms wholeBounds
#print axioms wholeSign
#print axioms explicitSquare
#print axioms sharedLate
#print axioms sharedTwo
#print axioms sharedReduced
#print axioms directLate
#print axioms tinyRoot
#print axioms largeSquare
#print axioms rationalFactor
#print axioms rationalCancel
#print axioms rationalZero
#print axioms algebraicTangent
#print axioms relationProduct
#print axioms relationCross
#print axioms relationExpand
#print axioms relationResidue
#print axioms relationImplication
#print axioms relationWitness
#print axioms relationOpaque
#print axioms relationUnevaluated
#print axioms relationHalf
#print axioms relationVacuous
#print axioms squareTangent
#print axioms nearTangent
#print axioms squareMirror
#print axioms squareStrict
#print axioms squareScaled
#print axioms squareProduct
#print axioms squareResidue
#print axioms squareRoot
#print axioms squareBelow
#print axioms squareDistinct
#print axioms squareEquation
#print axioms quarticSquare
#print axioms quarticProduct
#print axioms quarticRoot
#print axioms quarticBelow
#print axioms originalFirst
#print axioms implication
#print axioms nonnegative
#print axioms below
#print axioms product
#print axioms tie
end Hex.RCF.PolynomialTactic
