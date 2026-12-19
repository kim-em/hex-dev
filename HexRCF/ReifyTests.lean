/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module


public import HexRCF.Tactic

public section

namespace Hex.RCF

/-! # Quantifier shapes -/

example : ∀ x : ℝ, x ^ 2 ≥ 0 := by
  rcf

example : ∃ x : ℝ, x = 0 := by
  rcf

example : ∀ _x : ℝ, True := by
  rcf

example : ∃ _x : ℝ, True := by
  rcf

example : ∀ _x : ℝ, (1 : ℝ) > 0 := by
  rcf

example : ∀ x : ℝ, False → x = x := by
  rcf

example : (∀ x : ℝ, x ^ 2 ≥ 0) ∧ True := by
  constructor
  rcf
  trivial

example : ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 → x ≤ 1 := by
  rcf

example : ∃ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 ∧ x = 1 := by
  rcf

/-! # Comparisons, connectives, and rational normalization -/

example : ∀ x : ℝ,
    (x < 0 ∨ x ≥ 0) ∧ (x ≤ 0 ∨ x > 0) ∧ (x = 0 ∨ x ≠ 0) := by
  rcf

example : ∀ x : ℝ, ¬(x < 0 ∧ x ≥ 0) := by
  rcf

example : ∀ x : ℝ, 0 ≤ x → x ^ 3 + x ≥ 0 := by
  rcf

example : ∀ x : ℝ, 0 < x → x ^ 2 + 1 ≥ 2 * x := by
  rcf

example : ∀ x : ℝ, x ^ 2 ≤ 1 → x ^ 4 - x ^ 2 ≤ 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + (1 : ℝ) / 2 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 / 3 + 1 / 5 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + 2 * x + 2 ≠ 0 := by
  rcf

/-! # Reflective reification and its fallback -/

example : ∀ x : ℝ, (x + 1) ^ 2 / 4 - -(1 - x) * 2⁻¹ + 1 > 0 := by
  rcf

example : ∀ x : ℝ, x / (1 + 1) + 0 * x ^ 5 ≤ x / 2 := by
  rcf

example : ∀ x : ℝ, (x - 1) * (x + 1) = x ^ 2 - 1 := by
  rcf

example : ∀ x : ℝ, x ∈ Set.Ioc (-(1 : ℝ) / 2 + 0) (3 / 4 - 1 / 4) → x ≤ 1 / 2 := by
  rcf

-- Scientific literals are reflected, so the kernel checks them at any degree;
-- `rcf_ring` stops near degree 160.
example : ∀ x : ℝ, x ^ 2 + 0.5 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 - 1e3 + 1000.5 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 256 + 0.5 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 - 0.0 + -0.5 > -1 := by
  rcf

-- The reflected coefficient-bit guard bounds `10 ^ e` before computing it. A closed
-- value past it falls back to `norm_num` only if `norm_num` computes it, which it
-- does not past `exponentiation.threshold`; a power of a polynomial containing a
-- reflected literal is declined.
/-- error: rcf: reflected coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16384 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1e-5000 > 0 := by
  rcf

/-- error: rcf: reflected coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16384 -/
#guard_msgs in
example : ∀ x : ℝ, (x + 1e-2000) ^ 10 ≥ 0 := by
  rcf

-- A failed attempt's decline stands for the closed subterms around it.
/-- error: rcf: reflected coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16384 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + -(-(-1e-5000)) < 1 := by
  rcf

-- A closed endpoint past the reflected limit is computed by `norm_num`.
example : ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) (((4 : ℝ) ^ 128) ^ 128) → x > 0 := by
  rcf

-- `norm_num` computes a closed rational coefficient natively, so its bits are bounded
-- before it runs (issue #11662). A nest of powers, each exponent small, reaches
-- `2 ^ (2 ^ 30)` and is declined at once, where it ran past 150 s.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((((((2 : ℚ) ^ 64) ^ 64) ^ 64) ^ 64) ^ 64 : ℚ) > 0 := by
  rcf

-- A computed exponent under a sum is bounded through its own arithmetic.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((((2 : ℚ) ^ (2 ^ 30 : ℕ)) / 3 + 1 : ℚ) : ℝ) > 0 := by
  rcf

-- Every intermediate value is bounded, not only the result: `norm_num` computes the base
-- of a zero power before discarding it.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((((((2 : ℚ) ^ 64) ^ 64) ^ 64) ^ 64) ^ 64) ^ 0 > 0 := by
  rcf

-- The bound is the bit length of a numerator or denominator, as for the reflected
-- coefficient-bit budget: `2 ^ 262143` has 262144 bits and is computed, `2 ^ 262144`
-- is declined. Each exponent is at most `exponentiation.threshold`. Here the value is
-- cast from `ℚ` as a whole.
example : ∀ x : ℝ, x ^ 2 + ((((((2 : ℚ) ^ 27) ^ 7) ^ 19) ^ 73 : ℚ) : ℝ) > 0 := by
  rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (((((2 : ℚ) ^ 64) ^ 64) ^ 64 : ℚ) : ℝ) > 0 := by
  rcf

-- Ascribing `ℝ` to the `ℚ` power casts its leaf literal, which is reflected. A closed
-- value past the reflected limit is not reflected but computed by `norm_num`, so the
-- same bound applies (issue #11865), and to a power of a real numeral.
example : ∀ x : ℝ, x ^ 2 + (((((2 : ℚ) ^ 27) ^ 7) ^ 19) ^ 73 : ℝ) > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + (1 / (((((2 : ℚ) ^ 27) ^ 7) ^ 19) ^ 73) : ℝ) > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + ((((2 : ℝ) ^ 27) ^ 7) ^ 19) ^ 73 > 0 := by
  rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((((2 : ℚ) ^ 64) ^ 64) ^ 64 : ℝ) > 0 := by
  rcf

-- Denominators are bounded the same way.
example : ∀ x : ℝ, x ^ 2 + ((1 / (((((2 : ℚ) ^ 27) ^ 7) ^ 19) ^ 73) : ℚ) : ℝ) > 0 := by
  rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((1 / ((((2 : ℚ) ^ 64) ^ 64) ^ 64) : ℚ) : ℝ) > 0 := by
  rcf

-- A remainder is bounded by its operands, an applied lambda through its body,
-- and a real power by its root degree as well as its numerator: `norm_num` raises
-- the base to `q - 1` in a Newton step of a `q`-th root.
/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((((2 % 3 : ℕ) ^ 64) ^ 64) ^ 64 : ℕ) > 0 := by
  rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (fun _ : Unit => (((2 : ℝ) ^ 64) ^ 64) ^ 64) () > 0 := by
  rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (2 : ℝ) ^ (1 / (262146 : ℝ)) > 0 := by
  rcf

-- The same bound applies under an operation the bound does not model, before the
-- coefficient is offered to a handler: here no handler is installed.
/-- error: rcf: symbolic or non-rational coefficient
  √((((2 ^ 27) ^ 7) ^ 19) ^ 73) -/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt (((((2 : ℝ) ^ 27) ^ 7) ^ 19) ^ 73) > 0 := by
  rcf

/-- error: rcf: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262145 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt ((((2 : ℝ) ^ 64) ^ 64) ^ 64) > 0 := by
  rcf

-- Below the bound the coefficient is computed: `2 ^ 4096`, and powers of `1` at any
-- exponent.
example : ∀ x : ℝ, x ^ 2 + ((((2 : ℚ) ^ 64) ^ 64 : ℚ) : ℝ) > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + (((((1 : ℚ) ^ 64) ^ 64) ^ 64) ^ 64 : ℚ) > 0 := by
  rcf

-- Casts of natural, integer and rational literals are reflected at any degree.
example : ∀ x : ℝ, x ^ 256 + ((3 : ℕ) : ℝ) > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 256 + ((-3 : ℤ) : ℝ) + 4 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 256 + ((1 / 2 : ℚ) : ℝ) > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 256 + ((-1 / 2 : ℚ) : ℝ) + ((-(1 / 2) : ℚ) : ℝ) + 2 > 0 := by
  rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((0 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) + ((7 / 0 : ℚ) : ℝ) > 0 := by
  rcf

example : ∀ x : ℝ, x ∈ Set.Ioc ((1 / 2 : ℚ) : ℝ) 1 → x > 0 := by
  rcf

-- A cast of a rational expression that is not a literal is outside `RealExpr`;
-- the `norm_num` reifier handles it.
example : ∀ x : ℝ, x ^ 2 + ((2⁻¹ : ℚ) : ℝ) > 0 := by
  rcf

-- A parsed atom of degree 64, past the depth at which unfolding its trimmed
-- coefficient array in Meta used to exceed `maxRecDepth`.
example : ∀ x : ℝ, x ^ 64 + ((2⁻¹ : ℚ) : ℝ) > 0 := by
  rcf

-- A reflected atom past degree 1020, where the kernel's trimming of an
-- `ofCoeffs` literal used to exceed `maxRecDepth`.
example : ∀ x : ℝ, x ^ 1030 - 3 * x + 7 > 0 := by
  rcf

-- `sentenceMatches` accepts the reifier's literal, with a parsed and a reflected
-- atom, and rejects it for a different sentence: another shape, or the same
-- shape with other coefficients in the parsed or the reflected atom.
open Lean Meta Elab in
run_meta do
  let reify (stx : Term) : MetaM Reify.SentenceResult := do
    let target ← Term.TermElabM.run' do
      let e ← Term.elabTerm stx (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let .ok r ← (Reify.recognizeSentence target).run | throwError "reification failed"
    return r
  let r ← reify (← `(∀ x : ℝ, x ^ 2 + ((2⁻¹ : ℚ) : ℝ) > 0 ∧ x ^ 2 + 1 > 0))
  unless ← Reify.sentenceMatches r.sentence r.expr do throwError "literal rejected"
  if ← Reify.sentenceMatches (.forallReal .tt) r.expr then throwError "shape mismatch accepted"
  let parsed ← reify (← `(∀ x : ℝ, x ^ 2 + ((4⁻¹ : ℚ) : ℝ) > 0 ∧ x ^ 2 + 1 > 0))
  if ← Reify.sentenceMatches parsed.sentence r.expr then throwError "parsed mismatch accepted"
  let reflected ← reify (← `(∀ x : ℝ, x ^ 2 + ((2⁻¹ : ℚ) : ℝ) > 0 ∧ x ^ 2 + 2 > 0))
  if ← Reify.sentenceMatches reflected.sentence r.expr then
    throwError "reflected mismatch accepted"

-- `renderRat` is exact up to `renderBits` bits in the numerator and the denominator, and
-- approximate above.
open Lean in
run_meta do
  let exact : List Rat := [0, -5 / 4, 2 ^ 4096 - 1, 1 / 2 ^ 4095]
  for q in exact do
    unless (← (renderRat q).toString) == toString q do
      throwError "renderRat changed an exact value"
  let approximate : List (Rat × String) := [
    (2 ^ 4096, "≈ 1.0444e1233 (4097-bit integer)"),
    (1 / 2 ^ 4096, "≈ 9.5750e-1234 (1-bit numerator, 4097-bit denominator)"),
    (1 / 2 ^ 5000, "≈ 7.0798e-1506 (1-bit numerator, 5001-bit denominator)"),
    (-7 ^ 3000 / 2 ^ 4500, "≈ -4.5618e1180 (8423-bit numerator, 4501-bit denominator)"),
    -- Digits are rounded, so the exponent can exceed `⌊log₁₀ |q|⌋` by one.
    (10 ^ 2000 - 1, "≈ 1.0000e2000 (6644-bit integer)"),
    (999996 * 10 ^ 1994, "≈ 1.0000e2000 (6644-bit integer)"),
    (1 / (10 ^ 2000 + 1), "≈ 1.0000e-2000 (1-bit numerator, 6644-bit denominator)"),
    -- The last digit is approximate: correct rounding gives `1.0000` and `1.0001` here.
    (100005 * 10 ^ 1995 - 1, "≈ 1.0000e2000 (6644-bit integer)"),
    (100005 * 10 ^ 1995 + 1, "≈ 1.0000e2000 (6644-bit integer)")]
  for (q, expected) in approximate do
    let rendered ← (renderRat q).toString
    unless rendered == expected do
      throwError "renderRat: expected {expected}, got {rendered}"

example : ∀ x : ℝ, x ∈ Set.Ioc (0.5 : ℝ) 1 → x > 0 := by
  rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x / 0 ≥ 0 := by
  rcf

-- A closed divisor equal to zero is refused, under Lean's total division as well: in a cast
-- rational, a real quotient, an inverse, a product with zero, and inside a cast.
/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((1 / 0 : ℚ) : ℝ) ≥ 0 := by
  rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / (1 - 1 : ℝ) ≥ 0 := by
  rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (0 : ℝ)⁻¹ ≥ 0 := by
  rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + x / (1 - 1) ≥ 0 := by
  rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 0 * (1 / (0 : ℝ)) ≥ 0 := by
  rcf

/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / ((1 / 0 : ℚ) : ℝ) ≥ 0 := by
  rcf

-- A divisor bound by a `let`.
/-- error: rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (let d : ℝ := 0; 1 / d) ≥ 0 := by
  rcf

-- Constant powers, including odd powers of negative constants.
example : ∀ x : ℝ, x ^ 2 + ((1 : ℝ) / 2 + 1 / 2) ^ 64 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + (-(3 : ℝ) / 2) ^ 3 + 27 / 8 ≥ 0 ∧ (-2 : ℝ) ^ 4 = 16 := by
  rcf

-- A divisor containing the variable is rejected even when it cancels.
/-- error: rcf: division by an expression containing the variable is not polynomial. Clear denominators by hand -/
#guard_msgs in
example : ∀ x : ℝ, x / (x - x + 1) = x := by
  rcf

-- A comparison through a noncanonical order instance is not reflected.
/-- error: rcf: internal comparison equivalence mismatch -/
#guard_msgs in
example : ∀ x : ℝ, @LT.lt ℝ ⟨fun _ _ => True⟩ x x := by
  rcf

/-! # Roots and half-open endpoint ownership -/

example : ∃ x : ℝ, x ^ 3 - x - 1 = 0 ∧ 1 < x ∧ x < 2 := by
  rcf

example : ∃ x : ℝ, x ∈ Set.Ioc (1 : ℝ) 2 ∧ x ^ 3 - x - 1 = 0 := by
  rcf

example : ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 → x > 0 := by
  rcf

example : ∃ x : ℝ, x ∈ Set.Ioc ((1 : ℝ) / 2) 1 ∧ x = 1 := by
  rcf

example : ∀ x : ℝ, x ∈ Set.Ioc ((-1 : ℝ) / 2) 0 → x ≤ 0 := by
  rcf

example : ∀ x : ℝ, x ∈ Set.Ioc (1 : ℝ) 1 → x ^ 2 < 0 := by
  rcf

example : ∀ x : ℝ, x ∈ Set.Ioc (2 : ℝ) 1 → x ^ 2 < 0 := by
  rcf

/-! # False verdicts and clean fall-through -/

/-- error: rcf: the universal sentence is false on the root cell isolated in (-2, 2] -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 > 0 := by
  rcf

/--
error: rcf: the existential sentence is false. Every relevant decomposition
cell was checked and found false, so there is no witness
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 + 1 = 0 := by
  rcf

/--
error: rcf: the existential sentence is false. Every relevant decomposition
cell was checked and found false, so there is no witness
-/
#guard_msgs in
example : ∃ x : ℝ, x ∈ Set.Ioc (1 : ℝ) 1 ∧ x = x := by
  rcf

/--
error: rcf: the existential sentence is false. Every relevant decomposition
cell was checked and found false, so there is no witness
-/
#guard_msgs in
example : ∃ x : ℝ, x ∈ Set.Ioc (2 : ℝ) 1 ∧ x = x := by
  rcf

example : (0 : ℝ) < 1 := by
  first | rcf | norm_num

/-! # Out-of-fragment diagnostics -/

variable (a : ℝ)

/--
error: rcf: symbolic or non-rational coefficient
  a
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + a > 0 := by
  rcf

/-- error: rcf: more than one variable or a nested quantifier is unsupported -/
#guard_msgs in
example : ∀ a x : ℝ, a * x ^ 2 + 1 > 0 := by
  rcf

/-- error: rcf: the univariate method reads one quantifier at the head; the body has another -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, x = y := by
  rcf

/-- error: rcf: more than one variable or a nested quantifier is unsupported -/
#guard_msgs in
example : ∀ x : ℝ, ∀ _y : ℝ, x = x := by
  rcf

/-- error: rcf: non-polynomial real functions such as sin and exp are unsupported -/
#guard_msgs in
example : ∀ x : ℝ, Real.sin x = 0 := by
  rcf

/-- error: rcf: division by an expression containing the variable is not polynomial. Clear denominators by hand -/
#guard_msgs in
example : ∀ x : ℝ, x + 1 / x ≥ 2 := by
  rcf

/--
error: rcf: Set.Icc quantifiers are unsupported. Rewrite
  ∀ x ∈ Set.Icc a b, φ x
as
  (a ≤ b → φ a) ∧ ∀ x ∈ Set.Ioc a b, φ x
-/
#guard_msgs in
example : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → x ≤ 1 := by
  rcf

/--
error: rcf: Set.Icc quantifiers are unsupported. Rewrite
  ∃ x ∈ Set.Icc a b, φ x
as
  a ≤ b ∧ (φ a ∨ ∃ x ∈ Set.Ioc a b, φ x)
-/
#guard_msgs in
example : ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ x = x := by
  rcf

/--
error: rcf: Set.Ioo quantifiers are unsupported. Rewrite
  ∀ x ∈ Set.Ioo a b, φ x
as
  ∀ x ∈ Set.Ioc a b, x ≠ b → φ x
-/
#guard_msgs in
example : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → x ≤ 1 := by
  rcf

/--
error: rcf: Set.Ioo quantifiers are unsupported. Rewrite
  ∃ x ∈ Set.Ioo a b, φ x
as
  ∃ x ∈ Set.Ioc a b, φ x ∧ x ≠ b
-/
#guard_msgs in
example : ∃ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ x = x := by
  rcf

/-- error: rcf: bounded endpoints must be dyadic rationals. Got 1/3 -/
#guard_msgs in
example : ∀ x : ℝ, x ∈ Set.Ioc ((1 : ℝ) / 3) 1 → x ≤ 1 := by
  rcf

end Hex.RCF
