/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
meta import HexRealTactic.Transfer

/-!
# Tests of linear goals over `ℚ`

A linear sentence over `ℚ` is proved as the same sentence over `ℝ`; anything else over `ℚ`
declines with one message. -/

namespace Hex.RealTactic.RationalTests

set_option rcf.times false

/-! The `zulip-exists` rows of the usefulness corpus. -/

public theorem sum5 : ∃ a b : ℚ, a + b = 5 := by rcf

example : ∃ a b c : ℚ, a + b + c = 10 ∧ a + b - c = 8 ∧ a + b + 2 * c = 11 := by rcf

example : ¬∃ a b c : ℚ, a + b + c = 10 ∧ a + b - c = 8 ∧ a + b + 2 * c = 12 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found x ^ 2) -/
#guard_msgs in
example : ¬∃ x : ℚ, x ^ 2 = 2 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found x ^ 2) -/
#guard_msgs in
example : ∃ x y : ℚ, x ^ 2 + y ^ 2 = 1 ∧ x > 0 := by rcf

/-! Quantifier alternation. -/

example : ∀ x : ℚ, ∃ y : ℚ, x < y := by rcf

example : ∃ x : ℚ, ∀ y : ℚ, 0 < y → x < y := by rcf

example : ∀ x y : ℚ, x < y → ∃ z : ℚ, x < z ∧ z < y := by rcf

/-! Rational constants. -/

example : ∃ x : ℚ, x / 4 = 1 / 3 ∧ x > (2 / 3) ^ 2 := by rcf

example : ∀ x : ℚ, 3⁻¹ * x + 0.5 * x ≤ x ↔ 0 ≤ x := by rcf

example : ∀ x : ℚ, x / 0 = 0 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found x / (x - x)) -/
#guard_msgs in
example : ∀ x : ℚ, x / (x - x) = 0 := by rcf

/-! Rational variables of the local context, and their hypotheses. -/

example (x y : ℚ) (h : x < y) : x < (x + y) / 2 := by rcf

example (x : ℚ) (h₁ : 0 ≤ x) (h₂ : x ≤ 1) : 2 * x ≤ 2 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found x * x) -/
#guard_msgs in
example (x : ℚ) (h : x * x = 2) : x + 1 > x := by rcf

-- A hypothesis about a rational variable that the goal does not mention is not dropped.
/-- error: rcf: over ℚ only linear sentences are supported (found y * y) -/
#guard_msgs in
example (x y : ℚ) (h : y * y = 2) : x + 1 > x := by rcf

/-! Hints: a hint that is a reverted hypothesis is already an antecedent of the goal. -/

example (x : ℚ) (h : 0 < x) : 0 < x + 1 := by rcf [h]

example (x : ℚ) (h : 0 < x) : 0 < x + 1 := by rcf (method := .virtualSubst) [h]

/--
error: rcf: hints are not used on goals over ℚ; hypotheses about rational variables are already part of the goal
-/
#guard_msgs in
example (y : ℝ) (hy : 0 < y) (x : ℚ) : x < x + 1 := by rcf [hy]

/--
error: rcf: hints are not used on goals over ℚ; hypotheses about rational variables are already part of the goal
-/
#guard_msgs in
example (x : ℚ) : x < x + 1 := by rcf [x]

/-! Recognition: vacuous binders, an alias of `ℚ`, `let`, and closed rational terms. -/

example : ∀ _ : ℚ, True := by rcf

example : ∀ x _ : ℚ, x = x := by rcf

-- A rational `let` does not make a goal over `ℝ` a goal over `ℚ`.
example : let _q : ℚ := 0; ∃ x : ℝ, x = 0 := by rcf

-- Nor does a local definition: its value is not inspected.
example : True := by
  let r : ℝ := if (0 : ℚ) < 1 then 0 else 0
  have : ∃ x : ℝ, x = r := by rcf
  trivial

-- The value of a `let` is not part of the detection.
example : let _p := (0 : ℚ) < 1; ∃ x : ℝ, x = 0 := by rcf

-- `Exists` over `ℚ` is detected also when its predicate is not a lambda.
example : Exists (Eq (0 : ℚ)) := by rcf

-- Nor is an alias of `ℚ` bound by a local definition: the goal goes to the methods over `ℝ`.
/--
error: rcf: no method proved the goal.
  univariate     more than one variable or a nested quantifier is unsupported
  psatz          quantifier domain must be Real; dependent types are unsupported
                   ∀ (x : ℚ), True
  virtual_subst  quantifier domain must be Real; dependent types are unsupported
                   ∀ (x : ℚ), True
  nra            only quantifiers over ℝ are supported (found K for x✝)
  cad            quantifier domain must be Real; dependent types are unsupported
                   ∀ (x : K), True
-/
#guard_msgs in
example : True := by
  let K := ℚ
  have : ∀ _ : K, True := by rcf
  trivial

/-! A goal over `ℚ` with a `let` declines, in the target or among the reverted locals. -/

/-- error: rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` first -/
#guard_msgs in
example (q : ℚ) (_h : let y := q; y = y) : q = q := by rcf

-- A binder whose type is a `let`-bound alias of `ℚ` is not seen as a binder over `ℚ`, since the
-- detection unfolds nothing: the goal goes to the methods over `ℝ`.
/--
error: rcf: no method proved the goal.
  univariate     more than one variable or a nested quantifier is unsupported
  psatz          quantifier domain must be Real; dependent types are unsupported
                   ∀ (x : ℚ), True
  virtual_subst  quantifier domain must be Real; dependent types are unsupported
                   ∀ (x : ℚ), True
  nra            the local definition K✝ is neither real nor a hypothesis
  cad            quantifier domain must be Real; dependent types are unsupported
                   ∀ (x : ℚ), True
-/
#guard_msgs in
example : let K := ℚ; ∀ _ : K, True := by rcf

/-- error: rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` first -/
#guard_msgs in
example : ∀ x : ℚ, x / (let _u := x; 2) = x / 2 := by rcf

/-- error: rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` first -/
#guard_msgs in
example : let a : ℚ := 3; ∃ x : ℚ, x = a + 1 := by rcf

/-- error: rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` first -/
#guard_msgs in
example : let a : ℚ := 3; ∃ x : ℚ, x = a + 1 := by intro a; rcf

/-- error: rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` first -/
#guard_msgs in
example : True := by
  let q : ℚ := 1 / 2
  have : ∃ x : ℚ, x = q := by rcf
  trivial

example : let a : ℚ := 3; ∃ x : ℚ, x = a + 1 := by simp only []; rcf

/-! A chain of local definitions whose unfolding doubles at each step. A goal not over `ℚ` pays
only for the detection, which unfolds nothing and leaves the goal and the hints unchanged. -/

open Lean Elab Tactic in
/-- Run only the detection of goals over `ℚ`, and fail if it changes the goal or the hints. -/
elab "rcf_detect" : tactic => do
  let g ← getMainGoal
  let hints ← RealTactic.Rational.transfer? (some #[])
  unless hints == some #[] && (← getMainGoal) == g do throwError "rcf_detect: goal changed"

set_option linter.unusedTactic false in
example : True := by
  let f₀ := fun p : Prop => p ∧ True
  let f₁ := fun p => f₀ (f₀ p)
  let f₂ := fun p => f₁ (f₁ p)
  let f₃ := fun p => f₂ (f₂ p)
  let f₄ := fun p => f₃ (f₃ p)
  let f₅ := fun p => f₄ (f₄ p)
  let f₆ := fun p => f₅ (f₅ p)
  let f₇ := fun p => f₆ (f₆ p)
  let f₈ := fun p => f₇ (f₇ p)
  let f₉ := fun p => f₈ (f₈ p)
  let f₁₀ := fun p => f₉ (f₉ p)
  let f₁₁ := fun p => f₁₀ (f₁₀ p)
  let f₁₂ := fun p => f₁₁ (f₁₁ p)
  let f₁₃ := fun p => f₁₂ (f₁₂ p)
  let f₁₄ := fun p => f₁₃ (f₁₃ p)
  let f₁₅ := fun p => f₁₄ (f₁₄ p)
  let f₁₆ := fun p => f₁₅ (f₁₅ p)
  let f₁₇ := fun p => f₁₆ (f₁₆ p)
  let f₁₈ := fun p => f₁₇ (f₁₇ p)
  let f₁₉ := fun p => f₁₈ (f₁₈ p)
  let f₂₀ := fun p => f₁₉ (f₁₉ p)
  let f₂₁ := fun p => f₂₀ (f₂₀ p)
  let f₂₂ := fun p => f₂₁ (f₂₁ p)
  let f₂₃ := fun p => f₂₂ (f₂₂ p)
  let f₂₄ := fun p => f₂₃ (f₂₃ p)
  let f₂₅ := fun p => f₂₄ (f₂₄ p)
  let f₂₆ := fun p => f₂₅ (f₂₅ p)
  let f₂₇ := fun p => f₂₆ (f₂₆ p)
  let f₂₈ := fun p => f₂₇ (f₂₇ p)
  let f₂₉ := fun p => f₂₈ (f₂₈ p)
  let f₃₀ := fun p => f₂₉ (f₂₉ p)
  have : f₃₀ True → f₃₀ True := by rcf_detect; exact id
  trivial

example : True := by
  let f₀ := fun p : Prop => p ∧ True
  let f₁ := fun p => f₀ (f₀ p)
  let f₂ := fun p => f₁ (f₁ p)
  let f₃ := fun p => f₂ (f₂ p)
  let f₄ := fun p => f₃ (f₃ p)
  let f₅ := fun p => f₄ (f₄ p)
  let f₆ := fun p => f₅ (f₅ p)
  let f₇ := fun p => f₆ (f₆ p)
  let f₈ := fun p => f₇ (f₇ p)
  let f₉ := fun p => f₈ (f₈ p)
  let f₁₀ := fun p => f₉ (f₉ p)
  have : f₁₀ True := by rcf
  trivial

/-! Big constants: each power passes `checkExponent`. -/

example : ∃ x : ℚ, x = (2 : ℚ) ^ 64 + 1 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found 2 ^ 1000000000) -/
#guard_msgs in
example : ∃ x : ℚ, x = (2 : ℚ) ^ 1000000000 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found 2 ^ 10 ^ 9) -/
#guard_msgs in
example : ∃ x : ℚ, x = (2 : ℚ) ^ (10 ^ 9) := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found |1e300|) -/
#guard_msgs in
example : ∃ x : ℚ, x = |(1e300 : ℚ)| := by rcf

-- A decimal whose exponent is not a literal is never evaluated.
/--
error: rcf: over ℚ only linear sentences are supported (found |OfScientific.ofScientific 1 false (200 + 100)|)
-/
#guard_msgs in
example : ∃ x : ℚ, x = |(@OfScientific.ofScientific ℚ _ 1 false (200 + 100))| := by rcf

/-- An alias of `ℚ`. -/
abbrev Q := ℚ

example : ∃ x : Q, x + 1 = 2 := by rcf

example : ∃ x : ℚ, x = ((3 : ℕ) : ℚ) + ((-3 : ℤ) : ℚ) + ((7 / 2 : ℕ) : ℚ) := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found max 1 2) -/
#guard_msgs in
example : ∃ x : ℚ, x = max 1 2 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found ↑n) -/
#guard_msgs in
example (n : ℕ) : ∃ x : ℚ, x = (n : ℚ) := by rcf

/-! The transfer acts on the main goal only. -/

example : (∃ x : ℚ, x = 1) ∧ (1 : ℕ) = 1 := by
  constructor
  · rcf
  · rfl

/-! A pinned method runs on the sentence over `ℝ`. -/

example : ∀ x : ℚ, ∃ y : ℚ, x < y := by rcf (method := .cad)

/-! Goals over `ℝ` are unchanged, also with a cast of a rational variable. -/

example : ∃ x : ℝ, x ^ 2 = 2 := by rcf

example (q : ℚ) : ((q : ℝ) + 1) - 1 = (q : ℝ) := by rcf

/-- info: 'Hex.RealTactic.RationalTests.sum5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum5

end Hex.RealTactic.RationalTests
