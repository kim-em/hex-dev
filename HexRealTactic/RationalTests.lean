/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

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

example : let K := ℚ; ∀ _ : K, True := by rcf

-- A rational `let` does not make a goal over `ℝ` a goal over `ℚ`.
example : let _q : ℚ := 0; ∃ x : ℝ, x = 0 := by rcf

example : ∀ x : ℚ, x / (let _u := x; 2) = x / 2 := by rcf

/-! Big constants: each power passes `checkExponent`. -/

example : ∃ x : ℚ, x = (2 : ℚ) ^ 64 + 1 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found 2 ^ 1000000000) -/
#guard_msgs in
example : ∃ x : ℚ, x = (2 : ℚ) ^ 1000000000 := by rcf

/-- error: rcf: over ℚ only linear sentences are supported (found 2 ^ 10 ^ 9) -/
#guard_msgs in
example : ∃ x : ℚ, x = (2 : ℚ) ^ (10 ^ 9) := by rcf

/-- An alias of `ℚ`. -/
abbrev Q := ℚ

example : ∃ x : Q, x + 1 = 2 := by rcf

example : let a : ℚ := 3; ∃ x : ℚ, x = a + 1 := by rcf

example : let a : ℚ := 3; ∃ x : ℚ, x = a + 1 := by intro a; rcf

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
