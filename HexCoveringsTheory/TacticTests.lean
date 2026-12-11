/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Tactic

/-! Examples of the `coverings` tactic. -/

example : ∃ x : ℝ, x * x = 2 := by coverings

example : ∀ x : ℝ, x * x + 1 > 0 := by coverings

example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by coverings

example : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by coverings

example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by coverings

example : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by coverings

example : ∀ x y : ℝ, x * x + y * y ≥ 2 * x * y := by coverings

/-- error: coverings: the goal is false; the search found a counterexample -/
#guard_msgs in
example : ∀ x : ℝ, x * x > 0 := by coverings

/-- error: coverings: the goal is false; the formula has no real solution -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by coverings

public theorem circle_bound : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by coverings

public theorem two_circles : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 := by coverings

/-- info: 'circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circle_bound

/-- info: 'two_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_circles
