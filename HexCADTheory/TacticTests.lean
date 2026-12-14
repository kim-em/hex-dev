/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Tactic

/-! Tests of the `cad` tactic. Kahan's ellipse problem is the manual target
`HexCADTheoryKahan` (`conformance/HexCADTheory/Kahan.lean`): its kernel check takes several
minutes. -/

/-- An alternating sentence, out of reach of `nra`: every nonnegative real has a square root. -/
public theorem sqrt_exists : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by cad

/-- `∃ ∀`: the squares are bounded below. -/
example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by cad

/-- A quantifier elimination with a free parameter. -/
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by cad

/-- A hypothesis over the parameters is an antecedent. -/
example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by cad

/-- Hypotheses are used in an elimination too: under `a ≥ 0` the answer is `True`. -/
example (a : ℝ) (h : a ≥ 0) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ (0 : ℝ) ≤ 0 := by cad

/-- An equivalence with a quantified right-hand side is proved true, not eliminated. -/
example : (∃ x : ℝ, x * x = 2) ↔ ∃ y : ℝ, y > 0 := by cad

/-- error: cad: certificate export failed: the answer's atoms must be products of projection factors, within the export fuel and the degree and determinant budgets -/
#guard_msgs in
example (a : ℝ) : (∃ y : ℝ, y * y = a) ↔ a * (a ^ 2 + 1) ≥ 0 := by cad

/-- error: cad: failed: projection exceeds the degree budget -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0 := by cad

/-- error: cad: the goal is false -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, x * y = 1 := by cad

/-- error: cad: the goal is false for some value of the parameters -/
#guard_msgs in
example (x : ℝ) : ∃ y : ℝ, x * y = 1 := by cad

-- A false verdict reached without a dropped hypothesis leaves the goal undecided.
/--
error: cad: could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
h : |x| < 1
  unsupported polynomial expression: `abs` is not a polynomial operation
    |x|
-/
#guard_msgs in
example (x : ℝ) (h : |x| < 1) : ∃ y : ℝ, x * y = 1 := by cad

/-- error: cad: the stated answer disagrees with the elimination -/
#guard_msgs in
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a > 0 := by cad

/-- info: 'sqrt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_exists
