/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-!
# Tests of the substitution of linear equations

Each goal is proved by `rcf` at the default heartbeat limit. Without the substitution, `cad`
alone runs out of heartbeats on the first, a three-variable linear system whose decomposition
has 3153 cells.
-/

namespace Hex.RealTactic.GaussTests

-- The goal's own quantifier block, eliminated to a closed formula.
example : ¬∃ a b c : ℝ, a + b + c = 10 ∧ a + b - c = 8 ∧ a + b + 2 * c = 12 := by
  rcf (methods := [.cad])

example : ∃ a b c : ℝ, a + b + c = 10 ∧ a + b - c = 8 ∧ a + b + 2 * c = 11 := by
  rcf (methods := [.cad])

example : ∃ a b : ℝ, a + b = 5 := by rcf (methods := [.cad])

-- Hypotheses: each determined variable is substituted away.
example (x y : ℝ) (h : x + y = 2) (h2 : x - y = 0) : x = 1 := by rcf (methods := [.cad])

example (a b c : ℝ) (h₀ : 3 * a + b + c = -3) (h₁ : a + 3 * b + c = 9)
    (h₂ : a + b + 3 * c = 19) : a * b * c = -56 := by
  rcf (methods := [.cad])

-- A coefficient other than `±1`, and an equation that is not linear in any variable.
example (x y : ℝ) (h : 3 * x + y = 17) (h2 : x * y = 1) : y ^ 2 - 17 * y + 3 = 0 := by
  rcf (methods := [.cad])

-- A conjunctive hypothesis, as the defining constraint of a purified inverse.
example (x r : ℝ) (h : 2 ≠ 0 ∧ r * 2 = 1) (hx : x < r) : 2 * x < 1 := by
  rcf (methods := [.cad])

-- A hypothesis that is used is not needed afterwards: the proof still closes the original goal.
example (x y z : ℝ) (h : z = x + y) (hx : 0 < x) (hy : 0 < y) : 0 < z := by rcf

-- An equation between two variables.
example (x y : ℝ) (h : x = y) (hx : 0 < x) : 0 < y := by rcf (methods := [.cad])

-- The pass closes the first goal; the second is left for the next tactic.
example : (∃ x : ℝ, x = 0) ∧ (1 : ℝ) < 2 := by
  constructor
  · rcf (methods := [.cad])
  · norm_num

example : (∃ x : ℝ, x = 0) ∧ (1 : ℝ) < 2 := by
  constructor
  rcf (methods := [.cad])
  norm_num

-- Bound variables that survive the elimination keep their names, as a counterexample shows.
/--
error: rcf: the goal is false, so no further method was tried.
  nra  the goal is false; the search found a counterexample: y = -1
Counterexample (checked by norm_num): x = 0, y = -1 (satisfies the antecedent)
-/
#guard_msgs in
example : ∀ x y : ℝ, x = 0 → y = 0 := by rcf (methods := [.nra])

/--
error: rcf: the goal is false, so no further method was tried.
  nra  the goal is false; the search found a counterexample: u = 1/2
Counterexample (checked by norm_num): u = 1/2, v = 1/2, w = 1/2 (satisfies the 2 antecedents)
-/
#guard_msgs in
example : ∀ u v w : ℝ, u + v = 1 → w = v → u * w ≤ 0 := by rcf (methods := [.nra])

-- A binder the reduced matrix no longer mentions is dropped after the others are named.
/--
error: rcf: the goal is false, so no further method was tried.
  nra  the goal is false; the search found a counterexample: y = -1
Counterexample (checked by norm_num): x = 0, z = 0, y = -1 (satisfies the antecedent)
-/
#guard_msgs in
example : ∀ x z y : ℝ, x = 0 → y = 0 := by rcf (methods := [.nra])

-- The purified goal is split on the sign of each absolute value, and each branch substituted.
example (x y : ℝ) : |x - y| ≤ |x| + |y| := by rcf (methods := [.nra])

example (a b : ℝ) : a ≤ max a b ∧ min a b ≤ b := by rcf (methods := [.cad])

-- The first branch that fails is named, with the number proved before it.
/--
error: rcf: the goal is false.
  nra  unsupported polynomial expression: `abs` is not a polynomial operation
         |x|
  not allowed by `methods`: univariate, psatz, virtual_subst, cad
After purification (ρ₁ := |x|):
  nra  branch x < 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
Counterexample (checked by norm_num): x = -1
-/
#guard_msgs in
example (x : ℝ) : |x| = x := by rcf (methods := [.nra])

-- A second hypothesis of a type already split does not take the place of another disjunction:
-- the failing branch is the one where `z < 0`, so `h₂` was split.
/--
error: rcf: the goal is false.
  nra  branch 0 ≤ x, z < 0 (1 of 4 branches proved before it): the goal is false; the search found a counterexample: y = 1, w = 1
  not allowed by `methods`: univariate, psatz, virtual_subst, cad
Counterexample (checked by norm_num): x = 0, y = 0, z = -1, w = 1 (satisfies h₁, h₁', h₂)
-/
#guard_msgs in
example (x y z w : ℝ) (h₁ h₁' : (0 ≤ x ∧ y = x) ∨ (x < 0 ∧ y = -x))
    (h₂ : (0 ≤ z ∧ w = z) ∨ (z < 0 ∧ w = -z)) : w = z := by
  rcf (methods := [.nra])

end Hex.RealTactic.GaussTests
