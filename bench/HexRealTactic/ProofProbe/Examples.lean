/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealTactic

/-! `rcf` on representative goals, each decided through dispatch: one goal for each method
that dispatch reaches first (the univariate method, `psatz`, `virtual_subst`, `nra` and `cad`,
taken from the goals of `scripts/bench/real_tactic_dispatch.py`), a goal with a hypothesis, a
purified goal, a linear substitution (with dispatch restricted to `nra`), a universal conjunction
and a goal over `ℚ`. -/

public section
namespace HexRealTactic.ProofProbe

/-- One variable: the univariate method proves it. -/
theorem univariate : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf

/-- A universal polynomial inequality in two variables, which `psatz` proves. -/
theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf

/-- An alternating goal that `virtual_subst` proves: between two reals lies a third. -/
theorem between : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by rcf

/-- A disjunction of degree six that `psatz` and `virtual_subst` fail on and `nra` proves. -/
theorem cubeProduct : ∀ x y : ℝ, x ^ 3 * y ^ 3 + 1 > 0 ∨ x * y < 0 := by rcf

/-- A cubic in `y` with a parameter, which only `cad` proves. -/
theorem cubicRoot : ∀ x : ℝ, ∃ y : ℝ, y ^ 3 + x * y + 1 = 0 := by rcf

/-- A goal with local hypotheses. -/
theorem squareMono (a b : ℝ) (ha : 0 < a) (hab : a < b) : a ^ 2 < b ^ 2 := by rcf

/-- Division by a variable, replaced by purification. -/
theorem divMul : ∀ x y : ℝ, y ≠ 0 → x / y * y = x := by rcf

/-- `√(x²) = |x|`, which purification decides through the nonnegative root. -/
theorem sqrtSq : ∀ x : ℝ, Real.sqrt (x ^ 2) = |x| := by rcf

/-- A linear equation eliminates `y` before `nra` runs. -/
theorem substitution : ∀ x y : ℝ, y = x + 1 → y ^ 2 > x ^ 2 + 2 * x := by
  rcf (methods := [.nra])

/-- A universal conjunction, split into three goals. -/
theorem conjunction : ∀ x : ℝ, x ^ 2 ≥ 0 ∧ x ^ 2 + 1 > 0 ∧ (x - 1) ^ 2 ≥ 0 := by rcf

/-- A goal over `ℚ`, transferred to `ℝ`. -/
theorem rationalBetween : ∀ x y : ℚ, x < y → ∃ z : ℚ, x < z ∧ z < y := by rcf

end HexRealTactic.ProofProbe
