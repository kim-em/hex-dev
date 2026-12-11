/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory

public section

/-! Goals closed by `virtual_subst`, and its refusals. -/

namespace Hex.VirtualSubst.Tests

-- SPEC example 1.
theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst

-- SPEC example 2, by the nested route: each existential is eliminated with
-- `a, b, c` as parameters before the outer universals.
theorem quadRoot : ∀ a b c : ℝ, (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔
    (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by virtual_subst

example : ∀ a : ℝ, (∃ x : ℝ, x ^ 2 = a) ↔ a ≥ 0 := by virtual_subst
example : (∃ x : ℝ, x ^ 2 < 0) ∨ ∀ y : ℝ, y ^ 2 + 1 > 0 := by virtual_subst

-- SPEC example 3.
theorem halfBound : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst

-- Free real locals are closed universally; selected hypotheses become antecedents.
example (b : ℝ) (h : b ^ 2 < 4) : ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by virtual_subst [h]
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by virtual_subst [h]
example (a b : ℝ) : ∃ x : ℝ, x ^ 2 + a * x - 1 = 0 ∨ b = 7 := by virtual_subst
example : ∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0 := by virtual_subst
example : ∀ x : ℝ, ∃ y : ℝ, y > x ∧ y ^ 2 > 2 := by virtual_subst
example : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by virtual_subst
example : ∃ x : ℝ, x ^ 2 = 2 ∧ x > 0 := by virtual_subst

-- Local definitions are unfolded; only genuine real locals become parameters.
example (x : ℝ) : let y := x + 1; y ^ 2 ≥ 0 := by intro y; virtual_subst
example : let x : ℝ := 1; x = 1 := by intro x; virtual_subst

-- `virtual_subst?` suggests the plain invocation with its options and hypotheses.
/--
info: Try this:
  [apply] virtual_subst (maxSteps := 100) [h]
---
info: route: reflect (nested); 1 parameter(s) closed, 2 binder(s), 6 node(s), kernel check
-/
#guard_msgs (substring := true) in
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by virtual_subst? (maxSteps := 100) [h]

/--
info: 'Hex.VirtualSubst.Tests.amGm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amGm

-- SPEC example 4: degree three is refused with its residual.
/--
error: virtual_subst: degreeExceeded: `x` has degree 3, above the quadratic bound 2; residual prefix `∃`. The nested route also declined: degreeExceeded: the binder at depth 0 has degree 3, above the quadratic bound 2. No fallback backend is available for this residual.
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst

-- A false goal is reported, not proved.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y := by virtual_subst

-- An unselected hypothesis is not used.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example (y : ℝ) (_h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by virtual_subst

/--
error: virtual_subst: stepBudget: more than maxSteps = 1 test points; residual prefix `∀ ∀`. The nested route also declined: stepBudget: more than maxSteps = 1 test points. No fallback backend is available for this residual.
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (maxSteps := 1)

/--
error: virtual_subst: backendUnavailable: the certificate route is not implemented; use the default reflection route
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 ≥ 0 := by virtual_subst (mode := .certificate)

end Hex.VirtualSubst.Tests
