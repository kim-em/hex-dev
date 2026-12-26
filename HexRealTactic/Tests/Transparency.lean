/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-! # Tests of `rcf` under reducible transparency

`rcf` raises the caller's transparency to at least default, so it proves the same goals, and
reports the same failures, when the caller runs at reducible transparency, as `simp`'s
discharger does. -/

namespace Hex.RealTactic.Tests

set_option rcf.times false

/-! ## Proved goals -/

#guard_msgs in
example : ∀ x : ℝ, x ^ 2 ≥ 0 := by with_reducible rcf
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 ≥ 0 := by with_reducible rcf (method := .virtualSubst)
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 ≥ 0 := by with_reducible rcf (method := .nra)
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 - 2 * x + 1 ≥ 0 := by with_reducible rcf (method := .rcf)

/-! ## `rcf` as a `simp` discharger -/

#guard_msgs in
example (f : ℝ → ℝ) (h : ∀ y, 0 ≤ y → f y = 1) : ∀ x : ℝ, f (x ^ 2 + 1) = 1 := by
  intro x
  simp (disch := rcf) [h]

/-! ## The transparency inside `rcf`

The hint is elaborated inside the call, so it sees the call's transparency: default for a
reducible caller, and the caller's own for one above default. -/

open Lean Meta in
set_option linter.unusedTactic false in
/-- info: Lean.Meta.TransparencyMode.default -/
#guard_msgs in
example (x : ℝ) (h : 0 < x) : 0 < 2 * x := by
  with_reducible rcf [by (run_tac do logInfo m!"{repr (← getTransparency)}"); exact h]

open Lean Meta in
set_option linter.unusedTactic false in
/-- info: Lean.Meta.TransparencyMode.all -/
#guard_msgs in
example (x : ℝ) (h : 0 < x) : 0 < 2 * x := by
  with_unfolding_all rcf [by (run_tac do logInfo m!"{repr (← getTransparency)}"); exact h]

/-! ## A false goal

The report is the one of a call at default transparency. -/

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the root cell isolated in (-2, 2]
Counterexample (checked by norm_num): x = 0
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 > 0 := by rcf

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the root cell isolated in (-2, 2]
Counterexample (checked by norm_num): x = 0
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 > 0 := by with_reducible rcf

end Hex.RealTactic.Tests
