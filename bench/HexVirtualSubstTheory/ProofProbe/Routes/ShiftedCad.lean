/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexVirtualSubstTheory
namespace Hex.VirtualSubst.ProofProbe.Routes.ShiftedCad
set_option profiler true
set_option profiler.threshold 1
theorem goal0 : ∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ ∀ y : ℝ, y ^ 2 + 2 * x * y + x ^ 2 + 1 > 0 := by
  virtual_subst
theorem goal1 : ∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ ∀ y : ℝ, y ^ 2 + 2 * x * y + x ^ 2 + 1 > 0 := by
  virtual_subst
theorem goal2 : ∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ ∀ y : ℝ, y ^ 2 + 2 * x * y + x ^ 2 + 1 > 0 := by
  virtual_subst
#print axioms goal0
end Hex.VirtualSubst.ProofProbe.Routes.ShiftedCad
