/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexVirtualSubstTheory
namespace Hex.VirtualSubst.ProofProbe.Routes.CubeRootsCad
set_option profiler true
set_option profiler.threshold 1
theorem goal0 : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by
  virtual_subst
theorem goal1 : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by
  virtual_subst
theorem goal2 : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by
  virtual_subst
#print axioms goal0
end Hex.VirtualSubst.ProofProbe.Routes.CubeRootsCad
