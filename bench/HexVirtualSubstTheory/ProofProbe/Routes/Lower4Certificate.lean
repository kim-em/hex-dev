/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexVirtualSubstTheory

public section
namespace Hex.VirtualSubst.ProofProbe.Routes.Lower4Certificate
theorem goal0 : ∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 2 * y ∧ x > 3 * y ∧ x > 4 * y := by virtual_subst (mode := .certificate)
theorem goal1 : ∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 2 * y ∧ x > 3 * y ∧ x > 4 * y := by virtual_subst (mode := .certificate)
theorem goal2 : ∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 2 * y ∧ x > 3 * y ∧ x > 4 * y := by virtual_subst (mode := .certificate)
#print axioms goal0
end Hex.VirtualSubst.ProofProbe.Routes.Lower4Certificate
