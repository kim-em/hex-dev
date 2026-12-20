/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexVirtualSubstTheory

public section
namespace Hex.VirtualSubst.ProofProbe.Routes.QuadRootExpanded
theorem goal0 : ∀ a b c : ℝ, ((∃ x : ℝ, a * x ^ 2 + b * x + c = 0) →
    ((a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0))) ∧
    (((a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0)) →
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0)) := by
  virtual_subst (mode := .reflect)
theorem goal1 : ∀ a b c : ℝ, ((∃ x : ℝ, a * x ^ 2 + b * x + c = 0) →
    ((a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0))) ∧
    (((a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0)) →
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0)) := by
  virtual_subst (mode := .reflect)
theorem goal2 : ∀ a b c : ℝ, ((∃ x : ℝ, a * x ^ 2 + b * x + c = 0) →
    ((a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0))) ∧
    (((a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0)) →
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0)) := by
  virtual_subst (mode := .reflect)
#print axioms goal0
end Hex.VirtualSubst.ProofProbe.Routes.QuadRootExpanded
