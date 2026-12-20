/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexVirtualSubstTheory

public section
namespace Hex.VirtualSubst.ProofProbe.Routes.HalfBoundCertificate
theorem goal0 : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst (mode := .certificate)
theorem goal1 : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst (mode := .certificate)
theorem goal2 : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst (mode := .certificate)
#print axioms goal0
end Hex.VirtualSubst.ProofProbe.Routes.HalfBoundCertificate
