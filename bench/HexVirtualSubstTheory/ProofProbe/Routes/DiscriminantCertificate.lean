/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexVirtualSubstTheory

public section
namespace Hex.VirtualSubst.ProofProbe.Routes.DiscriminantCertificate
theorem goal0 : ∀ b : ℝ, b ^ 2 < 4 → ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by virtual_subst (mode := .certificate)
theorem goal1 : ∀ b : ℝ, b ^ 2 < 4 → ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by virtual_subst (mode := .certificate)
theorem goal2 : ∀ b : ℝ, b ^ 2 < 4 → ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by virtual_subst (mode := .certificate)
#print axioms goal0
end Hex.VirtualSubst.ProofProbe.Routes.DiscriminantCertificate
