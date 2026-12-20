/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexVirtualSubstTheory

public section
namespace Hex.VirtualSubst.ProofProbe.Routes.AmGmCertificate
theorem goal0 : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (mode := .certificate)
theorem goal1 : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (mode := .certificate)
theorem goal2 : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (mode := .certificate)
#print axioms goal0
end Hex.VirtualSubst.ProofProbe.Routes.AmGmCertificate
