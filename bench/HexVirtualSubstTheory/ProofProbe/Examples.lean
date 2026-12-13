/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory

/-! `virtual_subst` on the SPEC's acceptance examples. -/

public section
namespace Hex.VirtualSubst.ProofProbe

/-- SPEC example 1: two universals over one quadratic atom. -/
theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst

/-- SPEC example 2: a biconditional over three parameters (nested route). -/
theorem quadRoot : ∀ a b c : ℝ, (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔
    (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by virtual_subst

/-- SPEC example 3: alternation with a strict bound. -/
theorem halfBound : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst

/-- SPEC example 3 by the certificate route. -/
theorem halfBoundCert : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by
  virtual_subst (mode := .certificate)

/-- SPEC example 1 by the refutation route. -/
theorem amGmRefute : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (mode := .refute)

/--
info: 'Hex.VirtualSubst.ProofProbe.quadRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadRoot

end Hex.VirtualSubst.ProofProbe
