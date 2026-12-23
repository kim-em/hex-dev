/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory

/-! `virtual_subst` on SPEC examples 1–3 in reflection mode, example 3 in certificate mode and
example 1 in refutation mode. Further examples cover the closed cubic handed to `rcf`, Gauss pivots,
selected hypotheses and the universal closure of a free real local. -/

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

/-- The closed cubic of SPEC example 4 takes the prenex hand-off to `rcf`. -/
theorem cubeRoot : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst

/-- Linear pivots on `y` and `x` leave `z` vacuous, although the input has degree twelve in `z`. -/
theorem gaussPivot : ∀ a : ℝ, ∃ x y z : ℝ, x = a + z ^ 12 ∧ y = x + 1 := by
  virtual_subst

/-- Selected hypotheses become antecedents of the reflected goal. -/
theorem mulPos (a b : ℝ) (h₁ : a > 0) (h₂ : b > 0) : a * b > 0 := by virtual_subst [h₁, h₂]

/-- A free real local is closed universally; the discriminant `a² + 4` is positive. -/
theorem monicRoot (a : ℝ) : ∃ x : ℝ, x ^ 2 + a * x - 1 = 0 := by virtual_subst

/--
info: 'Hex.VirtualSubst.ProofProbe.quadRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms quadRoot

end Hex.VirtualSubst.ProofProbe
