/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Formula
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The local sign theorems: signs at a formal root `(u + v*√d)/w`, immediately to
its right, and at negative infinity.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly Filter Topology

/-! # Radical signs -/

/-- For `d ≥ 0`, `u + v*√d = 0` exactly when `u² - v²*d = 0` and `u*v ≤ 0`. -/
theorem radical_zero_iff {u v d : ℝ} (hd : 0 ≤ d) :
    (u ^ 2 - v ^ 2 * d = 0 ∧ u * v ≤ 0) ↔ u + v * √d = 0 := by
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg d
  constructor
  · rintro ⟨h1, h2⟩
    have hf : (u - v * √d) * (u + v * √d) = 0 := by rw [← hs] at h1; linear_combination h1
    rcases mul_eq_zero.mp hf with h | h
    · have hu : u = v * √d := by linarith
      have : v ^ 2 * √d ≤ 0 := by rw [hu] at h2; nlinarith
      have : v ^ 2 * √d = 0 := le_antisymm this (by positivity)
      rcases mul_eq_zero.mp this with h' | h'
      · have : v = 0 := by simpa using h'
        simp [this] at hu ⊢; exact hu
      · rw [h'] at hu ⊢; simp [hu]
    · exact h
  · intro h
    have hu : u = -(v * √d) := by linarith
    refine ⟨?_, ?_⟩
    · rw [hu]; linear_combination (v ^ 2) * hs
    · rw [hu]; nlinarith [sq_nonneg v]

/-- Positivity of `u + v*√d`, in the polynomial form of the substitution table. -/
def RadicalPos (u v d h : ℝ) : Prop :=
  (d = 0 ∧ 0 < u) ∨ (0 < d ∧ ((v = 0 ∧ 0 < u) ∨ (0 < v ∧ (0 ≤ u ∨ h < 0)) ∨
    (v < 0 ∧ 0 < u ∧ 0 < h)))

/-- For `d ≥ 0` and `h = u² - v²*d`, `RadicalPos u v d h` holds exactly when
`u + v*√d` is positive. -/
theorem radicalPos_iff {u v d h : ℝ} (hd : 0 ≤ d) (hh : h = u ^ 2 - v ^ 2 * d) :
    RadicalPos u v d h ↔ 0 < u + v * √d := by
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg d
  subst hh
  unfold RadicalPos
  constructor
  · rintro (⟨h0, hu⟩ | ⟨hd0, (⟨hv, hu⟩ | ⟨hv, hu | hH⟩ | ⟨hv, hu, hH⟩)⟩)
    · simp [h0, hu]
    · simp [hv, hu]
    · have : 0 < √d := Real.sqrt_pos.mpr hd0
      nlinarith [mul_pos hv this]
    · have : 0 < √d := Real.sqrt_pos.mpr hd0
      rw [← hs] at hH
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hv this]
    · have : 0 < √d := Real.sqrt_pos.mpr hd0
      rw [← hs] at hH
      by_contra hc
      push Not at hc
      nlinarith [mul_neg_of_neg_of_pos hv this]
  · intro h
    rcases hd.lt_or_eq with hd0 | hd0
    · right
      refine ⟨hd0, ?_⟩
      have : 0 < √d := Real.sqrt_pos.mpr hd0
      rcases lt_trichotomy v 0 with hv | hv | hv
      · right; right
        refine ⟨hv, ?_, ?_⟩
        · nlinarith [mul_neg_of_neg_of_pos hv this]
        · rw [← hs]; nlinarith [mul_neg_of_neg_of_pos hv this]
      · left; exact ⟨hv, by simpa [hv] using h⟩
      · right; left
        refine ⟨hv, ?_⟩
        by_cases hu : 0 ≤ u
        · exact Or.inl hu
        · right; push Not at hu; rw [← hs]; nlinarith [mul_pos hv this]
    · left; subst hd0; simp at h; exact ⟨rfl, h⟩

/-- Negate when `flip` holds. -/
def flipVal (flip : Bool) (x : ℝ) : ℝ := if flip then -x else x

/-- Applying `negCmp c` to `x` when `flip` holds, and `c` to `x` otherwise, is equivalent
to applying `c` to `flipVal flip x`. -/
theorem flip_cmp (flip : Bool) (c : Cmp) (x : ℝ) :
    (if flip then negCmp c else c).toProp x ↔ c.toProp (flipVal flip x) := by
  cases flip <;> simp [flipVal, negCmp_correct]

/-- The formula `posRadical flip U V d H` holds at `l` exactly when `RadicalPos` holds
of the evaluations of `U`, `V`, `d`, `H`, with `U` and `V` negated when `flip` holds. -/
theorem holds_posRadical (l : List ℝ) (flip : Bool) (U V d H : ListPoly) :
    holds l (posRadical flip U V d H) ↔
      RadicalPos (flipVal flip (ev l U)) (flipVal flip (ev l V)) (ev l d) (ev l H) := by
  simp only [posRadical, holds_mkOr, holds_mkAnd, holds_mkAtom, flip_cmp]
  have h0 : flipVal flip (ev l V) = 0 ↔ ev l V = 0 := by cases flip <;> simp [flipVal]
  simp only [RadicalPos, Cmp.toProp, h0]

/-- When `d` is nonnegative at `l`, `radicalSign U V d` describes the sign of
`U + V*√d` at `l`. -/
theorem radicalSign_correct (l : List ℝ) (U V d : ListPoly) (hd : 0 ≤ ev l d) :
    SignOf l (radicalSign U V d) (ev l U + ev l V * √(ev l d)) := by
  unfold radicalSign
  split
  · rename_i h
    have h0 : ev l V * √(ev l d) = 0 := by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · simp [ev_isEmpty h]
      · simp [ev_isEmpty h]
    rw [h0, add_zero]
    exact signOf_ofPoly l U
  · have hH : ev l (sub (mul U U) (mul (mul V V) d)) = ev l U ^ 2 - ev l V ^ 2 * ev l d := by
      simp only [ev_sub, ev_mul]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [holds_mkAnd, holds_mkAtom, Cmp.toProp, hH, ev_mul]
      exact radical_zero_iff hd
    · simp only [holds_posRadical, flipVal, Bool.false_eq_true, ↓reduceIte]
      exact radicalPos_iff hd hH
    · simp only [holds_posRadical, flipVal, ↓reduceIte]
      rw [radicalPos_iff hd (by rw [hH]; ring)]
      constructor <;> intro h <;> linarith

end Hex.VirtualSubst
