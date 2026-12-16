/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.LocalSigns
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/-!
# Local sign conformance checks

Examples of infinitesimal samples of `HexRealClosureTheory.LocalSigns` realized at ordinary real
points.

- **Oracle:** none (each property is a theorem or `example`, checked by the kernel; the expected
  signs are hand-derived from the first nonvanishing derivative, and for the ray sample from the
  leading coefficient)
- **Mode:** always
- **Covered operations:**
  - `LocalSign.right`
  - `LocalSign.left`
  - `LocalSign.exists_right`
  - `LocalSign.exists_atTop`
- **Covered properties:**
  - `X² - 2` is positive just right of `√2` and negative just left of it (`right_sqrt_two`,
    `left_sqrt_two`)
  - the sample `√2 + ε` below the boundary `2` is realized by a real `x ∈ (√2, 2)` with
    `x² - 2 > 0` and `x - 2 < 0`
  - the ray sample `1/ε` is realized by a real `x > 5` with `x³ - 7x > 0`
- **Covered edge cases:**
  - an unbounded ray sample
-/

namespace Hex.RealClosure.LocalSign.Tests

open Polynomial

private theorem pos_of_sign {a : ℝ} (h : (SignType.sign a : Int) = 1) : 0 < a := by
  rcases lt_trichotomy a 0 with h' | h' | h'
  · rw [sign_neg h'] at h; simp at h
  · subst h'; simp at h
  · exact h'

private theorem neg_of_sign {a : ℝ} (h : (SignType.sign a : Int) = -1) : a < 0 := by
  rcases lt_trichotomy a 0 with h' | h' | h'
  · exact h'
  · subst h'; simp at h
  · rw [sign_pos h'] at h; simp at h

private theorem sqrt_two_root : ((X ^ 2 - C 2 : ℝ[X])).eval (Real.sqrt 2) = 0 := by
  simp

private theorem derivative_value :
    (derivative^[1] (X ^ 2 - C 2 : ℝ[X])).eval (Real.sqrt 2) = 2 * Real.sqrt 2 := by
  simp; ring

private theorem derivative_ne : (derivative^[1] (X ^ 2 - C 2 : ℝ[X])).eval (Real.sqrt 2) ≠ 0 := by
  rw [derivative_value]; positivity

/-- At `√2+ε` the polynomial `X²−2` is positive, from the sign of its first
derivative at the selected root. -/
theorem right_sqrt_two : right (X ^ 2 - C 2) (Real.sqrt 2) = 1 := by
  rw [right_eq_of_derivative _ _ 1 (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact sqrt_two_root) derivative_ne, derivative_value,
    sign_pos (by positivity)]
  rfl

/-- At `√2−ε` the parity of the first nonzero derivative makes it negative. -/
theorem left_sqrt_two : left (X ^ 2 - C 2) (Real.sqrt 2) = -1 := by
  rw [left_eq_of_derivative _ _ 1 (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact sqrt_two_root) derivative_ne, derivative_value,
    sign_pos (by positivity)]
  rfl

/-- The joint sample `√2+ε` below the upper boundary `2` gives one real point
where `X²−2` is positive and `X−2` is negative. -/
example : ∃ x : ℝ, Real.sqrt 2 < x ∧ x < 2 ∧ 0 < x ^ 2 - 2 ∧ x - 2 < 0 := by
  have bound : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨x, lower, upper, signs⟩ := exists_right [X ^ 2 - C 2, X - C 2] bound
  have first := signs _ (List.mem_cons_self ..)
  rw [right_sqrt_two] at first
  have second := signs (X - C 2) (by simp)
  rw [right_eq_of_derivative _ _ 0 (fun j hj => absurd hj (Nat.not_lt_zero j))
    (by simp; linarith)] at second
  simp only [eval_sub, eval_pow, eval_X, eval_C] at first second
  refine ⟨x, lower, upper, ?_, ?_⟩
  · exact pos_of_sign first
  · have : (SignType.sign (Real.sqrt 2 - 2) : Int) = -1 := by
      rw [sign_neg (by linarith)]; rfl
    simp only [Function.iterate_zero, id_eq, eval_sub, eval_X, eval_C, this] at second
    exact neg_of_sign second

/-- A ray sample `1/ε` realizes the leading-coefficient signs at one real point. -/
example : ∃ x : ℝ, 5 < x ∧ 0 < x ^ 3 - 7 * x := by
  obtain ⟨x, bound, signs⟩ := exists_atTop [X ^ 3 - C 7 * X] 5
  have sign := signs _ (List.mem_cons_self ..)
  have lead : (X ^ 3 - C 7 * X : ℝ[X]).leadingCoeff = 1 := by
    rw [leadingCoeff_sub_of_degree_lt] <;> simp
  unfold Hex.RealClosure.LocalSign.atTop at sign
  rw [lead, sign_one] at sign
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at sign
  exact ⟨x, bound, pos_of_sign sign⟩

end Hex.RealClosure.LocalSign.Tests
