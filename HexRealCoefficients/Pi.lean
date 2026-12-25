/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Pi.Bounds

public section

/-! An `rcf_constant` registration of `Real.pi` whose enclosure at a request `δ > 0` is
intended to have width at most `δ`, so that it refines past any rational other than `π`.
The registration proves containment only; the width bound is not yet a theorem (#12450).

Requests at `2⁻⁶⁰` and above get Mathlib's twenty-digit bounds `Real.pi_gt_d20` and
`Real.pi_lt_d20`, which are cheap for the tactic to use. Finer requests use
Machin's formula `π = 16 arctan (1/5) - 4 arctan (1/239)`. The series of
`arctan (1/m)` is alternating with decreasing terms, so its partial sums with an
even and an odd number of terms enclose it; the request sets the number of terms,
and the endpoints are rounded outward to decimals.

Import this module, or the `HexRealCoefficients` umbrella, to use `π` in `rcf` goals. It is not
imported by `HexRealCoefficients.Basic`, so a caller registering its own `π` imports that
instead, since a second registration would be rejected as a duplicate. -/

namespace Hex.RCF.RealCoefficients

open Hex.OrderedFn.Oracle Filter Topology Finset

/-- The partial sum `∑ i < n, (-1) ^ i / ((2 i + 1) m ^ (2 i + 1))` of the series of
`arctan (1 / m)`. -/
@[expose] def arctanSum (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => arctanSum m n + (-1) ^ n / ((2 * n + 1) * (m : ℚ) ^ (2 * n + 1))

/-- The `i`-th term of the series of `arctan (1 / m)`, without its sign. -/
noncomputable def arctanTerm (m i : ℕ) : ℝ := (m : ℝ)⁻¹ ^ (2 * i + 1) / (2 * i + 1)

/-- `arctanSum m n` is the signed sum of the first `n` terms `arctanTerm m i`. -/
theorem arctanSum_cast (m n : ℕ) :
    (arctanSum m n : ℝ) = ∑ i ∈ range n, (-1) ^ i * arctanTerm m i := by
  induction n with
  | zero => simp [arctanSum]
  | succ n ih =>
      rw [arctanSum, sum_range_succ, ← ih, arctanTerm]
      push_cast
      simp only [inv_pow, div_eq_mul_inv, mul_inv]
      ring

/-- For `m ≥ 1`, the terms `arctanTerm m i` decrease in `i`. -/
theorem arctanTerm_antitone {m : ℕ} (hm : 1 ≤ m) : Antitone (arctanTerm m) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hx : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  have hx1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  unfold arctanTerm
  exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1 (by omega)) (by positivity)
    (by push_cast; linarith)

/-- For `m ≥ 2`, the partial sums of the series of `arctan (1 / m)` converge to it. -/
theorem arctanSum_tendsto {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * arctanTerm m i) atTop
      (𝓝 (Real.arctan (m : ℝ)⁻¹)) := by
  have hx : ‖(m : ℝ)⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hm)
  convert (Real.hasSum_arctan hx).tendsto_sum_nat using 3 with n i
  rw [arctanTerm]
  push_cast
  ring

/-- Partial sums with `2 k` and `2 k + 1` terms enclose `arctan (1 / m)`. -/
theorem arctanSum_le {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (arctanSum m (2 * k) : ℝ) ≤ Real.arctan (m : ℝ)⁻¹ ∧
      Real.arctan (m : ℝ)⁻¹ ≤ arctanSum m (2 * k + 1) := by
  rw [arctanSum_cast, arctanSum_cast]
  have anti := arctanTerm_antitone (m := m) (by omega)
  exact ⟨anti.alternating_series_le_tendsto (arctanSum_tendsto hm) k,
    anti.tendsto_le_alternating_series (arctanSum_tendsto hm) k⟩

/-- The lower bound of `π` from `k` pairs of terms. -/
@[expose] def piLower (k : ℕ) : ℚ := 16 * arctanSum 5 (2 * k) - 4 * arctanSum 239 (2 * k + 1)

/-- The upper bound of `π` from `k` pairs of terms. -/
@[expose] def piUpper (k : ℕ) : ℚ := 16 * arctanSum 5 (2 * k + 1) - 4 * arctanSum 239 (2 * k)

/-- `piLower k ≤ π ≤ piUpper k` for every `k`. -/
theorem pi_mem (k : ℕ) : (piLower k : ℝ) ≤ Real.pi ∧ Real.pi ≤ piUpper k := by
  have machin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  obtain ⟨a, b⟩ := arctanSum_le (m := 5) (by norm_num) k
  obtain ⟨c, d⟩ := arctanSum_le (m := 239) (by norm_num) k
  push_cast at a b c d
  simp only [piLower, piUpper]
  push_cast
  constructor <;> linarith

/-- `q` rounded down to `d` decimal places. -/
@[expose] def roundDown (q : ℚ) (d : ℕ) : ℚ := ⌊q * 10 ^ d⌋ / 10 ^ d

/-- `q` rounded up to `d` decimal places. -/
@[expose] def roundUp (q : ℚ) (d : ℕ) : ℚ := ⌈q * 10 ^ d⌉ / 10 ^ d

/-- Rounding down does not increase a rational. -/
theorem roundDown_le (q : ℚ) (d : ℕ) : roundDown q d ≤ q := by
  rw [roundDown, div_le_iff₀ (by positivity)]
  exact Int.floor_le _

/-- Rounding up does not decrease a rational. -/
theorem le_roundUp (q : ℚ) (d : ℕ) : q ≤ roundUp q d := by
  rw [roundUp, le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- The number of term pairs for a request `δ`, at least 8. The series give width at most
`20 / 5 ^ (4 k + 1) = 4 / 625 ^ k`, and rounding outward to `3 k - 3` decimal places adds at
most `2000 / 1000 ^ k`, which for `k ≥ 8` is below `47 / 625 ^ k`. The width is then below
`51 / 625 ^ k < 64 / 2 ^ (9 k)`, and `2 ^ (9 k)` exceeds `⌈64 / δ⌉`. The minimum keeps coarse
requests at width about `10⁻²¹`, with 21 decimal places. -/
@[expose] def piTerms (δ : ℚ) : ℕ := max 8 (Nat.log2 ⌈64 / δ⌉.toNat / 9 + 1)

/-- The lower bound of `π` at `piTerms δ`, rounded down to `3 k - 3` decimal places. -/
@[expose] def piBoundsLower (δ : ℚ) : ℚ := roundDown (piLower (piTerms δ)) (3 * piTerms δ - 3)

/-- The upper bound of `π` at `piTerms δ`, rounded up to `3 k - 3` decimal places. -/
@[expose] def piBoundsUpper (δ : ℚ) : ℚ := roundUp (piUpper (piTerms δ)) (3 * piTerms δ - 3)

/-- `piBoundsLower δ ≤ π ≤ piBoundsUpper δ` for every `δ`. -/
theorem pi_mem_bounds (δ : ℚ) :
    (piBoundsLower δ : ℝ) ≤ Real.pi ∧ Real.pi ≤ piBoundsUpper δ := by
  obtain ⟨lo, hi⟩ := pi_mem (piTerms δ)
  constructor
  · exact le_trans (by exact_mod_cast roundDown_le _ _) lo
  · exact le_trans hi (by exact_mod_cast le_roundUp _ _)

/-- Mathlib's twenty-digit bounds `Real.pi_gt_d20` and `Real.pi_lt_d20`, of width `10⁻²⁰`. -/
@[expose] def piDigits : Bounds :=
  ⟨mkRat 314159265358979323846 (10 ^ 20), mkRat 314159265358979323847 (10 ^ 20), by
    norm_num⟩

/-- `piDigits` contains `π`. -/
theorem pi_mem_digits : Contains piDigits Real.pi := by
  norm_num [Contains, piDigits]
  constructor
  · linarith [Real.pi_gt_d20]
  · linarith [Real.pi_lt_d20]

/-- Enclosures of `π`, intended to have width at most `δ` for every `δ > 0` (unproved,
#12450): Mathlib's twenty-digit bounds for requests at `2⁻⁶⁰` and above, the series below.
The fixed bounds are cheaper for the tactic to use. A request `δ ≤ 0` gets the series at
eight pairs, still a valid enclosure. -/
@[expose] def piBounds (δ : ℚ) : Bounds :=
  if 1 / 2 ^ 60 ≤ δ then piDigits else
  ⟨piBoundsLower δ, piBoundsUpper δ, by
    exact_mod_cast (pi_mem_bounds δ).1.trans (pi_mem_bounds δ).2⟩

/-- Every enclosure `piBounds δ` contains `π`. This is the registration's containment; it
says nothing about width. -/
theorem pi_mem_piBounds (δ : ℚ) : Contains (piBounds δ) Real.pi := by
  unfold piBounds
  split
  · exact pi_mem_digits
  · exact pi_mem_bounds δ

/-- The `rcf_constant` registration of `Real.pi`, with approximations `piBounds` and their
containment `pi_mem_piBounds`. -/
@[rcf_constant, expose] def pi : Registration Real.pi where
  version := 2
  approximation := piBounds
  containment δ _ := pi_mem_piBounds δ

end Hex.RCF.RealCoefficients
