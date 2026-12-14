/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Signature.Cover

public section

/-! Signatures of the outputs of ordered elimination.

Let row `j` have an exact label `s j`. If every row before `k` has a strictly
smaller signature, then reducing row `k` by a combination of earlier rows keeps
its signature: a pivot `c • (g k - v)` with `c ≠ 0` has exact label `s k`
(`label_pivot`), and a row lying in the span of the earlier rows gives a syzygy
of signature `s k` (`label_zero`). A row installed unreduced keeps its label
(`label_scale`). -/

namespace HexGroebnerTheory.Refines.Ordered
open HexGroebnerTheory.Signature

variable {σ : Type*} {K : Type*} [Field K] {m : MonomialOrder σ} {r : ℕ}
  {f : Fin r → MvPolynomial σ K}

private theorem eval_const (c : K) (u : Fin r → MvPolynomial σ K) : eval f (c • u) = c • eval f u := by
  simp [eval, Finset.smul_sum]

private theorem sig_const {c : K} (hc : c ≠ 0) (u : Fin r → MvPolynomial σ K) :
    sig m f (c • u) = sig m f u := by
  refine le_antisymm (sig_le_iff.mpr fun s hs => le_sig ?_) (sig_le_iff.mpr fun s hs => le_sig ?_)
  · rw [coeff_smul] at hs; exact right_ne_zero_of_mul hs
  · rw [coeff_smul]; exact mul_ne_zero hc hs

/-- A combination of labelled rows of signature below `T` is the image of a
module element of signature below `T`. -/
private theorem below {g : ℕ → MvPolynomial σ K} {s : ℕ → Term m f} {k : ℕ} {T : Term m f}
    (hl : ∀ j < k, Labelled m f (s j) (g j)) (hlt : ∀ j < k, s j < T) {v : MvPolynomial σ K}
    (hv : v ∈ Submodule.span K {p | ∃ j < k, p = g j}) :
    ∃ w, eval f w = v ∧ sig m f w < ↑T := by
  induction hv using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨u, hu, hs⟩ := hl j hj
    exact ⟨u, hu, by rw [hs]; exact WithBot.coe_lt_coe.mpr (hlt j hj)⟩
  | zero => exact ⟨0, by simp [eval], by rw [sig_eq_bot.mpr rfl]; exact WithBot.bot_lt_coe _⟩
  | add p q _ _ hp hq =>
    obtain ⟨u, hu, hus⟩ := hp
    obtain ⟨w, hw, hws⟩ := hq
    exact ⟨u + w, by rw [eval_add, hu, hw], (sig_add_le u w).trans_lt (max_lt hus hws)⟩
  | smul a p _ hp =>
    obtain ⟨u, hu, hus⟩ := hp
    by_cases ha : a = 0
    · subst ha
      exact ⟨0, by simp [eval], by rw [sig_eq_bot.mpr rfl]; exact WithBot.bot_lt_coe _⟩
    · exact ⟨a • u, by rw [eval_const, hu], by rw [sig_const ha]; exact hus⟩

/-- A row reduced by earlier rows of strictly smaller signature keeps its
signature. -/
theorem label_pivot {g : ℕ → MvPolynomial σ K} {s : ℕ → Term m f} {k : ℕ}
    (hl : ∀ j ≤ k, Labelled m f (s j) (g j)) (hlt : ∀ j < k, s j < s k) {c : K} (hc : c ≠ 0)
    {v : MvPolynomial σ K} (hv : v ∈ Submodule.span K {p | ∃ j < k, p = g j}) :
    Labelled m f (s k) (c • (g k - v)) := by
  obtain ⟨w, hw, hws⟩ := below (fun j hj => hl j hj.le) hlt hv
  obtain ⟨u, hu, hus⟩ := hl k le_rfl
  refine ⟨c • (u - w), by rw [eval_const, eval_sub, hu, hw], ?_⟩
  rw [sig_const hc, sub_eq_add_neg, sig_add_of_lt (by rw [sig_neg, hus]; exact hws), hus]

/-- A row in the span of earlier rows of strictly smaller signature gives a
syzygy of its signature. -/
theorem label_zero {g : ℕ → MvPolynomial σ K} {s : ℕ → Term m f} {k : ℕ}
    (hl : ∀ j ≤ k, Labelled m f (s j) (g j)) (hlt : ∀ j < k, s j < s k)
    (hz : g k ∈ Submodule.span K {p | ∃ j < k, p = g j}) : Syzygy m f (s k) := by
  obtain ⟨z, hz, hzs⟩ := label_pivot hl hlt one_ne_zero hz
  exact ⟨z, by rw [hz, sub_self, smul_zero], hzs⟩

/-- A nonzero multiple of a labelled row keeps its label. -/
theorem label_scale {s : Term m f} {g : MvPolynomial σ K} (h : Labelled m f s g) {c : K} (hc : c ≠ 0) :
    Labelled m f s (c • g) := by
  obtain ⟨u, hu, hus⟩ := h
  exact ⟨c • u, by rw [eval_const, hu], by rw [sig_const hc, hus]⟩

end HexGroebnerTheory.Refines.Ordered
