/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.BandFree
meta import Std.Tactic.Do

@[expose] public section

/-! `band_spec`: the result of one call of `Native.Signature.bandPortable`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native Std.Do

open Band in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 4000000 in
theorem band_spec (B : Band) (pre : B.Pre) :
    B.Result (Signature.bandPortable B.p B.columns B.pivots B.pivotVs B.slot B.w B.rows).1 := by
  generalize h : Signature.bandPortable B.p B.columns B.pivots B.pivotVs B.slot B.w B.rows = r
  apply Id.of_wp_run_eq h
  mvcgen
  case inv1 => exact ⇓⟨cur, dense, first, last⟩ => ⌜B.Init cur.prefix.length first last dense⌝
  case inv2 =>
    expose_names
    exact ⇓⟨i, dense⟩ => ⌜B.Fill cur i.prefix.length b.1 dense⌝
  case inv3 =>
    expose_names
    exact ⇓⟨cur, dense, last, rel, e, inv, lead, out, _⟩ =>
      ⌜B.Cols (first_1 + cur.prefix.length) 0 last dense rel e inv lead out⌝
  case inv4 =>
    expose_names
    exact ⇓⟨c, dense, _⟩ =>
      ⌜B.Cols cur c.prefix.length (max last_1 (col pc (m - 1))) dense rel_1 e_1 inv_1 lead_1 out_1⌝
  case inv5 =>
    expose_names
    exact ⇓⟨i, dense⟩ => ⌜B.Tail cur cur_1 (max last_1 (col pc (m - 1))) s v (1 + i.prefix.length)
      dense rel_1 e_1 inv_1 lead_1 out_1⌝
  case inv6 =>
    expose_names
    exact ⇓⟨c, dense, rel, e, inv, lead, out, _, _, owner⟩ =>
      ⌜B.Free cur c.prefix.length owner last_1 dense rel e inv lead out⌝
  case inv7 =>
    expose_names
    exact ⇓⟨a, _, v'⟩ => ⌜v' < B.p ∧ (v' : ZMod B.p) = (v : ZMod B.p) -
      ∑ a' ∈ Finset.range a.prefix.length, ((rel_2[cur_1]!)[a']! : ZMod B.p) * (e_2[a']! : ZMod B.p)⌝
  all_goals simp only [SPred.down_pure] at *
  case vc1 =>
    expose_names
    obtain ⟨hc, hlt⟩ := cursor_eq h_1
    obtain ⟨hi, hilt⟩ := cursor_eq h_3
    simp only [Nat.zero_add] at hc hlt hi hilt
    rw [← hi] at h_4
    rw [← hc] at h_2
    rw [List.length_append, List.length_singleton, ← hi]
    exact fill_step h_2 pre (by rw [hc]; exact hlt) h_4 (by rw [hi]; exact hilt)
  case vc2 =>
    expose_names
    obtain ⟨hc, hlt⟩ := cursor_eq h_1
    simp only [Nat.zero_add] at hc hlt
    rw [← hc] at h_2
    exact fill_start h_2 (by rw [hc]; exact hlt)
  case vc3 =>
    expose_names
    obtain ⟨hc, hlt⟩ := cursor_eq h_1
    simp only [Nat.zero_add] at hc hlt
    rw [prefix_length, Nat.sub_zero] at h_3
    rw [← hc] at h_2
    rw [List.length_append, List.length_singleton, ← hc]
    exact init_step h_2 pre (by rw [hc]; exact hlt) h_3
  case vc4 => exact init_start pre
  case vc5 =>
    expose_names
    obtain ⟨hc, hlt⟩ := cursor_eq h_2
    have hf : first_1 ≤ B.columns := h_1.first_le
    have h4 : B.Cols (first_1 + pref.length) 0 last_1 dense_1 rel_1 e_1 inv_1 lead_1 out_1 := h_4
    rw [prefix_length, Nat.add_sub_cancel' hf]
    exact cols_break h4 (by omega) (by omega)
  case vc6 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    have h5 : B.Cols cur 0 last_1 dense_1 rel_1 e_1 inv_1 lead_1 out_1 := by rw [hc]; exact h_5
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hc]
    exact cols_skip h5 h_4
  case vc7 =>
    expose_names
    obtain ⟨hc1, -⟩ := cursor_eq h_7
    simp only [Nat.zero_add] at hc1
    rw [← hc1] at h_9
    rw [List.length_append, List.length_singleton, ← hc1]
    exact apply_zero h_9 (beq_iff_eq.mp h_8)
  case vc8 =>
    expose_names
    obtain ⟨hi, hilt⟩ := cursor_eq h_10
    rw [← hi] at h_11
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hi]
    exact tail_step pre h_11 (by rw [hi]; exact hilt)
  case vc9 =>
    expose_names
    obtain ⟨-, hk⟩ := cursor_eq h_2
    obtain ⟨hc1, hlt1⟩ := cursor_eq h_7
    obtain ⟨hc, -⟩ := cursor_eq h_2
    simp only [Nat.zero_add] at hc1 hlt1
    rw [← hc1] at h_9
    exact tail_start pre h_9 (by rw [hc1]; exact hlt1) (by rw [hc]; exact hk) (bne_iff_ne.mp h_5)
      (le_max_right _ _) (fun h0 => h_8 (beq_iff_eq.mpr h0))
  case vc10 =>
    expose_names
    obtain ⟨hc1, -⟩ := cursor_eq h_7
    simp only [Nat.zero_add] at hc1
    obtain ⟨-, -, -, hm, -⟩ := pivot_facts pre h_10.k_lt (bne_iff_ne.mp h_5)
    have hm' : 0 < m := hm
    have hi : 1 + [1:m].toList.length = m := by rw [prefix_length]; omega
    rw [hi] at h_10
    rw [List.length_append, List.length_singleton, ← hc1]
    exact tail_done pre h_10 rfl
  case vc11 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    have h6 : B.Cols cur 0 last_1 dense_1 rel_1 e_1 inv_1 lead_1 out_1 := by rw [hc]; exact h_6
    exact h6.widen (le_max_left _ _)
  case vc12 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    rw [prefix_length, Nat.sub_zero] at h_7
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hc]
    exact apply_done h_7
  case vc13 =>
    expose_names
    obtain ⟨hi, -⟩ := cursor_eq h_9
    simp only [Nat.zero_add] at hi
    rw [← hi] at h_11
    rw [List.length_append, List.length_singleton, ← hi]
    exact fix_sub h_11
  case vc14 =>
    expose_names
    obtain ⟨hi, -⟩ := cursor_eq h_9
    simp only [Nat.zero_add] at hi
    rw [← hi] at h_11
    rw [List.length_append, List.length_singleton, ← hi]
    exact fix_skip h_11 h_10
  case vc15 =>
    expose_names
    obtain ⟨hc, hk⟩ := cursor_eq h_2
    obtain ⟨hc1, hlt1⟩ := cursor_eq h_7
    simp only [Nat.zero_add] at hc1 hlt1
    exact fix_start (h_8.shape.cell cur_1 (by rw [hc1]; exact hlt1) cur (by rw [hc]; exact hk)) _ _ _
  case vc17 =>
    expose_names
    obtain ⟨hc, hk⟩ := cursor_eq h_2
    obtain ⟨hc1, hlt1⟩ := cursor_eq h_7
    simp only [Nat.zero_add] at hc1 hlt1
    rw [← hc1] at h_8
    rw [prefix_length, Nat.sub_zero] at h_11
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h_9
    rw [List.length_append, List.length_singleton, ← hc1]
    exact free_cancel pre h_8 (by rw [hc1]; exact hlt1) (by rw [hc]; exact hk) h_11 h_9.1 h_9.2
  case vc18 =>
    expose_names
    obtain ⟨hc, hk⟩ := cursor_eq h_2
    obtain ⟨hc1, hlt1⟩ := cursor_eq h_7
    simp only [Nat.zero_add] at hc1 hlt1
    rw [← hc1] at h_8
    rw [prefix_length, Nat.sub_zero] at h_12
    have hv0 : v_1 ≠ 0 := bne_iff_ne.mp h_11
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and, Bool.not_eq_true'] at h_9 h_10
    rw [List.length_append, List.length_singleton, ← hc1]
    exact free_lead pre h_8 (by rw [hc1]; exact hlt1) (by rw [hc]; exact hk)
      (Classical.not_not.mp fun h0 => h_5 (bne_iff_ne.mpr h0)) h_12 hv0 h_10.2 (h_9 hv0)
  case vc19 =>
    expose_names
    simp only [Bool.and_eq_true] at h_10
    exact absurd h_10.1 h_11
  case vc20 =>
    expose_names
    obtain ⟨hc, hk⟩ := cursor_eq h_2
    obtain ⟨hc1, hlt1⟩ := cursor_eq h_7
    simp only [Nat.zero_add] at hc1 hlt1
    rw [← hc1] at h_8
    rw [prefix_length, Nat.sub_zero] at h_12
    have hv0 : v_1 ≠ 0 := bne_iff_ne.mp h_11
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and, Bool.not_eq_true'] at h_9 h_10
    rw [List.length_append, List.length_singleton, ← hc1]
    exact free_push pre h_8 (by rw [hc1]; exact hlt1) (by rw [hc]; exact hk)
      (Classical.not_not.mp fun h0 => h_5 (bne_iff_ne.mpr h0)) h_12 hv0 (by simpa using h_10 hv0)
      (h_9 hv0)
  case vc21 =>
    expose_names
    obtain ⟨hc, hk⟩ := cursor_eq h_2
    obtain ⟨hc1, hlt1⟩ := cursor_eq h_7
    simp only [Nat.zero_add] at hc1 hlt1
    rw [← hc1] at h_8
    rw [prefix_length, Nat.sub_zero] at h_12
    rw [List.length_append, List.length_singleton, ← hc1]
    exact free_zero pre h_8 (by rw [hc1]; exact hlt1) (by rw [hc]; exact hk) h_12
      (by simpa using h_11)
  case vc22 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    have h6 : B.Cols cur 0 last_1 dense_1 rel_1 e_1 inv_1 lead_1 out_1 := by rw [hc]; exact h_6
    exact free_start h6
  case vc23 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    rw [prefix_length, Nat.sub_zero] at h_7
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hc]
    exact free_done h_7
  case vc24 =>
    expose_names
    rw [prefix_length, Nat.sub_zero] at h_1
    exact cols_start h_1
  case vc25 =>
    expose_names
    have hf : r_1.2.1 ≤ B.columns := h_1.first_le
    rw [prefix_length, Nat.add_sub_cancel' hf] at h_2
    exact cols_result h_2

end HexGroebnerTheory.Refines.Ordered
