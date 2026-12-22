/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.StepLoop
meta import Std.Tactic.Do

@[expose] public section

/-! `step_spec`: a successful call of `Native.Signature.stepCore` satisfies
`Call.Spec`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native Std.Do

namespace Checks

theorem frame {p columns start : Nat} {rows values pcs pvs : Array ByteArray} {modes slots : ByteArray}
    (h : ¬(decide (p < 3) || decide (p ≥ 2147483648) || values.size != rows.size ||
      modes.size != rows.size || decide (start > rows.size) || pvs.size != pcs.size ||
      slots.size != 4 * columns) = true) :
    3 ≤ p ∧ p < 2147483648 ∧ start ≤ rows.size ∧ pvs.size = pcs.size ∧ slots.size = 4 * columns := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h
  omega

theorem step {P : Nat → Prop} {pref : List Nat} {cur : Nat} (hc : cur = pref.length)
    (h : ∀ i < pref.length, P i) (hcur : P cur) : ∀ i < (pref ++ [cur]).length, P i := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact h i hi
  · rw [← hc]; exact hcur

theorem pivot {c : Bool} {n x y k : Nat} (h3 : ¬(!c || n == 0 || x != 1) = true) (h4 : ¬(y != k) = true) :
    c = true ∧ n ≠ 0 ∧ x = 1 ∧ y = k := by
  cases c <;> simp_all

theorem column {s m k : Nat} {y : Nat} (h : ¬(decide (s > m) || s != 0 && y != k) = true) :
    s ≤ m ∧ (s ≠ 0 → y = k) := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or,
    not_and, Decidable.not_not] at h
  exact ⟨by omega, h.2⟩

theorem canon {m : UInt8} {c : Bool} (h : ¬(decide (m > 2) || !c) = true) : c = true := by
  cases c <;> simp_all

theorem nz {n : Nat} (h : ¬(n == 0) = true) : 0 < n := by
  simp at h; omega

theorem free {a : Bool} {x : Nat} (h : (a && x == 0) = true) : x = 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem one {x : Nat} (h : ¬(x != 1) = true) : x = 1 := by simpa using h

theorem lt_rows {s b l n : Nat} (h : ¬(decide (s ≥ b) || decide (l ≥ n)) = true) : l < n := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h; omega

theorem nz2 {n : Nat} {a : Bool} (h : ¬(n == 0 || a) = true) : 0 < n := by
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h; omega

theorem mode {a b : UInt8} (h : ¬(a == b) = true) : a ≠ b := fun he => h (by simp [he])

theorem empty {α : Type} {a : Array α} (h : a.isEmpty = true) : a = #[] := by
  simpa using h

theorem nonempty {α : Type} {a : Array α} (h : ¬a.isEmpty = true) : a ≠ #[] := by
  simpa using h

end Checks

open Call Checks

set_option linter.deprecated.syntax false in
set_option maxHeartbeats 16000000 in
/-- A successful call of `stepCore` on a prime modulus, with fewer than `2^32`
columns and input pivots in the span of the rows before `start`, satisfies
`Call.Spec`. -/
theorem step_spec (p : UInt64) (columns : Nat) (rows values : Array ByteArray)
    (modes : ByteArray) (start : Nat) (pivotColumns pivotValues : Array ByteArray)
    (slots : ByteArray) (budget cap : Nat) (hp : p.toNat.Prime) (hcol : columns < 2 ^ 32)
    (hpiv : ∀ i < pivotColumns.size,
      packedVec p.toNat (width p.toNat) pivotColumns[i]! pivotValues[i]! ∈
        (Call.mk p.toNat columns rows values modes start pivotColumns pivotValues slots).V start) :
    (Signature.stepCore p columns rows values modes start pivotColumns pivotValues slots budget cap).status = 1 →
      (Call.mk p.toNat columns rows values modes start pivotColumns pivotValues slots).Spec
        (Signature.stepCore p columns rows values modes start pivotColumns pivotValues slots budget cap) := by
  generalize h : Signature.stepCore p columns rows values modes start pivotColumns pivotValues slots budget cap = r
  set C : Call := ⟨p.toNat, columns, rows, values, modes, start, pivotColumns, pivotValues, slots⟩ with hC
  have hp64 : C.p < 2 ^ 64 := by have := p.toNat_lt; simpa using this
  apply Id.of_wp_run_eq h
  mvcgen
  case inv1 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur _ => ⌜∀ i < cur.prefix.length,
        Signature.canonical p_1 w columns pivotColumns[i]! pivotValues[i]! = true ∧
        pivotColumns[i]!.size ≠ 0 ∧ read pivotValues[i]! w 0 = 1 ∧
        read slots 4 (4 * read pivotColumns[i]! 4 0) = i + 1⌝)
      (onReturn := fun ret _ => ⌜ret.status ≠ 1⌝)
  case inv2 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur _ => ⌜∀ c < cur.prefix.length, read slots 4 (4 * c) ≤ pivotColumns.size ∧
        (read slots 4 (4 * c) ≠ 0 → read pivotColumns[read slots 4 (4 * c) - 1]! 4 0 = c)⌝)
      (onReturn := fun ret _ => ⌜ret.status ≠ 1⌝)
  case inv3 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur ⟨ps, pvs, sl, ks, _, _, _, _, nx, rr⟩ =>
        ⌜C.Loop (cur.suffix = []) cur.prefix.length nx rr ps pvs sl ks⌝)
      (onReturn := fun ret _ => ⌜ret.status ≠ 1⌝)
  case inv4 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun _ ⟨ks, _, bd, ll⟩ => ⌜C.Form r_3 kinds ks bd ll⌝)
      (onReturn := fun ret _ => ⌜ret.status ≠ 1⌝)
  case inv5 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur ⟨ps, pvs, sl, ks⟩ => ⌜C.Inst r_4.2.1 r_4.2.2.2.1 r_4.2.2.2.2
        (Signature.bandPortable p_1 columns pivots pivotVs slot w
          (r_4.2.2.2.1.map fun b => (rows[b]!, values[b]!))).1
        pivots pivotVs cur.prefix.length ps pvs sl ks⌝)
      (onReturn := fun ret _ => ⌜ret.status ≠ 1⌝)
  case inv6 =>
    expose_names
    exact ⇓⟨cur, oc, ov⟩ => ⌜oc = (cur.prefix.map Prod.fst).foldl (Gather.push 4) {} ∧
      ov = (cur.prefix.map fun x => x.2 * inv % p_1).foldl (Gather.push w) {}⌝
  all_goals (try simp only [SPred.down_pure, SPred.and_nil, SPred.or_nil, SPred.exists_nil, ULift.down_up,
    true_and, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left',
    exists_false, or_false, false_or] at *)
  case vc1 => exact fun h => absurd h (by decide)
  case vc2 => decide
  case vc3 => decide
  case vc4 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    obtain ⟨c1, c2, c3, c4⟩ := pivot h_3 h_4
    exact step (by omega) (early_cont h_5) ⟨c1, c2, c3, by rw [c4]⟩
  case vc5 => exact fun i hi => absurd hi (by simp)
  case vc6 => expose_names; exact fun hs => absurd hs (early_ret (Q := fun a : Signature.Step => a.status ≠ 1) h_2 h_3)
  case vc7 => decide
  case vc8 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_3
    exact step (by omega) (early_cont h_6) (column h_4)
  case vc9 => exact fun i hi => absurd hi (by simp)
  case vc10 => expose_names; exact fun hs => absurd hs (early_ret (Q := fun a : Signature.Step => a.status ≠ 1) h_3 h_5)
  case vc13 => decide
  case vc15 => decide
  case vc19 => decide
  case vc26 => decide
  case vc35 => expose_names; exact fun hs => absurd hs (early_ret (Q := fun a : Signature.Step => a.status ≠ 1) h_4 h_7)
  case vc34 =>
    expose_names
    obtain ⟨-, -, hs, hsz, hsl⟩ := frame h_1
    have h1 := early_cont' h_2 h_4
    have h2 := early_cont' h_3 h_5
    exact loop_start (C := C)
      (table_of_checks hsz hsl (fun i hi => h1 i (by rw [prefix_length]; simpa using hi))
        (fun c hc => h2 c (by rw [prefix_length]; simpa using hc))) hs hpiv
  case vc36 =>
    expose_names
    obtain ⟨-, -, hs, hsz, hsl⟩ := frame h_1
    have h1 := early_cont' h_2 h_5
    have h2 := early_cont' h_3 h_6
    have T0 : Table C.p C.w C.columns C.pivots C.pivotVs C.slots :=
      table_of_checks hsz hsl (fun i hi => h1 i (by rw [prefix_length]; simpa using hi))
        (fun c hc => h2 c (by rw [prefix_length]; simpa using hc))
    exact spec_of_main T0 ((early_cont' h_4 h_7).1 trivial) _ rfl rfl rfl rfl
  case vc11 =>
    expose_names
    have hL := early_cont h_8
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hn : next = C.rows.size := hL.next
    have hle : r_3 ≤ C.rows.size := hm.le
    have hge : C.rows.size ≤ r_3 := h_5
    exact loop_break (by rw [hn, show C.rows.size = r_3 by omega]; exact hm)
  case vc12 => expose_names; exact loop_break (early_cont h_9).main
  case vc14 =>
    expose_names
    have hL := early_cont h_11
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hr : r_3 < C.rows.size := Nat.lt_of_not_le h_5
    exact loop_next h_4 rfl hL (Nat.lt_succ_self _) (hm.empty hr (beq_iff_eq.mp h_8))
  case vc16 =>
    expose_names
    have hL := early_cont h_13
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hr : r_3 < C.rows.size := Nat.lt_of_not_le h_5
    have hp31 : p_1 < 2147483648 := (frame h_1).2.1
    have hp32 : C.p ≤ 2 ^ 32 := Nat.le_of_lt (Nat.lt_trans hp31 (by norm_num))
    exact loop_next h_4 rfl hL (Nat.lt_succ_self _)
      (hm.install hr hp hp32 hcol (canonical_spec (canon h_7)) (nz h_8) (free h_9) (one h_10))
  case vc17 =>
    expose_names
    have hL := early_cont h_13
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hr : r_3 < C.rows.size := Nat.lt_of_not_le h_5
    exact loop_next h_4 rfl hL (Nat.lt_succ_self _) (hm.skip hr (beq_iff_eq.mp h_10))
  case vc18 => expose_names; exact early_cont h_16
  case vc20 => expose_names; exact early_cont h_18
  case vc21 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_18).main
    exact (early_cont h_19).skip hm.start_le hm.size (lt_rows h_12) (beq_iff_eq.mp h_15)
  case vc22 =>
    expose_names
    exact (early_cont h_19).push (lt_rows h_12) (canonical_spec (canon h_13)) (nz2 h_14) (Checks.mode h_15)
  case vc23 =>
    expose_names
    exact form_start (Nat.lt_of_not_le h_5) (canonical_spec (canon h_7)) (nz h_8) (Checks.mode h_10)
  case vc24 => expose_names; exact early_ret (Q := fun a : Signature.Step => a.status ≠ 1) h_11 h_15
  case vc25 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_16).main
    have hf : C.Form r_3 kinds r_4.2.1 r_4.2.2.2.1 r_4.2.2.2.2 := early_cont' h_11 h_17
    have hres := band_spec (C.bandOf pivots pivotVs slot r_4.2.2.2.1)
      (bandOf_pre hf hp hp64 hm.table)
    obtain ⟨hc, hb⟩ := cursor_eq h_12
    have := inst_empty hm hf (early_cont h_18) (by rw [Nat.zero_add] at hb; exact hb)
      (by rw [show pref_1.length = cur_1 by omega]; exact empty h_13)
    rw [List.length_append, List.length_singleton]; exact this
  case vc27 =>
    expose_names
    refine ⟨?_, ?_⟩ <;> simp only [h_16.1, h_16.2, push32_eq, pushValue_eq, List.map_append,
      List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  case vc28 => exact ⟨rfl, rfl⟩
  case vc29 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_18).main
    have hf : C.Form r_3 kinds r_4.2.1 r_4.2.2.2.1 r_4.2.2.2.2 := early_cont' h_11 h_19
    have hres := band_spec (C.bandOf pivots pivotVs slot r_4.2.2.2.1)
      (bandOf_pre hf hp hp64 hm.table)
    have hp31 : p_1 < 2147483648 := (frame h_1).2.1
    have hp32 : C.p ≤ 2 ^ 32 := Nat.le_of_lt (Nat.lt_trans hp31 (by norm_num))
    obtain ⟨hc, hb⟩ := cursor_eq h_12
    rw [Nat.zero_add] at hc hb
    subst hc
    rw [h_15.1, h_15.2, List.length_append, List.length_singleton]
    exact inst_push hm hf hres hp hp32 hcol (early_cont h_20) hb (nonempty h_13) (one h_14)
  case vc30 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_14).main
    have hf : C.Form r_3 kinds r_4.2.1 r_4.2.2.2.1 r_4.2.2.2.2 := early_cont' h_11 h_15
    have hres := band_spec (C.bandOf pivots pivotVs slot r_4.2.2.2.1)
      (bandOf_pre hf hp hp64 hm.table)
    exact inst_start hm hf hres
  case vc31 => expose_names; exact early_ret (Q := fun a : Signature.Step => a.status ≠ 1) h_12 h_17
  case vc32 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_16).main
    have hf : C.Form r_3 kinds r_4.2.1 r_4.2.2.2.1 r_4.2.2.2.2 := early_cont' h_11 h_17
    have hres := band_spec (C.bandOf pivots pivotVs slot r_4.2.2.2.1)
      (bandOf_pre hf hp hp64 hm.table)
    have hi := early_cont' h_12 h_18
    rw [prefix_length, Nat.sub_zero] at hi
    exact loop_break (band_done hm hf hres hi)
  case vc33 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_16).main
    have hf : C.Form r_3 kinds r_4.2.1 r_4.2.2.2.1 r_4.2.2.2.2 := early_cont' h_11 h_17
    have hres := band_spec (C.bandOf pivots pivotVs slot r_4.2.2.2.1)
      (bandOf_pre hf hp hp64 hm.table)
    have hi := early_cont' h_12 h_18
    rw [prefix_length, Nat.sub_zero] at hi
    exact loop_next h_4 rfl (early_cont h_16) hf.lt (band_done hm hf hres hi)

end HexGroebnerTheory.Refines.Ordered
