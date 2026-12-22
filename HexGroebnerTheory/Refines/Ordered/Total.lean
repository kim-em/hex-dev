/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Bytes
public import HexGroebnerTheory.Refines.Ordered.StepSpec
meta import Std.Tactic.Do

@[expose] public section

/-! Total correctness of one call of ordered elimination.

On a prime `3 ≤ p < 2^31`, canonical rows with modes at most 2, a valid pivot
table whose pivots lie in the span of the rows before `start`, and a start
before the last row, `Native.Signature.stepCore` accepts its input and makes
progress (`stepCore_total`): it returns status 1 and a `next` beyond `start`.
`step_admitted` identifies the native frame with `stepCore` on admitted
frames, and `Table.lead_lt` bounds the leading column of every table pivot by
the column count. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native Std.Do

set_option linter.deprecated.syntax false in
/-- The kernel's row check accepts every canonical row. -/
theorem canonical_of_canon {p w columns : Nat} {cs vs : ByteArray} (h : Canon p w columns cs vs) :
    Signature.canonical p w columns cs vs = true := by
  generalize hr : Signature.canonical p w columns cs vs = r
  apply Id.of_wp_run_eq hr
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun _ _ => ⌜False⌝)
      (onContinue := fun cursor previous =>
        ⌜cursor.prefix = [] ∨ previous = col cs (cursor.prefix.length - 1)⌝)
  all_goals simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil] at *
  case vc1.isTrue =>
    expose_names
    exfalso
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h_1
    rcases h_1 with h1 | h1
    · exact h1 h.mod
    · exact h1 h.size
  case vc2.step.isTrue =>
    expose_names
    exfalso
    obtain ⟨hc, hlt⟩ := cursor_eq h_2
    simp only [Nat.zero_add] at hc hlt
    have h1 : col cs cur < columns := h.col_lt cur (by omega)
    have h2 : 0 < val w vs cur := h.val_pos cur (by omega)
    have h3 : val w vs cur < p := h.val_lt cur (by omega)
    have e1 : Native.read cs 4 (4 * cur) = col cs cur := rfl
    have e2 : Native.read vs w (w * cur) = val w vs cur := rfl
    simp only [e1, e2, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h_3
    rcases h_4 with ⟨-, hprev⟩ | ⟨_, -, -, hf⟩
    · rcases h_3 with ((g | ⟨g0, g⟩) | g) | g
      · omega
      · rcases hprev with hp | hp
        · subst hp; simp at hc; omega
        · have := h.increasing (pref.length - 1) cur (by omega) (by omega)
          rw [hp] at g
          omega
      · omega
      · omega
    · exact hf
  case vc3.step.isFalse =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    exact Or.inl ⟨trivial, Or.inr (by simp only [Nat.zero_add] at hc; subst hc; simp [col])⟩
  case vc4.isFalse.pre => simp
  case vc5.isFalse.post.success.h_1 =>
    expose_names
    rcases h_3 with ⟨h1, -⟩ | ⟨_, -, -, hf⟩
    · rw [h_2] at h1; cases h1
    · exact hf.elim

/-- Table pivots lead at a column below the column count. -/
theorem Table.lead_lt {p w columns : Nat} {pivots pivotVs : Array ByteArray} {slot : ByteArray}
    (h : Table p w columns pivots pivotVs slot) {i : Nat} (hi : i < pivots.size) :
    (Packed.read .u32 pivots[i]! 0).toNat < columns := by
  have hc := (h.canon i hi).col_lt 0 (h.pos i hi)
  rw [Index.Bytes.toNat_read]
  exact hc

/-- On admitted frames the native step is `stepCore`. -/
theorem step_admitted (p : UInt64) (columns : Nat) (rows values : Array ByteArray)
    (modes : ByteArray) (start : Nat) (pivotColumns pivotValues : Array ByteArray)
    (slots : ByteArray) (budget cap : Nat)
    (h : Signature.admitted columns rows.size pivotColumns.size = true) :
    Signature.step p columns rows values modes start pivotColumns pivotValues slots budget cap =
      Signature.stepCore p columns rows values modes start pivotColumns pivotValues slots budget cap := by
  unfold Signature.step Signature.stepPortable
  rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]

namespace Checks

theorem frame_ok {p columns start : Nat} {rows values pcs pvs : Array ByteArray} {modes slots : ByteArray}
    (hp3 : 3 ≤ p) (hp31 : p < 2 ^ 31) (hvs : values.size = rows.size) (hms : modes.size = rows.size)
    (hs : start ≤ rows.size) (hsz : pvs.size = pcs.size) (hsl : slots.size = 4 * columns) :
    ¬(decide (p < 3) || decide (p ≥ 2147483648) || values.size != rows.size ||
      modes.size != rows.size || decide (start > rows.size) || pvs.size != pcs.size ||
      slots.size != 4 * columns) = true := by
  have : p < 2147483648 := by simpa using hp31
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not]
  omega

theorem pivot_ok {c : Bool} {n x : Nat} (hc : c = true) (hn : n ≠ 0) (hx : x = 1) :
    ¬(!c || n == 0 || x != 1) = true := by
  subst hc hx; simpa using hn

theorem column_ok {s m k y : Nat} (h1 : s ≤ m) (h2 : s ≠ 0 → y = k) :
    ¬(decide (s > m) || s != 0 && y != k) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or,
    not_and, Decidable.not_not]
  exact ⟨by omega, h2⟩

theorem row_ok {m : UInt8} {c : Bool} (hm : m ≤ 2) (hc : c = true) : ¬(decide (m > 2) || !c) = true := by
  subst hc
  simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq]
  exact UInt8.not_lt.mpr hm

theorem inverse_ok {p a : Nat} (hp : p.Prime) (hp64 : p < 2 ^ 64) (ha : 0 < a) (hap : a < p) :
    ¬(a * Signature.inverse p a % p != 1) = true := by
  rw [mul_inverse hp hp64 ha hap]; decide

end Checks

/-- The leading entry of a nonempty band remainder is a nonzero residue. -/
theorem band_head {B : Band} {out : Array (Array (Nat × Nat))} (h : B.Result out) {b : Nat}
    (hb : b < B.rows.size) (hne : out[b]! ≠ #[]) :
    0 < (out[b]!)[0]!.2 ∧ (out[b]!)[0]!.2 < B.p := by
  have he := h.entries b hb
  have hpos : 0 < (out[b]!).size := by
    rcases hx : out[b]! with ⟨l⟩
    rw [hx] at hne
    cases l with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hmem : (out[b]!)[0]! ∈ out[b]! := by
    rw [getElem!_pos _ 0 hpos]; exact Array.getElem_mem hpos
  exact ⟨he.pos _ hmem, he.val_lt _ hmem⟩

open Call Checks

set_option linter.deprecated.syntax false in
set_option maxHeartbeats 16000000 in
/-- `stepCore` accepts canonical rows of modes at most 2 over a prime
`3 ≤ p < 2^31`, with a valid pivot table whose pivots lie in the span of the rows
before `start`, and processes at least the row at `start`. -/
theorem stepCore_total (p : UInt64) (columns : Nat) (rows values : Array ByteArray)
    (modes : ByteArray) (start : Nat) (pivotColumns pivotValues : Array ByteArray)
    (slots : ByteArray) (budget cap : Nat)
    (hp : p.toNat.Prime) (hp3 : 3 ≤ p.toNat) (hp31 : p.toNat < 2 ^ 31) (hcol : columns < 2 ^ 32)
    (hvs : values.size = rows.size) (hms : modes.size = rows.size)
    (hmode : ∀ j < rows.size, modes[j]! ≤ 2)
    (hrow : ∀ j < rows.size, Canon p.toNat (width p.toNat) columns rows[j]! values[j]!)
    (htab : Table p.toNat (width p.toNat) columns pivotColumns pivotValues slots)
    (hpiv : ∀ i < pivotColumns.size,
      packedVec p.toNat (width p.toNat) pivotColumns[i]! pivotValues[i]! ∈
        (Call.mk p.toNat columns rows values modes start pivotColumns pivotValues slots).V start)
    (hstart : start < rows.size) :
    (Signature.stepCore p columns rows values modes start pivotColumns pivotValues slots
      budget cap).status = 1 ∧
    start < (Signature.stepCore p columns rows values modes start pivotColumns pivotValues slots
      budget cap).next := by
  generalize h : Signature.stepCore p columns rows values modes start pivotColumns pivotValues slots budget cap = r
  set C : Call := ⟨p.toNat, columns, rows, values, modes, start, pivotColumns, pivotValues, slots⟩ with hC
  have hp64 : C.p < 2 ^ 64 := by have := p.toNat_lt; simpa using this
  have hp31' : p.toNat < 2 ^ 31 := hp31
  have htab' : ∀ i < pivotColumns.size,
      Signature.canonical p.toNat (width p.toNat) columns pivotColumns[i]! pivotValues[i]! = true ∧
        pivotColumns[i]!.size ≠ 0 ∧ read pivotValues[i]! (width p.toNat) 0 = 1 ∧
        read slots 4 (4 * read pivotColumns[i]! 4 0) = i + 1 := fun i hi =>
    ⟨canonical_of_canon (htab.canon i hi), by have := htab.pos i hi; omega,
      by simpa [val] using htab.monic i hi, by simpa [slotAt, col] using htab.slot_lead i hi⟩
  apply Id.of_wp_run_eq h
  mvcgen
  case inv1 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur _ => ⌜∀ i < cur.prefix.length,
        Signature.canonical p_1 w columns pivotColumns[i]! pivotValues[i]! = true ∧
        pivotColumns[i]!.size ≠ 0 ∧ read pivotValues[i]! w 0 = 1 ∧
        read slots 4 (4 * read pivotColumns[i]! 4 0) = i + 1⌝)
      (onReturn := fun _ _ => ⌜False⌝)
  case inv2 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur _ => ⌜∀ c < cur.prefix.length, read slots 4 (4 * c) ≤ pivotColumns.size ∧
        (read slots 4 (4 * c) ≠ 0 → read pivotColumns[read slots 4 (4 * c) - 1]! 4 0 = c)⌝)
      (onReturn := fun _ _ => ⌜False⌝)
  case inv3 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur ⟨ps, pvs, sl, ks, _, _, _, _, nx, rr⟩ =>
        ⌜C.Loop (cur.suffix = []) cur.prefix.length nx rr ps pvs sl ks ∧ C.start < nx⌝)
      (onReturn := fun _ _ => ⌜False⌝)
  case inv4 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun _ ⟨ks, _, bd, ll⟩ => ⌜C.Form r_3 kinds ks bd ll⌝)
      (onReturn := fun _ _ => ⌜False⌝)
  case inv5 =>
    expose_names
    exact Invariant.withEarlyReturnNewDo
      (onContinue := fun cur ⟨ps, pvs, sl, ks⟩ => ⌜C.Inst kinds_1 band l
        (Signature.bandPortable p_1 columns pivots pivotVs slot w (band.map fun b => (rows[b]!, values[b]!))).1
        pivots pivotVs cur.prefix.length ps pvs sl ks⌝)
      (onReturn := fun _ _ => ⌜False⌝)
  case inv6 =>
    expose_names
    exact ⇓⟨cur, oc, ov⟩ => ⌜oc = (cur.prefix.map Prod.fst).foldl (Gather.push 4) {} ∧
      ov = (cur.prefix.map fun x => x.2 * inv % p_1).foldl (Gather.push w) {}⌝
  all_goals (try simp only [SPred.down_pure, SPred.and_nil, SPred.or_nil, SPred.exists_nil, ULift.down_up,
    true_and, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left',
    exists_false, or_false] at *)
  case vc1 =>
    expose_names
    exact absurd h_1 (frame_ok hp3 hp31' hvs hms hstart.le htab.size htab.slot_size)
  case vc2 =>
    expose_names
    obtain ⟨hc, hlt⟩ := cursor_eq h_2
    exact absurd h_3 (pivot_ok (htab' _ (by omega)).1 (htab' _ (by omega)).2.1 (htab' _ (by omega)).2.2.1)
  case vc3 =>
    expose_names
    obtain ⟨hc, hlt⟩ := cursor_eq h_2
    exact absurd h_4 (by simpa using (htab' _ (by omega : cur < pivotColumns.size)).2.2.2)
  case vc4 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_2
    obtain ⟨c1, c2, c3, c4⟩ := pivot h_3 h_4
    exact step (by omega) (early_cont h_5) ⟨c1, c2, c3, by rw [c4]⟩
  case vc5 => exact fun i hi => absurd hi (by simp)
  case vc6 => expose_names; exact (early_ret (Q := fun _ : Signature.Step => False) h_2 h_3).elim
  case vc7 =>
    expose_names
    obtain ⟨hc, hlt⟩ := cursor_eq h_3
    exact absurd h_4 (column_ok (htab.lead_slot cur (by omega)).1 (htab.lead_slot cur (by omega)).2)
  case vc8 =>
    expose_names
    obtain ⟨hc, -⟩ := cursor_eq h_3
    exact step (by omega) (early_cont h_6) (column h_4)
  case vc9 => exact fun i hi => absurd hi (by simp)
  case vc10 => expose_names; exact (early_ret (Q := fun _ : Signature.Step => False) h_3 h_5).elim
  case vc11 =>
    expose_names
    have hL := (early_cont h_8).1
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hn : next = C.rows.size := hL.next
    have hle : r_3 ≤ C.rows.size := hm.le
    have hge : C.rows.size ≤ r_3 := h_5
    exact ⟨loop_break (by rw [hn, show C.rows.size = r_3 by omega]; exact hm), (early_cont h_8).2⟩
  case vc12 =>
    expose_names
    refine ⟨loop_break (early_cont h_9).1.main, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_6
    exact h_6.1
  case vc13 =>
    expose_names
    have hr : r_3 < rows.size := Nat.lt_of_not_le h_5
    exact absurd h_7 (row_ok (hmode _ hr) (canonical_of_canon (hrow _ hr)))
  case vc14 =>
    expose_names
    have hL := (early_cont h_11).1
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hr : r_3 < C.rows.size := Nat.lt_of_not_le h_5
    exact ⟨loop_next h_4 rfl hL (Nat.lt_succ_self _) (hm.empty hr (beq_iff_eq.mp h_8)), (early_cont h_11).2⟩
  case vc15 =>
    expose_names
    have hr : r_3 < rows.size := Nat.lt_of_not_le h_5
    have hv := (hrow _ hr).val_pos 0 (nz h_8)
    have hv' := (hrow _ hr).val_lt 0 (nz h_8)
    simp only [val, Nat.mul_zero] at hv hv'
    exact absurd h_10 (inverse_ok hp hp64 hv hv')
  case vc16 =>
    expose_names
    have hL := (early_cont h_13).1
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hr : r_3 < C.rows.size := Nat.lt_of_not_le h_5
    have hp31 : p_1 < 2147483648 := (frame h_1).2.1
    have hp32 : C.p ≤ 2 ^ 32 := Nat.le_of_lt (Nat.lt_trans hp31 (by norm_num))
    refine ⟨?_, (early_cont h_13).2⟩
    exact loop_next h_4 rfl hL (Nat.lt_succ_self _)
      (hm.install hr hp hp32 hcol (canonical_spec (canon h_7)) (nz h_8) (free h_9) (one h_10))
  case vc17 =>
    expose_names
    have hL := (early_cont h_13).1
    have hm : C.Main r_3 pivots pivotVs slot kinds := hL.main
    have hr : r_3 < C.rows.size := Nat.lt_of_not_le h_5
    exact ⟨loop_next h_4 rfl hL (Nat.lt_succ_self _) (hm.skip hr (beq_iff_eq.mp h_10)), (early_cont h_13).2⟩
  case vc18 => expose_names; exact early_cont h_16
  case vc19 =>
    expose_names
    have hl := lt_rows h_12
    exact absurd h_13 (row_ok (hmode _ hl) (canonical_of_canon (hrow _ hl)))
  case vc20 => expose_names; exact early_cont h_18
  case vc21 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_18).1.main
    exact (early_cont h_19).skip hm.start_le hm.size (lt_rows h_12) (beq_iff_eq.mp h_15)
  case vc22 =>
    expose_names
    exact (early_cont h_19).push (lt_rows h_12) (canonical_spec (canon h_13)) (nz2 h_14) (Checks.mode h_15)
  case vc23 =>
    expose_names
    exact form_start (Nat.lt_of_not_le h_5) (canonical_spec (canon h_7)) (nz h_8) (Checks.mode h_10)
  case vc24 => expose_names; exact (early_ret (Q := fun _ : Signature.Step => False) h_11 h_15).elim
  case vc25 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_16).1.main
    have hf : C.Form r_3 kinds kinds_1 band l := early_cont' h_11 h_17
    have hres := band_spec (C.bandOf pivots pivotVs slot band) (bandOf_pre hf hp hp64 hm.table)
    obtain ⟨hc, hb⟩ := cursor_eq h_12
    have := inst_empty hm hf (early_cont h_18) (by omega)
      (by rw [show pref_1.length = cur_1 by omega]; exact empty h_13)
    rw [List.length_append, List.length_singleton]; exact this
  case vc26 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_17).1.main
    have hf : C.Form r_3 kinds kinds_1 band l := early_cont' h_11 h_18
    have hres := band_spec (C.bandOf pivots pivotVs slot band) (bandOf_pre hf hp hp64 hm.table)
    obtain ⟨hc, hb⟩ := cursor_eq h_12
    obtain ⟨hpos, hlt⟩ := band_head hres (by rw [bandOf_size]; omega) (nonempty h_13)
    exact absurd h_14 (inverse_ok hp hp64 hpos hlt)
  case vc27 =>
    expose_names
    refine ⟨?_, ?_⟩ <;> simp only [h_16.1, h_16.2, push32_eq, pushValue_eq, List.map_append,
      List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  case vc28 => exact ⟨rfl, rfl⟩
  case vc29 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_18).1.main
    have hf : C.Form r_3 kinds kinds_1 band l := early_cont' h_11 h_19
    have hres := band_spec (C.bandOf pivots pivotVs slot band) (bandOf_pre hf hp hp64 hm.table)
    have hp31 : p_1 < 2147483648 := (frame h_1).2.1
    have hp32 : C.p ≤ 2 ^ 32 := Nat.le_of_lt (Nat.lt_trans hp31 (by norm_num))
    obtain ⟨hc, hb⟩ := cursor_eq h_12
    rw [Nat.zero_add] at hc hb
    subst hc
    rw [h_15.1, h_15.2, List.length_append, List.length_singleton]
    exact inst_push hm hf hres hp hp32 hcol (early_cont h_20) hb (nonempty h_13) (one h_14)
  case vc30 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_14).1.main
    have hf : C.Form r_3 kinds kinds_1 band l := early_cont' h_11 h_15
    have hres := band_spec (C.bandOf pivots pivotVs slot band) (bandOf_pre hf hp hp64 hm.table)
    exact inst_start hm hf hres
  case vc31 => expose_names; exact (early_ret (Q := fun _ : Signature.Step => False) h_12 h_17).elim
  case vc32 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_16).1.main
    have hf : C.Form r_3 kinds kinds_1 band l := early_cont' h_11 h_17
    have hres := band_spec (C.bandOf pivots pivotVs slot band) (bandOf_pre hf hp hp64 hm.table)
    have hi := early_cont' h_12 h_18
    rw [prefix_length, Nat.sub_zero] at hi
    exact ⟨loop_break (band_done hm hf hres hi), by have := hf.lt; have := hm.start_le; omega⟩
  case vc33 =>
    expose_names
    have hm : C.Main r_3 pivots pivotVs slot kinds := (early_cont h_16).1.main
    have hf : C.Form r_3 kinds kinds_1 band l := early_cont' h_11 h_17
    have hres := band_spec (C.bandOf pivots pivotVs slot band) (bandOf_pre hf hp hp64 hm.table)
    have hi := early_cont' h_12 h_18
    rw [prefix_length, Nat.sub_zero] at hi
    exact ⟨loop_next h_4 rfl (early_cont h_16).1 hf.lt (band_done hm hf hres hi), (early_cont h_16).2⟩

  case vc34 =>
    expose_names
    obtain ⟨-, -, hs, hsz, hsl⟩ := frame h_1
    have h1 := early_cont' h_2 h_4
    have h2 := early_cont' h_3 h_5
    refine ⟨?_, hstart⟩
    exact loop_start (C := C)
      (table_of_checks hsz hsl (fun i hi => h1 i (by rw [prefix_length]; simpa using hi))
        (fun c hc => h2 c (by rw [prefix_length]; simpa using hc))) hs hpiv
  case vc35 => expose_names; exact (early_ret (Q := fun _ : Signature.Step => False) h_4 h_7).elim
  case vc36 => expose_names; exact (early_cont' h_4 h_7).2
/--
info: 'HexGroebnerTheory.Refines.Ordered.stepCore_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms stepCore_total

end HexGroebnerTheory.Refines.Ordered
