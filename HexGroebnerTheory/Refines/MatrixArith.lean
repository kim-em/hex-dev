/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixRows
public import HexGroebnerTheory.Certificate
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Arithmetic and validation helpers of the elimination kernel.

On success, `Matrix.inverse` returns the modular inverse of a nonzero
canonical residue (Fermat square-and-multiply), `Matrix.validate` establishes
`RowValid`, and `Matrix.scaleSparse` keeps the columns and scales every
coefficient. On a valid row, validation fails only by resource exhaustion. -/

namespace HexGroebnerTheory.Refines.Rows
open Hex.Groebner Std.Do

private theorem pow_split (Z : Type) [CommMonoid Z] (b : Z) (e : Nat) :
    b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
  rw [← pow_two, ← pow_mul, ← pow_add]
  congr 1
  omega

private theorem halve_bound (e n m : Nat) (h : e * 2 ^ n ≤ m) : e / 2 * 2 ^ (n + 1) ≤ m := by
  calc e / 2 * 2 ^ (n + 1) = e / 2 * 2 * 2 ^ n := by ring
    _ ≤ e * 2 ^ n := Nat.mul_le_mul_right _ (Nat.div_mul_le_self e 2)
    _ ≤ m := h

private theorem inverse_final (field : PrimeField) (a : UInt64) (ha : 0 < a.toNat)
    (hap : a.toNat < field.modulus.toNat) (e : Nat) (b v : UInt64)
    (heq : (v.toNat : ZMod field.modulus.toNat) * (b.toNat : ZMod field.modulus.toNat) ^ e =
      (a.toNat : ZMod field.modulus.toNat) ^ (field.modulus.toNat - 2))
    (hbd : e * 2 ^ (field.modulus.toNat.log2 + 1) ≤ field.modulus.toNat - 2) :
    a.toNat * v.toNat % field.modulus.toNat = 1 := by
  have hp := HexGroebnerTheory.fieldPrime field
  have hp2 := hp.two_le
  have : Fact field.modulus.toNat.Prime := ⟨hp⟩
  have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) field.modulus.toNat
  rw [← Nat.log2_eq_log_two] at hlt
  have he : e = 0 := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exact h
    · exfalso
      have := Nat.le_mul_of_pos_left (2 ^ (field.modulus.toNat.log2 + 1)) h
      omega
  subst he
  rw [pow_zero, mul_one] at heq
  have ha0 : (a.toNat : ZMod field.modulus.toNat) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd ha hd) (by omega)
  have hf := ZMod.pow_card_sub_one_eq_one ha0
  have key : ((a.toNat * v.toNat : Nat) : ZMod field.modulus.toNat) = 1 := by
    rw [Nat.cast_mul, heq, ← pow_succ']
    rwa [show field.modulus.toNat - 2 + 1 = field.modulus.toNat - 1 by omega]
  have := congrArg ZMod.val key
  rwa [ZMod.val_natCast, ZMod.val_one] at this

set_option linter.deprecated.syntax false in
theorem inverse_triple (field : PrimeField) (limits : MatrixLimits) (a : UInt64)
    (ha : 0 < a.toNat) (hap : a.toNat < field.modulus.toNat) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (Matrix.inverse field field.barrett limits a) (fun _ => ⌜True⌝)
      (fun inv _ => ⌜(a.toNat * inv.toNat) % field.modulus.toNat = 1 ∧ inv.toNat < field.modulus.toNat⌝,
        fun _ _ => ⌜True⌝, PUnit.unit) := by
  have hp := HexGroebnerTheory.fieldPrime field
  have hp2 := hp.two_le
  have : Fact field.modulus.toNat.Prime := ⟨hp⟩
  have mul (x y : UInt64) (hx : x.toNat < field.modulus.toNat) (hy : y.toNat < field.modulus.toNat) :
      (field.barrett.mulMod x y).toNat = x.toNat * y.toNat % field.modulus.toNat ∧
      (field.barrett.mulMod x y).toNat < field.modulus.toNat := by
    have hx' : x < field.modulus := UInt64.lt_iff_toNat_lt.mpr hx
    have hy' : y < field.modulus := UInt64.lt_iff_toNat_lt.mpr hy
    rw [BarrettCtx.toNat_mulMod _ _ _ hx' hy']
    exact ⟨rfl, Nat.mod_lt _ (by omega)⟩
  unfold Matrix.inverse Matrix.inverseWith Matrix.work Matrix.charge
  mvcgen invariants
  · (fun ⟨cursor, (e, b, v)⟩ _ => ⌜b.toNat < field.modulus.toNat ∧ v.toNat < field.modulus.toNat ∧
      ((v.toNat : ZMod field.modulus.toNat) * (b.toNat : ZMod field.modulus.toNat) ^ e =
        (a.toNat : ZMod field.modulus.toNat) ^ (field.modulus.toNat - 2)) ∧
      e * 2 ^ cursor.prefix.length ≤ field.modulus.toNat - 2⌝, fun _ _ => ⌜True⌝, PUnit.unit)
  all_goals simp +zetaDelta only [beq_iff_eq, gt_iff_lt, List.length_append, List.length_cons,
    List.length_nil] at *
  case vc1.isTrue =>
    have : a = 1 := ‹_›
    subst this
    simp only [UInt64.toNat_one, Nat.mul_one]
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩
  case vc2.step.isTrue =>
    obtain ⟨hb, hv, heq, _⟩ := ‹_ ∧ _ ∧ _ ∧ _›
    have he : (‹ℕ × UInt64 × UInt64›).1 = 0 := ‹_›
    refine ⟨hb, hv, heq, ?_⟩
    rw [he, Nat.zero_mul]; exact Nat.zero_le _
  case vc5.step.isFalse.isTrue.isFalse.isTrue.isFalse =>
    obtain ⟨hb, hv, heq, hbd⟩ := ‹_ ∧ _ ∧ _ ∧ _›
    have hodd : (‹ℕ × UInt64 × UInt64›).1 % 2 = 1 := ‹_›
    obtain ⟨m1, l1⟩ := mul _ _ hb hb
    obtain ⟨m2, l2⟩ := mul _ _ hv hb
    refine ⟨l1, l2, ?_, halve_bound _ _ _ hbd⟩
    rw [m1, m2, ← heq]
    conv_rhs => rw [pow_split _ _ _, hodd]
    push_cast [ZMod.natCast_mod]
    ring
  case vc6.step.isFalse.isTrue.isFalse.isFalse =>
    obtain ⟨hb, hv, heq, hbd⟩ := ‹_ ∧ _ ∧ _ ∧ _›
    have hodd : (‹ℕ × UInt64 × UInt64›).1 % 2 = 1 := ‹_›
    have hz : ¬ 0 < (‹ℕ × UInt64 × UInt64›).1 / 2 := ‹_›
    obtain ⟨m2, l2⟩ := mul _ _ hv hb
    refine ⟨hb, l2, ?_, halve_bound _ _ _ hbd⟩
    have h1 : (‹ℕ × UInt64 × UInt64›).1 = 1 := by omega
    rw [m2, ← heq, h1]
    push_cast [ZMod.natCast_mod]
    simp
  case vc8.step.isFalse.isFalse.isTrue.isFalse =>
    obtain ⟨hb, hv, heq, hbd⟩ := ‹_ ∧ _ ∧ _ ∧ _›
    have heven : ¬ (‹ℕ × UInt64 × UInt64›).1 % 2 = 1 := ‹_›
    obtain ⟨m1, l1⟩ := mul _ _ hb hb
    refine ⟨l1, hv, ?_, halve_bound _ _ _ hbd⟩
    have h0 : (‹ℕ × UInt64 × UInt64›).1 % 2 = 0 := by omega
    rw [m1, ← heq]
    conv_rhs => rw [pow_split _ _ _, h0]
    push_cast [ZMod.natCast_mod]
    ring
  case vc9.step.isFalse.isFalse.isFalse =>
    have h0 : ¬ (‹ℕ × UInt64 × UInt64›).1 = 0 := ‹_›
    have heven : ¬ (‹ℕ × UInt64 × UInt64›).1 % 2 = 1 := ‹_›
    have hz : ¬ 0 < (‹ℕ × UInt64 × UInt64›).1 / 2 := ‹_›
    omega
  case vc10.isFalse.pre =>
    simp only [UInt64.toNat_one, Nat.cast_one, one_mul, pow_zero, Nat.mul_one]
    exact ⟨hap, by omega, trivial, le_rfl⟩
  case vc11.isFalse.post.success =>
    obtain ⟨hb, hv, heq, hbd⟩ := ‹_ ∧ _ ∧ _ ∧ _›
    have hlen : ([:field.modulus.toNat.log2 + 1].toList).length = field.modulus.toNat.log2 + 1 := by
      simp [Std.Legacy.Range.toList]
    rw [hlen] at hbd
    exact ⟨inverse_final field a ha hap _ _ _ heq hbd, hv⟩

/-- Successful runs satisfy the success postcondition of a total-error triple. -/
theorem ok_of_triple {α : Type} (action : Matrix.Work α) (P : α → Prop)
    (contract : Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure)) action
      (fun _ => ⌜True⌝) (fun v _ => ⌜P v⌝, fun _ _ => ⌜True⌝, PUnit.unit))
    (s s' : MatrixStats) (v : α) (h : action.run s = (.ok v, s')) : P v := by
  rw [Triple.iff] at contract
  have result := contract s trivial
  change action s = _ at h
  simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, h] using result

/-- Failed runs satisfy the error postcondition of a triple. -/
theorem error_of_triple {α : Type} (action : Matrix.Work α) (Q : MatrixError → Prop)
    (contract : Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure)) action
      (fun _ => ⌜True⌝) (fun _ _ => ⌜True⌝, fun e _ => ⌜Q e⌝, PUnit.unit))
    (s s' : MatrixStats) (e : MatrixError) (h : action.run s = (.error e, s')) : Q e := by
  rw [Triple.iff] at contract
  have result := contract s trivial
  change action s = _ at h
  simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, h] using result

theorem inverse_spec (field : PrimeField) (limits : MatrixLimits) (a : UInt64)
    (ha : 0 < a.toNat) (hap : a.toNat < field.modulus.toNat) (s s' : MatrixStats) (inv : UInt64)
    (h : (Matrix.inverse field field.barrett limits a).run s = (.ok inv, s')) :
    (a.toNat * inv.toNat) % field.modulus.toNat = 1 ∧ inv.toNat < field.modulus.toNat :=
  ok_of_triple _ (fun inv => (a.toNat * inv.toNat) % field.modulus.toNat = 1 ∧
    inv.toNat < field.modulus.toNat) (inverse_triple field limits a ha hap) s s' inv h

private theorem range_cursor (count : Nat) (pref suff : List Nat) (cur : Nat)
    (h : [:count].toList = pref ++ cur :: suff) : cur = pref.length ∧ pref.length < count := by
  have length := congrArg List.length h
  simp [Std.Legacy.Range.toList] at length
  have bound : pref.length < count := by omega
  have value := congrArg (fun xs => xs[pref.length]?) h
  simp only [Std.Legacy.Range.toList] at value
  simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at value
  rw [List.getElem?_range' bound,List.getElem?_append_right (Nat.le_refl _)] at value
  simp only [Nat.sub_self,List.getElem?_cons_zero,Nat.one_mul,Nat.zero_add,Option.some.injEq] at value
  exact ⟨value.symm,bound⟩

/-- Validation loop invariant after `n` entries with remembered previous column. -/
def ValidPrefix (field : PrimeField) (columns : Nat) (row : SparseRow) (n : Nat)
    (previous : Option Nat) : Prop :=
  row.columns.size % 4 = 0 ∧ row.coefficients.size = row.size * field.width.bytes ∧
    (∀ k < n, column row k < columns ∧ 0 < coeff field row k ∧
      coeff field row k < field.modulus.toNat) ∧
    (∀ i j, i < j → j < n → column row i < column row j) ∧
    previous = (if n = 0 then none else some (column row (n - 1)))

private theorem validate_step (field : PrimeField) (columns : Nat) (row : SparseRow) (n : Nat)
    (previous : Option Nat) (hinv : ValidPrefix field columns row n previous)
    (hcol : ¬ (Packed.read .u32 row.columns n).toNat ≥ columns)
    (hprev : ∀ p, previous = some p → ¬ (Packed.read .u32 row.columns n).toNat ≤ p)
    (hc : ¬ Packed.read field.width row.coefficients n = 0 ∧
      ¬ Packed.read field.width row.coefficients n ≥ field.modulus) :
    ValidPrefix field columns row (n + 1) (some (Packed.read .u32 row.columns n).toNat) := by
  obtain ⟨h4, hsz, hk, hinc, hp⟩ := hinv
  refine ⟨h4, hsz, ?_, ?_, by simp [column]⟩
  · intro k hk'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
    · exact hk k h
    · subst h
      refine ⟨by simpa [column] using hcol, ?_, ?_⟩
      · have : Packed.read field.width row.coefficients k ≠ 0 := hc.1
        simp only [coeff]
        exact Nat.pos_of_ne_zero (fun h0 => this (UInt64.toNat_inj.mp (by simpa using h0)))
      · have := hc.2
        simp only [coeff]
        rw [ge_iff_le, UInt64.le_iff_toNat_le] at this
        omega
  · intro i j hij hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hinc i j hij h
    · subst h
      have hn : j ≠ 0 := by omega
      have hpj := hprev (column row (j - 1)) (by simp [hp, hn])
      have : column row j > column row (j - 1) := by simp only [column] at hpj ⊢; omega
      rcases Nat.lt_or_ge i (j - 1) with hi | hi
      · exact Nat.lt_trans (hinc i (j - 1) hi (by omega)) this
      · rwa [show i = j - 1 by omega]

private theorem validate_final (field : PrimeField) (columns : Nat) (row : SparseRow)
    (previous : Option Nat) (hinv : ValidPrefix field columns row row.size previous) :
    RowValid field columns row := by
  obtain ⟨h4, hsz, hk, hinc, -⟩ := hinv
  exact ⟨by simp only [SparseRow.size]; omega, hsz, fun k h => (hk k h).1, hinc,
    fun k h => (hk k h).2.1, fun k h => (hk k h).2.2⟩

set_option linter.deprecated.syntax false in
theorem validate_triple (field : PrimeField) (limits : MatrixLimits) (columns index : Nat)
    (row : SparseRow) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (Matrix.validate field limits columns index row) (fun _ => ⌜True⌝)
      (fun _ _ => ⌜RowValid field columns row⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold Matrix.validate Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · (fun ⟨cursor, previous⟩ _ => ⌜ValidPrefix field columns row cursor.prefix.length previous⌝,
      fun _ _ => ⌜True⌝, PUnit.unit)
  all_goals simp +zetaDelta only [beq_iff_eq, gt_iff_lt, List.length_append, List.length_cons,
    List.length_nil, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or] at *
  case vc4.step.isFalse.h_1.isFalse.isFalse =>
    obtain ⟨hc, -⟩ := range_cursor _ _ _ _ ‹_›
    subst hc
    exact validate_step _ _ _ _ _ ‹_› ‹_› (fun p hp => by simp_all) ‹_›
  case vc6.step.isFalse.h_2.isFalse =>
    obtain ⟨hc, -⟩ := range_cursor _ _ _ _ ‹_›
    subst hc
    exact validate_step _ _ _ _ _ ‹_› ‹_› (fun p hp => by simp_all) ‹_›
  case vc7.isFalse.isFalse.isFalse.isFalse.isFalse.pre =>
    have := ‹¬¬_ ∧ ¬¬_›
    exact ⟨by simpa using this.1, by simpa using this.2, by simp, by simp, by simp⟩
  case vc8.isFalse.isFalse.isFalse.isFalse.isFalse.post.success =>
    have h := ‹ValidPrefix _ _ _ _ _›
    have hlen : ([:row.size].toList).length = row.size := by simp [Std.Legacy.Range.toList]
    rw [hlen] at h
    exact validate_final _ _ _ _ h

/-- Successful validation establishes row validity. -/
theorem validate_valid (field : PrimeField) (limits : MatrixLimits) (columns index : Nat)
    (row : SparseRow) (s s' : MatrixStats)
    (h : (Matrix.validate field limits columns index row).run s = (.ok (), s')) :
    RowValid field columns row :=
  ok_of_triple _ (fun _ => RowValid field columns row)
    (validate_triple field limits columns index row) s s' () h

private theorem prev_contra (field : PrimeField) (columns : Nat) (row : SparseRow)
    (hrow : RowValid field columns row) (n p : Nat) (hn : n < row.size)
    (hi : some p = if n = 0 then none else some (column row (n - 1)))
    (hle : (Packed.read .u32 row.columns n).toNat ≤ p) : False := by
  split at hi
  · simp at hi
  · simp only [Option.some.injEq] at hi
    have := hrow.increasing (n - 1) n (by omega) hn
    simp only [column] at this hi
    omega

set_option linter.deprecated.syntax false in
theorem validate_error_triple (field : PrimeField) (limits : MatrixLimits) (columns index : Nat)
    (row : SparseRow) (hrow : RowValid field columns row) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (Matrix.validate field limits columns index row) (fun _ => ⌜True⌝)
      (fun _ _ => ⌜True⌝, fun e _ => ⌜∃ r, e = .exhausted r⌝, PUnit.unit) := by
  unfold Matrix.validate Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · (fun ⟨cursor, previous⟩ _ =>
      ⌜previous = (if cursor.prefix.length = 0 then none else some (column row (cursor.prefix.length - 1)))⌝,
      fun e _ => ⌜∃ r, e = .exhausted r⌝, PUnit.unit)
  all_goals simp +zetaDelta only [beq_iff_eq, gt_iff_lt, List.length_append, List.length_cons,
    List.length_nil, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or] at *
  all_goals try exact ⟨_, rfl⟩
  case vc2.isFalse.isTrue =>
    exfalso
    have h4 := hrow.columns_size
    have hsz := hrow.coefficients_size
    rcases ‹_ ∨ _› with h | h
    · exact h (by simp only [SparseRow.size] at h4 ⊢; omega)
    · exact h hsz
  case vc6.step.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    have := hrow.column_lt _ (hc ▸ hlt)
    simp only [column] at this
    omega
  case vc7.step.isFalse.h_1.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    subst hc
    exact prev_contra field columns row hrow _ _ hlt ‹_› ‹_›
  case vc8.step.isFalse.h_1.isFalse.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    have h1 := hrow.coeff_pos _ (hc ▸ hlt)
    have h2 := hrow.coeff_lt _ (hc ▸ hlt)
    simp only [coeff] at h1 h2
    rcases ‹_ ∨ _› with h | h
    · rw [h] at h1; simp at h1
    · rw [ge_iff_le, UInt64.le_iff_toNat_le] at h; omega
  case vc10.step.isFalse.h_2.isTrue =>
    exfalso
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    have h1 := hrow.coeff_pos _ (hc ▸ hlt)
    have h2 := hrow.coeff_lt _ (hc ▸ hlt)
    simp only [coeff] at h1 h2
    rcases ‹_ ∨ _› with h | h
    · rw [h] at h1; simp at h1
    · rw [ge_iff_le, UInt64.le_iff_toNat_le] at h; omega
  all_goals
    obtain ⟨hc, -⟩ := range_cursor _ _ _ _ ‹_›
    subst hc
    simp [column]

/-- On a valid row, validation can fail only by resource exhaustion. -/
theorem validate_error (field : PrimeField) (limits : MatrixLimits) (columns index : Nat)
    (row : SparseRow) (s s' : MatrixStats) (e : MatrixError)
    (hrow : RowValid field columns row)
    (h : (Matrix.validate field limits columns index row).run s = (.error e, s')) :
    ∃ r, e = .exhausted r :=
  error_of_triple _ (fun e => ∃ r, e = .exhausted r)
    (validate_error_triple field limits columns index row hrow) s s' e h

/-- Every canonical residue fits in the field's scalar width. -/
private theorem width_bound (field : PrimeField) :
    field.modulus.toNat ≤ 256 ^ field.width.bytes := by
  have hb := field.bound
  unfold PrimeField.width
  split
  · rename_i h; rw [UInt64.le_iff_toNat_le] at h; simpa [Width.bytes] using h
  · split
    · rename_i _ h; rw [UInt64.le_iff_toNat_le] at h; simpa [Width.bytes] using h
    · simp only [Width.bytes]; omega

/-- Reading back a pushed canonical scalar. -/
theorem read_push (field : PrimeField) (data : ByteArray) (n : Nat)
    (hsize : data.size = n * field.width.bytes) (v : UInt64) (hv : v.toNat < field.modulus.toNat)
    (k : Nat) (hk : k ≤ n) :
    (Packed.read field.width (Packed.push field.width data v) k).toNat =
      if k = n then v.toNat else (Packed.read field.width data k).toNat := by
  rw [MatrixBytes.packed_read, MatrixBytes.packed_push]
  split
  · rename_i h
    subst h
    rw [← hsize, MatrixBytes.read_push_self]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hv (width_bound field))
  · rw [MatrixBytes.read_push_lt, MatrixBytes.packed_read]
    rw [hsize]
    have : k < n := by omega
    have := Nat.mul_le_mul_right field.width.bytes this
    rw [Nat.succ_mul] at this
    omega

set_option linter.deprecated.syntax false in
theorem scaleSparse_triple (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (row : SparseRow) (inv : UInt64) (hrow : RowValid field columns row)
    (hinv : inv.toNat < field.modulus.toNat) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (Matrix.scaleSparse field field.barrett limits row inv) (fun _ => ⌜True⌝)
      (fun out _ => ⌜out.columns = row.columns ∧ out.coefficients.size = row.coefficients.size ∧
        ∀ k < row.size, coeff field out k = coeff field row k * inv.toNat % field.modulus.toNat⌝,
        fun _ _ => ⌜True⌝, PUnit.unit) := by
  have hp := HexGroebnerTheory.fieldPrime field
  have hp2 := hp.two_le
  unfold Matrix.scaleSparse Matrix.work Matrix.packedBytes Matrix.charge
  mvcgen invariants
  · (fun ⟨cursor, coefficients⟩ _ => ⌜coefficients.size = cursor.prefix.length * field.width.bytes ∧
      ∀ k < cursor.prefix.length, (Packed.read field.width coefficients k).toNat =
        coeff field row k * inv.toNat % field.modulus.toNat⌝,
      fun _ _ => ⌜True⌝, PUnit.unit)
  all_goals simp +zetaDelta only [beq_iff_eq, gt_iff_lt, List.length_append, List.length_cons,
    List.length_nil] at *
  case vc1.isFalse.isFalse.isTrue =>
    have h1 : inv = 1 := ‹_›
    subst h1
    refine ⟨trivial, trivial, fun k hk => ?_⟩
    simp only [UInt64.toNat_one, Nat.mul_one]
    exact (Nat.mod_eq_of_lt (hrow.coeff_lt k hk)).symm
  case vc2.step =>
    obtain ⟨hc, hlt⟩ := range_cursor _ _ _ _ ‹_›
    subst hc
    obtain ⟨hsz, hk⟩ := ‹_ ∧ _›
    have hc := hrow.coeff_lt _ hlt
    simp only [coeff] at hc
    have hlt' := UInt64.lt_iff_toNat_lt.mpr hc
    have hinv' : inv < field.modulus := UInt64.lt_iff_toNat_lt.mpr hinv
    have hm := BarrettCtx.toNat_mulMod field.barrett _ _ hlt' hinv'
    have hml := BarrettCtx.mulMod_lt field.barrett _ _ hlt' hinv'
    rw [UInt64.lt_iff_toNat_lt] at hml
    refine ⟨?_, fun k hk' => ?_⟩
    · rw [MatrixBytes.packed_push, MatrixBytes.size_push, hsz]; ring
    · rw [read_push field _ _ hsz _ hml k (by omega)]
      split
      · rename_i h; subst h; rw [hm]; rfl
      · exact hk k (by omega)
  case vc3.isFalse.isFalse.isFalse.isFalse.pre =>
    exact ⟨by rw [Nat.zero_mul]; rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  case vc4.isFalse.isFalse.isFalse.isFalse.post.success =>
    obtain ⟨hsz, hk⟩ := ‹_ ∧ _›
    have hlen : ([:row.size].toList).length = row.size := by simp [Std.Legacy.Range.toList]
    rw [hlen] at hsz hk
    exact ⟨trivial, by rw [hsz, hrow.coefficients_size], fun k h => hk k h⟩

/-- Sparse scaling keeps the columns and multiplies every coefficient. -/
theorem scaleSparse_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (row : SparseRow) (inv : UInt64) (hrow : RowValid field columns row)
    (hinv : inv.toNat < field.modulus.toNat) (s s' : MatrixStats) (out : SparseRow)
    (h : (Matrix.scaleSparse field field.barrett limits row inv).run s = (.ok out, s')) :
    out.columns = row.columns ∧ out.coefficients.size = row.coefficients.size ∧
      ∀ k < row.size, coeff field out k = coeff field row k * inv.toNat % field.modulus.toNat :=
  ok_of_triple _ (fun out => out.columns = row.columns ∧ out.coefficients.size = row.coefficients.size ∧
      ∀ k < row.size, coeff field out k = coeff field row k * inv.toNat % field.modulus.toNat)
    (scaleSparse_triple field limits columns row inv hrow hinv) s s' out h

/-- info: 'HexGroebnerTheory.Refines.Rows.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inverse_spec
/-- info: 'HexGroebnerTheory.Refines.Rows.validate_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validate_valid
/-- info: 'HexGroebnerTheory.Refines.Rows.validate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validate_error
/-- info: 'HexGroebnerTheory.Refines.Rows.scaleSparse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scaleSparse_spec

end HexGroebnerTheory.Refines.Rows
