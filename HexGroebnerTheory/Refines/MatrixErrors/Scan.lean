/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixScan
public import HexGroebnerTheory.Certificate
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Progress of the native scan kernel on a valid pivot table.

`scan_progress` shows that one bounded call of `Native.Scan.portable` on a state
satisfying `ScanInv` never reports a malformed state (status 4): it completes,
exhausts its work allowance, or ends its quantum. Ending the quantum consumes
4096 transitions of the potential `scanCost`, which starts at most
`columns * (columns + 2)` on a fresh row, so the continuation's per-row scan fuel
`(columns * (columns + 2) + 4095) / 4096 + 1` suffices. -/

noncomputable section

namespace HexGroebnerTheory.Refines.MatrixErrors
open Hex.Groebner Rows

/-- Remaining transitions of a scan over `columns` columns: each column costs at
most one visit, one update per pivot entry and one completion. -/
def scanCost (columns : Nat) (st : Native.Scan.State) : Nat :=
  if st.pending = 0 then (columns - st.column) * (columns + 2)
  else (columns - st.column) * (columns + 2) - 1 - st.entry

/-- A valid row has at most one entry per column. -/
theorem size_le {field : PrimeField} {columns : Nat} {r : SparseRow}
    (hv : RowValid field columns r) : r.size ≤ columns := by
  by_contra h
  have hk : ∀ k < r.size, k ≤ column r k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have := hv.increasing k (k + 1) (by omega) hk
      have := ih (by omega)
      omega
  have := hk (r.size - 1) (by omega)
  have := hv.column_lt (r.size - 1) (by omega)
  omega

theorem modulus_two (field : PrimeField) : 2 ≤ field.modulus.toNat :=
  (HexGroebnerTheory.fieldPrime field).two_le

variable {field : PrimeField} {columns : Nat} {slots : ByteArray}
  {pivots : Array Native.Scan.Pivot} {S : Submodule (K field) (ℕ →₀ K field)}
  {t : ℕ →₀ K field}

/-- Every table pivot passes the kernel's row-shape check. -/
theorem rowSize_pivot (htable : PivotTable field columns slots pivots)
    (hcols : columns ≤ 4294967295) {i : Nat} (hi : i < pivots.size) :
    Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[i]! =
      some (nativeRow pivots[i]!).size := by
  have hv := htable.valid i hi
  have hmon := htable.monic i hi
  have hle := size_le hv
  have hc := hv.columns_size
  have hk := hv.coefficients_size
  rw [native_width]
  unfold Native.Scan.rowSize
  simp only [nativeRow, SparseRow.size] at hc hk hle ⊢
  have h1 : pivots[i]!.columns.size % 4 = 0 := by omega
  simp [h1, hk]
  have := hmon.1
  simp only [nativeRow, SparseRow.size] at this
  omega

theorem cost_split {c C : Nat} (hc : c < C) :
    (C - c) * (C + 2) = (C - (c + 1)) * (C + 2) + (C + 2) := by
  obtain ⟨k, hk⟩ : ∃ k, C - c = k + 1 := ⟨C - c - 1, by omega⟩
  rw [hk, show C - (c + 1) = k by omega]
  ring

theorem cell_lt_two_pow (field : PrimeField) {v : Nat} (hv : v < field.modulus.toNat) :
    v.toUInt64.toNat = v := by
  have := field.bound
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]


/-! Malformed-state reports are unreachable from `ScanInv`. -/

theorem pending_facts (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s) (hp : (s.pending != 0) = true) (size : Nat)
    (hsz : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size) :
    s.pending - 1 < pivots.size ∧ s.column < columns ∧ s.entry ≤ size ∧
      size = (nativeRow pivots[s.pending - 1]!).size ∧ size ≤ columns ∧
      RowValid field columns (nativeRow pivots[s.pending - 1]!) := by
  obtain ⟨h1, hc, -, h4, -⟩ := hI.pending (by simpa using hp)
  have hs := rowSize_some _ _ _ hsz
  have hv := htable.valid _ (show s.pending - 1 < pivots.size by simp at hp; omega)
  refine ⟨by simp at hp; omega, hc, by omega, hs, by rw [hs]; exact size_le hv, hv⟩

theorem bad_entry (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s) (hp : (s.pending != 0) = true) (size : Nat)
    (hsz : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (hgt : s.entry > size) : False := by
  have := pending_facts htable hI hp size hsz
  omega

theorem bad_update (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s) (hp : (s.pending != 0) = true) (size : Nat)
    (hsz : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (h1 : ¬s.entry > size) (h2 : ¬(s.entry == size) = true)
    (h : (decide (Native.read pivots[s.pending - 1]!.columns 4 (4 * s.entry) ≥ columns) ||
          Native.read pivots[s.pending - 1]!.coefficients (Native.width field.modulus.toNat)
              (Native.width field.modulus.toNat * s.entry) == 0 ||
        decide (Native.read pivots[s.pending - 1]!.coefficients (Native.width field.modulus.toNat)
              (Native.width field.modulus.toNat * s.entry) ≥ field.modulus.toNat) ||
      decide (s.entry > 0) &&
        decide (Native.read pivots[s.pending - 1]!.columns 4 (4 * (s.entry - 1)) ≥
            Native.read pivots[s.pending - 1]!.columns 4 (4 * s.entry))) = true) : False := by
  obtain ⟨-, -, -, hs, -, hv⟩ := pending_facts htable hI hp size hsz
  simp only [beq_iff_eq] at h2
  have hlt : s.entry < (nativeRow pivots[s.pending - 1]!).size := by omega
  simp only [native_width, column_read, coeff_read, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  have c1 := hv.column_lt _ hlt
  have c2 := hv.coeff_pos _ hlt
  have c3 := hv.coeff_lt _ hlt
  have c4 : 0 < s.entry → column (nativeRow pivots[s.pending - 1]!) (s.entry - 1) <
      column (nativeRow pivots[s.pending - 1]!) s.entry := fun he =>
    hv.increasing _ _ (by omega) hlt
  omega

theorem bad_cell (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s) (hp : (s.pending != 0) = true) (size : Nat)
    (hsz : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (h1 : ¬s.entry > size) (h2 : ¬(s.entry == size) = true)
    (h : Native.read s.dense (Native.width field.modulus.toNat)
      (Native.width field.modulus.toNat *
        Native.read pivots[s.pending - 1]!.columns 4 (4 * s.entry)) ≥ field.modulus.toNat) : False := by
  obtain ⟨-, -, -, hs, -, hv⟩ := pending_facts htable hI hp size hsz
  simp only [beq_iff_eq] at h2
  have hlt : s.entry < (nativeRow pivots[s.pending - 1]!).size := by omega
  simp only [native_width, column_read] at h
  have := hI.canonical _ (hv.column_lt _ hlt)
  simp only [cell] at this
  omega

theorem bad_row (htable : PivotTable field columns slots pivots) (hcols : columns ≤ 4294967295)
    {i : Nat} (hi : i < pivots.size) (x : Option Nat) (hx : ∀ size, x = some size → False)
    (h : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[i]! = x) : False :=
  hx _ (h ▸ rowSize_pivot htable hcols hi)

theorem pending_lt {s : Native.Scan.State} (hI : ScanInv field columns slots pivots S t s)
    (hp : (s.pending != 0) = true) : s.pending - 1 < pivots.size := by
  have := (hI.pending (by simpa using hp)).1
  simp at hp; omega

theorem idle_facts (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s)
    (hcol : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (ha : ¬(Native.read s.dense (Native.width field.modulus.toNat)
            (Native.width field.modulus.toNat * s.column) == 0 ||
          Native.read slots 4 (4 * s.column) == 0) = true) :
    s.column < columns ∧ Native.read slots 4 (4 * s.column) - 1 < pivots.size ∧
      lead (nativeRow pivots[Native.read slots 4 (4 * s.column) - 1]!) = s.column ∧
      Native.read slots 4 (4 * s.column) ≤ pivots.size ∧ Native.read slots 4 (4 * s.column) ≠ 0 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hcol ha
  have hc : s.column < columns := by omega
  obtain ⟨hle, hlead⟩ := htable.lead_slot s.column hc ha.2
  simp only [slot] at hle hlead ha
  exact ⟨hc, by omega, hlead, hle, ha.2⟩

theorem bad_column {s : Native.Scan.State} (hI : ScanInv field columns slots pivots S t s)
    (hcol : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (h : Native.read s.dense (Native.width field.modulus.toNat)
      (Native.width field.modulus.toNat * s.column) ≥ field.modulus.toNat) : False := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcol
  have := hI.canonical s.column (by omega)
  simp only [cell, native_width] at this h
  omega

theorem bad_slot (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s)
    (hcol : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (ha : ¬(Native.read s.dense (Native.width field.modulus.toNat)
            (Native.width field.modulus.toNat * s.column) == 0 ||
          Native.read slots 4 (4 * s.column) == 0) = true)
    (h : Native.read slots 4 (4 * s.column) > pivots.size) : False := by
  have := (idle_facts htable hI hcol ha).2.2.2.1
  omega

theorem bad_lead (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s)
    (hcol : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (ha : ¬(Native.read s.dense (Native.width field.modulus.toNat)
            (Native.width field.modulus.toNat * s.column) == 0 ||
          Native.read slots 4 (4 * s.column) == 0) = true)
    (h : (Native.read pivots[Native.read slots 4 (4 * s.column) - 1]!.columns 4 0 != s.column ||
      Native.read pivots[Native.read slots 4 (4 * s.column) - 1]!.coefficients
          (Native.width field.modulus.toNat) 0 != 1) = true) : False := by
  obtain ⟨-, hi, hlead, -, -⟩ := idle_facts htable hI hcol ha
  have hmon := htable.monic _ hi
  have c0 := column_read pivots[Native.read slots 4 (4 * s.column) - 1]! 0
  have k0 := coeff_read field pivots[Native.read slots 4 (4 * s.column) - 1]! 0
  simp only [Nat.mul_zero] at c0 k0
  simp only [native_width, c0, k0, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  simp only [lead] at hlead
  exact h.elim (fun h => h hlead) (fun h => h hmon.2)

theorem bad_last (htable : PivotTable field columns slots pivots) {s : Native.Scan.State}
    (hI : ScanInv field columns slots pivots S t s)
    (hcol : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (ha : ¬(Native.read s.dense (Native.width field.modulus.toNat)
            (Native.width field.modulus.toNat * s.column) == 0 ||
          Native.read slots 4 (4 * s.column) == 0) = true) (size : Nat)
    (hsz : Native.Scan.rowSize (Native.width field.modulus.toNat)
      pivots[Native.read slots 4 (4 * s.column) - 1]! = some size)
    (h : Native.read pivots[Native.read slots 4 (4 * s.column) - 1]!.columns 4 (4 * (size - 1)) ≥
      columns) : False := by
  obtain ⟨-, hi, -, -, -⟩ := idle_facts htable hI hcol ha
  have hmon := htable.monic _ hi
  have hv := htable.valid _ hi
  have hs := rowSize_some _ _ _ hsz
  rw [column_read] at h
  have := hv.column_lt (size - 1) (by have := hmon.1; omega)
  omega

/-! Continuing transitions preserve `ScanInv` and consume the potential. -/

theorem next_finish (htable : PivotTable field columns slots pivots)
    (hS : ∀ i < pivots.size, rowVec field (nativeRow pivots[i]!) ∈ S)
    {s : Native.Scan.State} (hI : ScanInv field columns slots pivots S t s)
    {c0 : Nat} {l : List Nat} {x : Nat} (hcost : scanCost columns s + l.length ≤ c0)
    (hcu : s.chargedUntil ≤ columns) (hfa : s.factor.toNat < field.modulus.toNat)
    (hp : (s.pending != 0) = true) (size : Nat)
    (hsz : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (heq : (s.entry == size) = true) :
    let s' : Native.Scan.State :=
      { dense := s.dense, column := s.column + 1, last := s.last,
        chargedUntil := s.chargedUntil, leading := s.leading, sugar := s.sugar, factor := s.factor }
    ScanInv field columns slots pivots S t s' ∧ scanCost columns s' + (l ++ [x]).length ≤ c0 ∧
      s'.chargedUntil ≤ columns ∧ s'.factor.toNat < field.modulus.toNat := by
  obtain ⟨-, hc, -, -, hle, -⟩ := pending_facts htable hI hp size hsz
  have hp' : s.pending ≠ 0 := by simpa using hp
  have he : s.entry = size := by simpa using heq
  refine ⟨scanInv_finish' htable hS s hI hp size hsz heq, ?_, hcu, hfa⟩
  have := cost_split hc
  simp only [scanCost, hp', ite_false, List.length_append, List.length_cons, List.length_nil] at hcost ⊢
  simp only [ite_true]
  omega

theorem next_update (htable : PivotTable field columns slots pivots)
    {s : Native.Scan.State} (hI : ScanInv field columns slots pivots S t s)
    {c0 : Nat} {l : List Nat} {x : Nat} (hcost : scanCost columns s + l.length ≤ c0)
    (hp : (s.pending != 0) = true) (size : Nat)
    (hsz : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (h1 : ¬s.entry > size) (h2 : ¬(s.entry == size) = true) (s' : Native.Scan.State)
    (hpend : s'.pending = s.pending) (hcol : s'.column = s.column) (hent : s'.entry = s.entry + 1) :
    scanCost columns s' + (l ++ [x]).length ≤ c0 := by
  obtain ⟨-, hc, -, -, hle, -⟩ := pending_facts htable hI hp size hsz
  have hp' : s.pending ≠ 0 := by simpa using hp
  simp only [beq_iff_eq] at h2
  have := cost_split hc
  simp only [scanCost, hp', hpend, hcol, hent, ite_false, List.length_append, List.length_cons,
    List.length_nil] at hcost ⊢
  omega

theorem next_skip {s : Native.Scan.State} {c0 : Nat} {l : List Nat} {x : Nat}
    (hcost : scanCost columns s + l.length ≤ c0)
    (hp : ¬(s.pending != 0) = true)
    (hcl : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (s' : Native.Scan.State) (hpend : s'.pending = s.pending) (hcol : s'.column = s.column + 1) :
    scanCost columns s' + (l ++ [x]).length ≤ c0 := by
  have hp' : s.pending = 0 := by simpa using hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcl
  have := cost_split (show s.column < columns by omega)
  simp only [scanCost, hp', hpend, hcol, ite_true, List.length_append, List.length_cons,
    List.length_nil] at hcost ⊢
  omega

theorem next_start {s : Native.Scan.State} {c0 : Nat} {l : List Nat} {x : Nat}
    (hcost : scanCost columns s + l.length ≤ c0)
    (hp : ¬(s.pending != 0) = true)
    (hcl : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (s' : Native.Scan.State) (hpend : s'.pending ≠ 0) (hcol : s'.column = s.column)
    (hent : s'.entry = 0) :
    scanCost columns s' + (l ++ [x]).length ≤ c0 := by
  have hp' : s.pending = 0 := by simpa using hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcl
  have := cost_split (show s.column < columns by omega)
  simp only [scanCost, hp', hpend, hcol, hent, ite_true, ite_false, List.length_append,
    List.length_cons, List.length_nil] at hcost ⊢
  omega

set_option maxHeartbeats 4000000 in
set_option linter.deprecated.syntax false in
open Std.Do in
private theorem scan_spec (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field))
    (t : ℕ →₀ K field) (st : Native.Scan.State) (work : Nat)
    (htable : PivotTable field columns slots pivots)
    (hS : ∀ i < pivots.size, rowVec field (nativeRow pivots[i]!) ∈ S)
    (hinv : ScanInv field columns slots pivots S t st)
    (hcols : columns ≤ 4294967295) (hcount : pivots.size ≤ 4294967295)
    (hcharged : st.chargedUntil ≤ columns) (hfactor : st.factor.toNat < field.modulus.toNat) :
    Std.Do.Triple (m := Id)
      (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false)
      ⌜True⌝ (PostCond.noThrow fun out => ⌜(out.status = 0 ∨ out.status = 1 ∨ out.status = 2) ∧
        (out.status = 0 → scanCost columns out.state + 4096 ≤ scanCost columns st ∧
          out.state.chargedUntil ≤ columns ∧ out.state.factor.toNat < field.modulus.toNat)⌝) := by
  have hcolsEq : st.dense.size / Native.width field.modulus.toNat = columns := by
    rw [native_width, hinv.size, Nat.mul_div_cancel _ (width_pos field)]
  unfold Native.Scan.portable Native.Scan.portableWith
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜r.status = 1 ∨ r.status = 2⌝)
      (onContinue := fun cursor out => ⌜ScanInv field columns slots pivots S t out.state ∧
        out.status = 0 ∧ scanCost columns out.state + cursor.prefix.length ≤ scanCost columns st ∧
        out.state.chargedUntil ≤ columns ∧ out.state.factor.toNat < field.modulus.toNat⌝)
  all_goals simp only [hcolsEq] at *
  all_goals have hp2 := modulus_two field
  all_goals have hpb := field.bound
  case vc1.isTrue =>
    exfalso
    rename_i h
    have hmod : st.dense.size % Native.width field.modulus.toNat = 0 := by
      rw [native_width, hinv.size]; exact Nat.mul_mod_left _ _
    have hsl := htable.slots_size
    have hcl := hinv.column_le
    have hll := hinv.last_lt
    have hld : st.leading ≤ columns := by
      rcases hinv.leading with ⟨h0, -⟩ | ⟨-, h1, -⟩ <;> omega
    have hpe : st.pending ≤ pivots.size ∧ st.entry ≤ 4294967295 ∧
        (st.pending = 0 → st.entry = 0) ∧ (st.pending ≠ 0 → st.column < columns) := by
      by_cases hp : st.pending = 0
      · have := (hinv.idle hp).1; omega
      · obtain ⟨h1, h2, -, h4, -⟩ := hinv.pending hp
        have := size_le (htable.valid _ (show st.pending - 1 < pivots.size by omega))
        omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
      ne_eq] at h
    omega
  all_goals first
    | (exfalso
       rcases ‹_ ∨ _› with ⟨-, hI, -⟩ | ⟨_, -, hbad, -⟩
       · first
         | exact bad_entry htable hI ‹_› _ ‹_› ‹_›
         | exact bad_update htable hI ‹_› _ ‹_› ‹_› ‹_› ‹_›
         | exact bad_cell htable hI ‹_› _ ‹_› ‹_› ‹_› ‹_›
         | exact bad_row htable hcols (pending_lt hI ‹_›) _ ‹_› ‹_›
         | exact bad_column hI ‹_› ‹_›
         | exact bad_slot htable hI ‹_› ‹_› ‹_›
         | exact bad_row htable hcols (idle_facts htable hI ‹_› ‹_›).2.1 _ ‹_› ‹_›
         | exact bad_lead htable hI ‹_› ‹_› ‹_›
         | exact bad_last htable hI ‹_› ‹_› _ ‹_› ‹_›
       · simp at hbad)
    | skip
  case vc5.step.isTrue.h_1.isFalse.isTrue.isFalse =>
    obtain ⟨-, hI, hst, hcost, hcu, hfa⟩ := (‹_ ∨ _›).resolve_right (by simp)
    obtain ⟨n1, n2, n3, n4⟩ := next_finish htable hS hI hcost hcu hfa ‹_› _ ‹_› ‹_›
    exact Or.inl ⟨trivial, n1, hst, n2, n3, n4⟩
  case vc8.step.isTrue.h_1.isFalse.isFalse.isFalse.isFalse =>
    obtain ⟨-, hI, hst, hcost, hcu, hfa⟩ := (‹_ ∨ _›).resolve_right (by simp)
    exact Or.inl ⟨trivial, scanInv_update htable _ hI (by simpa using ‹(_ != 0) = true›) _ ‹_›
      (by have h1 := ‹¬ _ > _›; have h2 := ‹¬ (_ == _) = true›; simp at h2; omega), hst,
      next_update htable hI hcost ‹_› _ ‹_› ‹_› ‹_› _ rfl rfl rfl, hcu, hfa⟩
  case vc13.step.isFalse.isFalse.isTrue.isFalse.isFalse.isTrue =>
    obtain ⟨-, hI, hst, hcost, hcu, hfa⟩ := (‹_ ∨ _›).resolve_right (by simp)
    have hl := hI.last_lt
    exact Or.inl ⟨trivial, scanInv_skip _ hI _ ‹_› ‹_› ‹_›, hst,
      next_skip hcost ‹_› ‹_› _ rfl rfl, by omega, hfa⟩
  case vc21.step.isFalse.isFalse.isFalse.isFalse.isTrue =>
    obtain ⟨-, hI, hst, hcost, hcu, hfa⟩ := (‹_ ∨ _›).resolve_right (by simp)
    exact Or.inl ⟨trivial, scanInv_skip _ hI _ ‹_› ‹_› ‹_›, hst,
      next_skip hcost ‹_› ‹_› _ rfl rfl, hcu, hfa⟩
  case vc18.step.isFalse.isFalse.isTrue.isFalse.isFalse.isFalse.isFalse.h_1.isFalse.isFalse.isFalse =>
    obtain ⟨-, hI, hst, hcost, hcu, hfa⟩ := (‹_ ∨ _›).resolve_right (by simp)
    have hl := hI.last_lt
    have hcell := hI.canonical _ (idle_facts htable hI ‹_› ‹_›).1
    have ha := (idle_facts htable hI ‹_› ‹_›).2.2.2.2
    exact Or.inl ⟨trivial, scanInv_start htable _ hI _ ‹_› ‹_› ‹_› _ ‹_›, hst,
      next_start hcost ‹_› ‹_› _ ha rfl rfl, by omega,
      by rw [native_width]; change (cell field _ _).toUInt64.toNat < _; rw [cell_lt_two_pow field hcell]; exact hcell⟩
  case vc26.step.isFalse.isFalse.isFalse.isFalse.isFalse.isFalse.h_1.isFalse.isFalse.isFalse =>
    obtain ⟨-, hI, hst, hcost, hcu, hfa⟩ := (‹_ ∨ _›).resolve_right (by simp)
    have hcell := hI.canonical _ (idle_facts htable hI ‹_› ‹_›).1
    have ha := (idle_facts htable hI ‹_› ‹_›).2.2.2.2
    exact Or.inl ⟨trivial, scanInv_start htable _ hI _ ‹_› ‹_› ‹_› _ ‹_›, hst,
      next_start hcost ‹_› ‹_› _ ha rfl rfl, hcu,
      by rw [native_width]; change (cell field _ _).toUInt64.toNat < _; rw [cell_lt_two_pow field hcell]; exact hcell⟩
  case vc28.isFalse.pre =>
    exact Or.inl ⟨trivial, hinv, trivial, by simp, hcharged, hfactor⟩
  case vc29.isFalse.post.success.h_1 =>
    rename_i r a hra hI' _
    obtain ⟨h, -⟩ | ⟨a', ha', -, hs⟩ := hI'
    · rw [h] at hra; cases hra
    · rw [ha'] at hra
      injection hra with e
      subst e
      rcases hs with h | h
      · exact ⟨Or.inr (Or.inl h), fun h0 => absurd (h0.symm.trans h) (by decide)⟩
      · exact ⟨Or.inr (Or.inr h), fun h0 => absurd (h0.symm.trans h) (by decide)⟩
  case vc30.isFalse.post.success.h_2 =>
    rcases ‹_ ∨ _› with ⟨-, -, hst, hcost, hcu, hfa⟩ | ⟨a, ha, -⟩
    · have hlen : ([:4096].toList).length = 4096 := by simp [Std.Legacy.Range.toList]
      rw [hlen] at hcost
      simp [hst, hcost, hcu, hfa]
    · rw [ha] at ‹_ = none›; cases ‹some _ = none›
  all_goals exact Or.inr ⟨_, rfl, trivial, by simp⟩

/-- One bounded scan call on a state satisfying `ScanInv` over a valid pivot table
never reports a malformed state: it completes (status 1), exhausts its work
allowance (status 2), or ends its quantum (status 0) after consuming 4096 units
of `scanCost`, keeping its charged prefix and pending factor in range. -/
theorem scan_progress (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field))
    (t : ℕ →₀ K field) (st : Native.Scan.State) (work : Nat)
    (htable : PivotTable field columns slots pivots)
    (hS : ∀ i < pivots.size, rowVec field (nativeRow pivots[i]!) ∈ S)
    (hinv : ScanInv field columns slots pivots S t st)
    (hcols : columns ≤ 4294967295) (hcount : pivots.size ≤ 4294967295)
    (hcharged : st.chargedUntil ≤ columns) (hfactor : st.factor.toNat < field.modulus.toNat) :
    let out := Native.Scan.portable field.modulus slots pivots st 4096 work 0 false
    (out.status = 0 ∨ out.status = 1 ∨ out.status = 2) ∧
      (out.status = 0 → scanCost columns out.state + 4096 ≤ scanCost columns st ∧
        out.state.chargedUntil ≤ columns ∧ out.state.factor.toNat < field.modulus.toNat) :=
  (scan_spec field columns slots pivots S t st work htable hS hinv hcols hcount hcharged
    hfactor) True.intro

/--
info: 'HexGroebnerTheory.Refines.MatrixErrors.scan_progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms scan_progress

end HexGroebnerTheory.Refines.MatrixErrors
