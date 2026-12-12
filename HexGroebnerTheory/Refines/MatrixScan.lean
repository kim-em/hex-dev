/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixRows
public import HexGroebner.Matrix
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! The native scan preserves `ScanInv`.

`scan_inv` shows that one bounded call of the portable scan transition
preserves the scan invariant whenever it ends a quantum or completes, and that
a completed scan has no pending update and has passed its last column.
`scan_done` reads off the completed accumulator: it lies in the row's coset
modulo the pivot span, is zero at every pivot column, and is either zero or
has its first nonzero cell, without a pivot, at the recorded leading column. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Rows
open Hex.Groebner

theorem width_pos (field : PrimeField) : 0 < field.width.bytes := by
  cases field.width <;> decide

theorem modulus_le (field : PrimeField) : field.modulus.toNat ≤ 256 ^ field.width.bytes := by
  have hb := field.bound
  unfold PrimeField.width
  split_ifs with h1 h2
  · simp only [Width.bytes, UInt64.le_iff_toNat_le] at *
    exact h1
  · simp only [Width.bytes, UInt64.le_iff_toNat_le] at *
    exact h2
  · simp only [Width.bytes]
    omega

theorem column_read (q : Native.Scan.Pivot) (k : Nat) :
    Native.read q.columns 4 (4 * k) = column (nativeRow q) k := by
  rw [column, MatrixBytes.packed_read]
  simp [nativeRow, Width.bytes, Nat.mul_comm]

theorem coeff_read (field : PrimeField) (q : Native.Scan.Pivot) (k : Nat) :
    Native.read q.coefficients field.width.bytes (field.width.bytes * k) =
      coeff field (nativeRow q) k := by
  rw [coeff, MatrixBytes.packed_read]
  simp [nativeRow, Nat.mul_comm]

theorem rowSize_some (w : Nat) (q : Native.Scan.Pivot) (n : Nat)
    (h : Native.Scan.rowSize w q = some n) : n = (nativeRow q).size := by
  unfold Native.Scan.rowSize at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    rw [← h]; rfl

theorem cell_write (field : PrimeField) (data : ByteArray) (j v i : Nat)
    (hj : field.width.bytes * j + field.width.bytes ≤ data.size)
    (hv : v < 256 ^ field.width.bytes) :
    cell field (Native.write data field.width.bytes (field.width.bytes * j) v) i =
      if i = j then v else cell field data i := by
  unfold cell
  split_ifs with h
  · subst h
    rw [MatrixBytes.read_write_self _ _ _ _ hj, Nat.mod_eq_of_lt hv]
  · rw [MatrixBytes.read_write_disjoint]
    rcases Nat.lt_or_gt_of_ne h with h | h
    · left; nlinarith
    · right; nlinarith

theorem denseVec_write (field : PrimeField) (columns : Nat) (data : ByteArray) (j v : Nat)
    (hsize : data.size = columns * field.width.bytes) (hj : j < columns)
    (hv : v < 256 ^ field.width.bytes) :
    denseVec field columns (Native.write data field.width.bytes (field.width.bytes * j) v) =
      denseVec field columns data +
        Finsupp.single j (((v : Nat) : K field) - ((cell field data j : Nat) : K field)) := by
  have hb : field.width.bytes * j + field.width.bytes ≤ data.size := by
    rw [hsize]; nlinarith
  ext i
  simp only [denseVec_apply, Finsupp.add_apply, Finsupp.single_apply,
    cell_write field data j v i hb hv]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [hij, Ne.symm hij]

/-- The canonical scalar update of the scan is subtraction of the product. -/
theorem sub_value (p a f b : Nat) (ha : a < p) :
    (if a + p - f * b % p ≥ p then a + p - f * b % p - p else a + p - f * b % p) < p ∧
    (((if a + p - f * b % p ≥ p then a + p - f * b % p - p else a + p - f * b % p) : Nat) :
      ZMod p) = (a : ZMod p) - (f : ZMod p) * (b : ZMod p) := by
  have hp : 0 < p := by omega
  have hm : f * b % p < p := Nat.mod_lt _ hp
  refine ⟨by split_ifs <;> omega, ?_⟩
  have e : ((a + p - f * b % p : Nat) : ZMod p) = (a : ZMod p) - (f : ZMod p) * (b : ZMod p) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
    push_cast; ring
  split_ifs with h
  · rw [Nat.cast_sub h, e, ZMod.natCast_self, sub_zero]
  · exact e

theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b :=
  ite_eq_right_iff.mpr fun hc => absurd hc h

theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a :=
  ite_eq_left_iff.mpr fun hc => absurd h hc

theorem eq_zero_of_cast (p v : Nat) (hv : v < p) (h : ((v : Nat) : ZMod p) = 0) : v = 0 := by
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hv] at this
  exact this

variable {field : PrimeField} {columns : Nat} {slots : ByteArray}
  {pivots : Array Native.Scan.Pivot} {S : Submodule (K field) (ℕ →₀ K field)}
  {t : ℕ →₀ K field}

/-- Completing a pending update advances past its pivot column. -/
theorem scanInv_finish (htable : PivotTable field columns slots pivots)
    (hS : ∀ i < pivots.size, rowVec field (nativeRow pivots[i]!) ∈ S)
    (s : Native.Scan.State) (hinv : ScanInv field columns slots pivots S t s)
    (hpend : s.pending ≠ 0) (size : Nat)
    (hsize : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (heq : s.entry = size) :
    ScanInv field columns slots pivots S t
      { dense := s.dense, column := s.column + 1, last := s.last,
        chargedUntil := s.chargedUntil, leading := s.leading, sugar := s.sugar,
        factor := s.factor } := by
  obtain ⟨hle, hcol, hslot, hent, hlast, hfac, h0, hpos, hvec⟩ := hinv.pending hpend
  have hs := rowSize_some _ _ _ hsize
  have hi : s.pending - 1 < pivots.size := by omega
  have hmon := htable.monic _ hi
  have hc0 : cell field s.dense s.column = 0 := hpos (by rw [heq, hs]; exact hmon.1)
  refine ⟨hinv.size, hinv.canonical, hinv.last_lt, hinv.beyond, by simp; omega, ?_, ?_, ?_, ?_⟩
  · intro j hj hsj
    simp only at hj ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hinv.reduced j h hsj
    · rw [h]; exact hc0
  · simp only
    rcases hinv.leading with ⟨hl, hz⟩ | ⟨hl, hlt, hsl, hne, hz⟩
    · left
      refine ⟨hl, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact hz j h
      · rw [h]; exact hc0
    · right; exact ⟨hl, by omega, hsl, hne, hz⟩
  · intro _
    refine ⟨rfl, ?_⟩
    simp only
    have hr := S.smul_mem ((s.factor.toNat : Nat) : K field) (hS _ hi)
    have e : denseVec field columns s.dense - t =
        (denseVec field columns s.dense +
          ((s.factor.toNat : Nat) : K field) • prefixVec field (nativeRow pivots[s.pending - 1]!) s.entry
            - t) - ((s.factor.toNat : Nat) : K field) • rowVec field (nativeRow pivots[s.pending - 1]!) := by
      rw [heq, hs, rowVec]; abel
    rw [e]
    exact S.sub_mem hvec hr
  · intro h; exact absurd rfl h

/-- One entry of a pending pivot update. -/
theorem scanInv_update (htable : PivotTable field columns slots pivots)
    (s : Native.Scan.State) (hinv : ScanInv field columns slots pivots S t s)
    (hpend : s.pending ≠ 0) (size : Nat)
    (hsize : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (hlt : s.entry < size) :
    ScanInv field columns slots pivots S t
      { dense :=
          Native.write s.dense (Native.width field.modulus.toNat)
            (Native.width field.modulus.toNat *
              Native.read pivots[s.pending - 1]!.columns 4 (4 * s.entry))
            (if
                Native.read s.dense (Native.width field.modulus.toNat)
                        (Native.width field.modulus.toNat *
                          Native.read pivots[s.pending - 1]!.columns 4 (4 * s.entry)) +
                      field.modulus.toNat -
                    s.factor.toNat *
                        Native.read pivots[s.pending - 1]!.coefficients (Native.width field.modulus.toNat)
                          (Native.width field.modulus.toNat * s.entry) %
                      field.modulus.toNat ≥
                  field.modulus.toNat then
              Native.read s.dense (Native.width field.modulus.toNat)
                      (Native.width field.modulus.toNat *
                        Native.read pivots[s.pending - 1]!.columns 4 (4 * s.entry)) +
                    field.modulus.toNat -
                  s.factor.toNat *
                      Native.read pivots[s.pending - 1]!.coefficients (Native.width field.modulus.toNat)
                        (Native.width field.modulus.toNat * s.entry) %
                    field.modulus.toNat -
                field.modulus.toNat
            else
              Native.read s.dense (Native.width field.modulus.toNat)
                    (Native.width field.modulus.toNat *
                      Native.read pivots[s.pending - 1]!.columns 4 (4 * s.entry)) +
                  field.modulus.toNat -
                s.factor.toNat *
                    Native.read pivots[s.pending - 1]!.coefficients (Native.width field.modulus.toNat)
                      (Native.width field.modulus.toNat * s.entry) %
                  field.modulus.toNat),
        column := s.column, last := s.last, chargedUntil := s.chargedUntil,
        leading := s.leading, pending := s.pending, entry := s.entry + 1,
        sugar := s.sugar, factor := s.factor } := by
  obtain ⟨hle, hcol, hslot, hent, hlast, hfac, h0, hpos, hvec⟩ := hinv.pending hpend
  have hs := rowSize_some _ _ _ hsize
  have hi : s.pending - 1 < pivots.size := by omega
  have hval := htable.valid _ hi
  have hmon := htable.monic _ hi
  have hlead : lead (nativeRow pivots[s.pending - 1]!) = s.column := by
    have := (htable.lead_slot s.column hcol (by rw [hslot]; exact hpend)).2
    rw [hslot] at this; exact this
  simp only [native_width, column_read, coeff_read]
  set r := nativeRow pivots[s.pending - 1]! with hr
  set j := column r s.entry with hj
  set b := coeff field r s.entry with hb
  set f := s.factor.toNat with hf
  rw [show Native.read s.dense field.width.bytes (field.width.bytes * j) = cell field s.dense j from rfl]
  set a := cell field s.dense j with ha
  have hrs : s.entry < r.size := by rw [← hs]; exact hlt
  have hjc : j < columns := hval.column_lt _ hrs
  have hcj : s.column ≤ j := by
    rcases Nat.eq_zero_or_pos s.entry with h | h
    · rw [hj, h, ← hlead]; rfl
    · have := hval.increasing 0 s.entry h hrs
      rw [lead] at hlead; omega
  have hjl : j ≤ s.last := by
    refine le_trans ?_ hlast
    rcases Nat.lt_or_ge s.entry (r.size - 1) with h | h
    · exact le_of_lt (hval.increasing _ _ h (by omega))
    · rw [hj, show s.entry = r.size - 1 by omega]
  have hap : a < field.modulus.toNat := hinv.canonical j hjc
  obtain ⟨hvlt, hvK⟩ := sub_value field.modulus.toNat a f b hap
  generalize (if a + field.modulus.toNat - f * b % field.modulus.toNat ≥ field.modulus.toNat then
      a + field.modulus.toNat - f * b % field.modulus.toNat - field.modulus.toNat
    else a + field.modulus.toNat - f * b % field.modulus.toNat) = v at hvlt hvK ⊢
  have hv256 : v < 256 ^ field.width.bytes := lt_of_lt_of_le hvlt (modulus_le field)
  have hbd : field.width.bytes * j + field.width.bytes ≤ s.dense.size := by
    rw [hinv.size]; nlinarith
  have hcell (i : Nat) := cell_write field s.dense j v i hbd hv256
  refine ⟨by simp [hinv.size], ?_, hinv.last_lt, ?_, hinv.column_le, ?_, ?_, ?_, ?_⟩
  · intro i hi'
    simp only [hcell]
    split_ifs
    · exact hvlt
    · exact hinv.canonical i hi'
  · intro i hi' hil
    simp only at hil ⊢
    rw [hcell, ite_neg' (by omega)]
    exact hinv.beyond i hi' hil
  · intro i hi' hsi
    simp only at hi' ⊢
    rw [hcell, ite_neg' (by omega)]
    exact hinv.reduced i hi' hsi
  · simp only
    rcases hinv.leading with ⟨hl, hz⟩ | ⟨hl, hlt', hsl, hne, hz⟩
    · left
      exact ⟨hl, fun i hi' => by rw [hcell, ite_neg' (by omega)]; exact hz i hi'⟩
    · right
      refine ⟨hl, hlt', hsl, ?_, fun i hi' => ?_⟩
      · rw [hcell, ite_neg' (by omega)]; exact hne
      · rw [hcell, ite_neg' (by omega)]; exact hz i hi'
  · intro h; exact absurd h hpend
  · intro _
    simp only
    rw [← hr]
    refine ⟨hle, hcol, hslot, by omega, hlast, hfac, fun h => absurd h (by omega), fun _ => ?_, ?_⟩
    · rw [hcell]
      split_ifs with hjc'
      · -- the first entry cancels the pivot column
        apply eq_zero_of_cast _ _ hvlt
        rw [hvK]
        have he : s.entry = 0 := by
          by_contra h
          have := hval.increasing 0 s.entry (by omega) hrs
          rw [lead] at hlead; omega
        have ha' : a = f := by rw [ha, ← hjc']; exact h0 he
        have hb' : b = 1 := by rw [hb, he]; exact hmon.2
        rw [ha', hb']; push_cast; ring
      · have he : 0 < s.entry := by
          by_contra h
          apply hjc'; rw [hj, show s.entry = 0 by omega, ← hlead]; rfl
        exact hpos he
    · rw [denseVec_write field columns s.dense j v hinv.size hjc hv256, prefixVec_succ, ← hj, ← hb,
        ← ha]
      have key : (v : K field) - (a : K field) + (f : K field) * (b : K field) = 0 := by
        rw [hvK]; ring
      have e : denseVec field columns s.dense + Finsupp.single j ((v : K field) - (a : K field)) +
          (f : K field) • (prefixVec field r s.entry + Finsupp.single j (b : K field)) - t =
          (denseVec field columns s.dense + (f : K field) • prefixVec field r s.entry - t) +
            Finsupp.single j ((v : K field) - (a : K field) + (f : K field) * (b : K field)) := by
        rw [smul_add, Finsupp.smul_single, smul_eq_mul, Finsupp.single_add]
        abel
      rw [e, key, Finsupp.single_zero, add_zero]
      exact hvec

/-- Passing a column without a pivot update, possibly recording the leading column. -/
theorem scanInv_skip (s : Native.Scan.State) (hinv : ScanInv field columns slots pivots S t s)
    (cu : Nat) (hpend : ¬(s.pending != 0) = true)
    (hcol : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (ha : (Native.read s.dense (Native.width field.modulus.toNat)
          (Native.width field.modulus.toNat * s.column) == 0 ||
        Native.read slots 4 (4 * s.column) == 0) = true) :
    ScanInv field columns slots pivots S t
      { dense := s.dense, column := s.column + 1, last := s.last, chargedUntil := cu,
        leading :=
          if (Native.read s.dense (Native.width field.modulus.toNat)
                (Native.width field.modulus.toNat * s.column) != 0 && s.leading == 0) = true then
            s.column + 1
          else s.leading,
        pending := s.pending, entry := s.entry, sugar := s.sugar, factor := s.factor } := by
  simp only [native_width] at ha ⊢
  rw [show Native.read s.dense field.width.bytes (field.width.bytes * s.column) =
    cell field s.dense s.column from rfl] at ha ⊢
  rw [show Native.read slots 4 (4 * s.column) = slot slots s.column from rfl] at ha
  have hp0 : s.pending = 0 := by simpa using hpend
  have hc : s.column < columns := by simp at hcol; omega
  have ha' : cell field s.dense s.column = 0 ∨ slot slots s.column = 0 := by simpa using ha
  refine ⟨hinv.size, hinv.canonical, hinv.last_lt, hinv.beyond, by simp; omega, ?_, ?_, ?_, ?_⟩
  · intro j hj hsj
    simp only at hj ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hinv.reduced j h hsj
    · subst h; rcases ha' with h | h
      · exact h
      · exact absurd h hsj
  · simp only
    by_cases hz : cell field s.dense s.column = 0
    · have : ¬((cell field s.dense s.column != 0 && s.leading == 0) = true) := by simp [hz]
      rw [ite_neg' this]
      rcases hinv.leading with ⟨hl, hz'⟩ | ⟨hl, hlt, hsl, hne, hz'⟩
      · left
        refine ⟨hl, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact hz' j h
        · rw [h]; exact hz
      · right; exact ⟨hl, by omega, hsl, hne, hz'⟩
    · have hs0 : slot slots s.column = 0 := ha'.resolve_left hz
      by_cases hl : s.leading = 0
      · have : (cell field s.dense s.column != 0 && s.leading == 0) = true := by simp [hz, hl]
        rw [ite_pos' this]
        right
        rcases hinv.leading with ⟨_, hz'⟩ | ⟨hl', _⟩
        · exact ⟨by omega, by omega, hs0, hz, hz'⟩
        · exact absurd hl hl'
      · have : ¬((cell field s.dense s.column != 0 && s.leading == 0) = true) := by simp [hl]
        rw [ite_neg' this]
        rcases hinv.leading with ⟨hl', _⟩ | ⟨hl', hlt, hsl, hne, hz'⟩
        · exact absurd hl' hl
        · right; exact ⟨hl', by omega, hsl, hne, hz'⟩
  · intro _; exact hinv.idle hp0
  · intro h; exact absurd hp0 h

/-- Starting a pivot update at a nonzero cell whose column has a pivot. -/
theorem scanInv_start (htable : PivotTable field columns slots pivots)
    (s : Native.Scan.State) (hinv : ScanInv field columns slots pivots S t s)
    (cu : Nat) (hpend : ¬(s.pending != 0) = true)
    (hcol : ¬(decide (s.column ≥ columns) || decide (s.column > s.last)) = true)
    (ha : ¬(Native.read s.dense (Native.width field.modulus.toNat)
          (Native.width field.modulus.toNat * s.column) == 0 ||
        Native.read slots 4 (4 * s.column) == 0) = true)
    (size : Nat)
    (hsize : Native.Scan.rowSize (Native.width field.modulus.toNat)
      pivots[Native.read slots 4 (4 * s.column) - 1]! = some size) :
    ScanInv field columns slots pivots S t
      { dense := s.dense, column := s.column,
        last := max s.last
          (Native.read pivots[Native.read slots 4 (4 * s.column) - 1]!.columns 4 (4 * (size - 1))),
        chargedUntil := cu, leading := s.leading,
        pending := Native.read slots 4 (4 * s.column),
        sugar := max s.sugar pivots[Native.read slots 4 (4 * s.column) - 1]!.sugar,
        factor := (Native.read s.dense (Native.width field.modulus.toNat)
          (Native.width field.modulus.toNat * s.column)).toUInt64 } := by
  simp only [native_width, column_read] at ha hsize ⊢
  rw [show Native.read s.dense field.width.bytes (field.width.bytes * s.column) =
    cell field s.dense s.column from rfl] at ha ⊢
  rw [show Native.read slots 4 (4 * s.column) = slot slots s.column from rfl] at ha hsize ⊢
  have hp0 : s.pending = 0 := by simpa using hpend
  have hc : s.column < columns := by simp at hcol; omega
  have ha' : cell field s.dense s.column ≠ 0 ∧ slot slots s.column ≠ 0 := by simpa using ha
  obtain ⟨hle, hlead⟩ := htable.lead_slot s.column hc ha'.2
  have hi : slot slots s.column - 1 < pivots.size := by omega
  have hs := rowSize_some _ _ _ hsize
  have hval := htable.valid _ hi
  have hmon := htable.monic _ hi
  have hap := hinv.canonical _ hc
  have hlast : column (nativeRow pivots[slot slots s.column - 1]!) (size - 1) < columns :=
    hval.column_lt _ (by rw [hs]; have := hmon.1; omega)
  have hfac : (cell field s.dense s.column).toUInt64.toNat = cell field s.dense s.column := by
    have := field.bound
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  refine ⟨hinv.size, hinv.canonical, by simp only; have := hinv.last_lt; omega, ?_, hinv.column_le, hinv.reduced,
    hinv.leading, ?_, ?_⟩
  · intro j hj hjl
    simp only at hjl
    exact hinv.beyond j hj (by omega)
  · intro h; exact absurd h ha'.2
  · intro _
    simp only
    refine ⟨hle, hc, by first | rfl | trivial, Nat.zero_le _, ?_, by rw [hfac]; exact hap, fun _ => by rw [hfac],
      fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
    · rw [← hs]; exact le_max_right _ _
    · rw [prefixVec_zero, smul_zero, add_zero]
      exact (hinv.idle hp0).2

/-- A completed scan state, as returned with status one. -/
theorem scanInv_complete (s : Native.Scan.State)
    (hpend : ¬(s.pending != 0) = true)
    (hcol : (decide (s.column ≥ columns) || decide (s.column > s.last)) = true) :
    s.pending = 0 ∧ (columns ≤ s.column ∨ s.last < s.column) := by
  refine ⟨by simpa using hpend, ?_⟩
  simp at hcol; omega

/-- Postcondition of one scan call: the invariant holds on a suspended or
completed scan, and completion has passed the last column. -/
def ScanPost (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field))
    (t : ℕ →₀ K field) (out : Native.Scan.Result) : Prop :=
  (out.status = 0 ∨ out.status = 1) →
    ScanInv field columns slots pivots S t out.state ∧
      (out.status = 1 → out.state.pending = 0 ∧
        (columns ≤ out.state.column ∨ out.state.last < out.state.column))

theorem scanInv_finish' (htable : PivotTable field columns slots pivots)
    (hS : ∀ i < pivots.size, rowVec field (nativeRow pivots[i]!) ∈ S)
    (s : Native.Scan.State) (hinv : ScanInv field columns slots pivots S t s)
    (hpend : (s.pending != 0) = true) (size : Nat)
    (hsize : Native.Scan.rowSize (Native.width field.modulus.toNat) pivots[s.pending - 1]! = some size)
    (heq : (s.entry == size) = true) :
    ScanInv field columns slots pivots S t
      { dense := s.dense, column := s.column + 1, last := s.last,
        chargedUntil := s.chargedUntil, leading := s.leading, sugar := s.sugar,
        factor := s.factor } :=
  scanInv_finish htable hS s hinv (by simpa using hpend) size hsize (by simpa using heq)

theorem post_some (r : Option Native.Scan.Result × Native.Scan.Result) (a : Native.Scan.Result)
    (H : r.1 = none ∧ ScanInv field columns slots pivots S t r.2.state ∧ r.2.status = 0 ∨
      ∃ a, r.1 = some a ∧ True ∧ ScanPost field columns slots pivots S t a)
    (h : r.1 = some a) : ScanPost field columns slots pivots S t a := by
  rcases H with ⟨h1, -, -⟩ | ⟨a', h1, -, hP⟩
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1; exact hP

theorem post_none (r : Option Native.Scan.Result × Native.Scan.Result)
    (H : r.1 = none ∧ ScanInv field columns slots pivots S t r.2.state ∧ r.2.status = 0 ∨
      ∃ a, r.1 = some a ∧ True ∧ ScanPost field columns slots pivots S t a)
    (h : r.1 = none) : ScanPost field columns slots pivots S t r.2 := by
  rcases H with ⟨-, hI, hst⟩ | ⟨a', h1, -, -⟩
  · exact fun _ => ⟨hI, fun h' => by rw [hst] at h'; cases h'⟩
  · rw [h] at h1; cases h1

set_option maxHeartbeats 4000000 in
set_option linter.deprecated.syntax false in
open Std.Do in
private theorem scan_spec (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field))
    (t : ℕ →₀ K field) (st : Native.Scan.State) (work : Nat)
    (htable : PivotTable field columns slots pivots)
    (hS : ∀ i < pivots.size, rowVec field (nativeRow pivots[i]!) ∈ S)
    (hinv : ScanInv field columns slots pivots S t st) :
    Std.Do.Triple (m := Id)
      (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false)
      ⌜True⌝ (PostCond.noThrow fun out => ⌜ScanPost field columns slots pivots S t out⌝) := by
  have hcols : st.dense.size / Native.width field.modulus.toNat = columns := by
    rw [native_width, hinv.size, Nat.mul_div_cancel _ (width_pos field)]
  unfold Native.Scan.portable Native.Scan.portableWith
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜ScanPost field columns slots pivots S t r⌝)
      (onContinue := fun _ out => ⌜ScanInv field columns slots pivots S t out.state ∧ out.status = 0⌝)
  case vc29.isFalse.post.success.h_1 => exact post_some _ _ ‹_› ‹_›
  case vc30.isFalse.post.success.h_2 => exact post_none _ ‹_› ‹_›
  all_goals
    first
    | (right; refine ⟨_, rfl, trivial, ?_⟩; intro h; simp at h; done)
    | (intro h; simp at h)
    | skip
  all_goals try simp only [hcols] at *
  all_goals
    first
    | (left; exact ⟨trivial, hinv⟩)
    | (obtain ⟨-, hI, hst⟩ := (‹_ ∨ _›).resolve_right (by simp)
       first
       | (right; exact ⟨_, rfl, trivial, fun _ => ⟨hI, fun _ => scanInv_complete _ ‹_› ‹_›⟩⟩)
       | (left; refine ⟨trivial, ?_, hst⟩
          first
          | exact scanInv_finish' htable hS _ hI ‹_› _ ‹_› ‹_›
          | exact scanInv_update htable _ hI (by simpa using ‹(_ != 0) = true›) _ ‹_›
              (by have h1 := ‹¬ _ > _›; have h2 := ‹¬ (_ == _) = true›; simp at h2; omega)
          | exact scanInv_skip _ hI _ ‹_› ‹_› ‹_›
          | exact scanInv_start htable _ hI _ ‹_› ‹_› ‹_› _ ‹_›))

/-- One bounded scan call preserves the scan invariant whenever it suspends
(status 0) or completes (status 1); completion leaves no pending update and has
passed the last column or the end of the workspace. -/
theorem scan_inv (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field))
    (t : ℕ →₀ K field) (st : Native.Scan.State) (work : Nat)
    (htable : PivotTable field columns slots pivots)
    (hS : ∀ i < pivots.size, rowVec field (nativeRow pivots[i]!) ∈ S)
    (hinv : ScanInv field columns slots pivots S t st)
    (hstatus : (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).status = 0 ∨
      (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).status = 1) :
    ScanInv field columns slots pivots S t
        (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).state ∧
      ((Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).status = 1 →
        (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).state.pending = 0 ∧
        (columns ≤ (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).state.column ∨
          (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).state.last <
            (Native.Scan.portable field.modulus slots pivots st 4096 work 0 false).state.column)) :=
  (scan_spec field columns slots pivots S t st work htable hS hinv) True.intro hstatus

/-- A completed scan: the accumulator lies in the row's coset modulo `S`, is
zero at every pivot column, and is either zero or has its first nonzero cell,
which has no pivot, at the leading column. -/
theorem scan_done (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field))
    (t : ℕ →₀ K field) (st : Native.Scan.State)
    (hinv : ScanInv field columns slots pivots S t st) (hpending : st.pending = 0)
    (hdone : columns ≤ st.column ∨ st.last < st.column) :
    denseVec field columns st.dense - t ∈ S ∧
    (∀ c < columns, slot slots c ≠ 0 → cell field st.dense c = 0) ∧
    (st.leading = 0 → ∀ j < columns, cell field st.dense j = 0) ∧
    (st.leading ≠ 0 → st.leading - 1 ≤ st.last ∧ slot slots (st.leading - 1) = 0 ∧
      cell field st.dense (st.leading - 1) ≠ 0 ∧ ∀ j < st.leading - 1, cell field st.dense j = 0) := by
  have hcl := hinv.column_le
  refine ⟨(hinv.idle hpending).2, fun c hc hs => ?_, fun hl j hj => ?_, fun hl => ?_⟩
  · rcases Nat.lt_or_ge c st.column with h | h
    · exact hinv.reduced c h hs
    · exact hinv.beyond c hc (by omega)
  · rcases hinv.leading with ⟨_, hz⟩ | ⟨hl', _⟩
    · rcases Nat.lt_or_ge j st.column with h | h
      · exact hz j h
      · exact hinv.beyond j hj (by omega)
    · exact absurd hl hl'
  · rcases hinv.leading with ⟨hl', _⟩ | ⟨_, hlt, hsl, hne, hz⟩
    · exact absurd hl' hl
    · refine ⟨?_, hsl, hne, hz⟩
      by_contra h
      exact hne (hinv.beyond _ (by omega) (by omega))

/-- info: 'HexGroebnerTheory.Refines.Rows.scan_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_inv

/-- info: 'HexGroebnerTheory.Refines.Rows.scan_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_done

end HexGroebnerTheory.Refines.Rows
