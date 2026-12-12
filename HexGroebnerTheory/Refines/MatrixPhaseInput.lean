/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.MatrixState
public import HexGroebner.MatrixState
import all HexGroebnerTheory.Refines.MatrixStep
import all HexGroebnerTheory.Refines.MatrixInv
public import HexGroebnerTheory.Refines.MatrixInv
import HexGroebnerTheory.Refines.MatrixInstall

/-! Preservation of the semantic invariant by the input phase. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Hex.Groebner.MatrixState Rows Step Std.Do


/-- Scattering the entries of a valid row into a zero accumulator. -/
private theorem scatter (field : PrimeField) (columns : Nat) (row : SparseRow)
    (hv : RowValid field columns row) (dense : ByteArray)
    (hsize : dense.size = columns * field.width.bytes)
    (hzero : ∀ j < columns, cell field dense j = 0) (n : Nat) (hn : n ≤ row.size) :
    ((List.range' 0 n).foldl (fun b a => Packed.set field.width b
        (Packed.read .u32 row.columns a).toNat (Packed.read field.width row.coefficients a))
        dense).size = columns * field.width.bytes ∧
    (∀ k < n, cell field ((List.range' 0 n).foldl (fun b a => Packed.set field.width b
        (Packed.read .u32 row.columns a).toNat (Packed.read field.width row.coefficients a))
        dense) (column row k) = coeff field row k) ∧
    (∀ j < columns, (∀ k < n, column row k ≠ j) → cell field ((List.range' 0 n).foldl
        (fun b a => Packed.set field.width b
        (Packed.read .u32 row.columns a).toNat (Packed.read field.width row.coefficients a))
        dense) j = 0) := by
  induction n with
  | zero => exact ⟨hsize, fun k hk => absurd hk (Nat.not_lt_zero _), fun j hj _ => hzero j hj⟩
  | succ n ih =>
    obtain ⟨hs, hc, hz⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range' 0 n).foldl _ dense = out at hs hc hz
    simp only [Nat.zero_add, Nat.one_mul]
    have hcol : column row n < columns := hv.column_lt n (by omega)
    have hb : field.width.bytes * column row n + field.width.bytes ≤ out.size := by
      rw [hs]; nlinarith
    have hval : (Packed.read field.width row.coefficients n).toNat < 256 ^ field.width.bytes :=
      lt_of_lt_of_le (hv.coeff_lt n (by omega)) (modulus_le field)
    have hw (i : Nat) : cell field (Packed.set field.width out (Packed.read .u32 row.columns n).toNat
        (Packed.read field.width row.coefficients n)) i =
        if i = column row n then coeff field row n else cell field out i := by
      rw [MatrixBytes.packed_set, Nat.mul_comm]
      exact cell_write field out _ _ i hb hval
    refine ⟨?_, fun k hk => ?_, fun j hj hne => ?_⟩
    · rw [MatrixBytes.packed_set, MatrixBytes.size_write']; exact hs
    · rw [hw]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · rw [ite_neg' (Nat.ne_of_lt (hv.increasing k n hk (by omega)))]
        exact hc k hk
      · subst hk; simp
    · rw [hw, ite_neg' (fun h => hne n (Nat.lt_succ_self n) h.symm)]
      exact hz j hj fun k hk => hne k (by omega)

/-- The accumulator of a freshly scattered row. -/
private theorem scatter_scan (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field)) (row : SparseRow)
    (hv : RowValid field columns row) (hpos : 0 < row.size) (dense : ByteArray)
    (hsize : dense.size = columns * field.width.bytes)
    (hzero : ∀ j < columns, cell field dense j = 0) (sugar : Nat) :
    ScanInv field columns slots pivots S (rowVec field row)
      { dense := (List.range' 0 row.size).foldl (fun b a => Packed.set field.width b
          (Packed.read .u32 row.columns a).toNat (Packed.read field.width row.coefficients a)) dense
        column := (Packed.read .u32 row.columns 0).toNat
        last := (Packed.read .u32 row.columns (row.size - 1)).toNat
        chargedUntil := (Packed.read .u32 row.columns 0).toNat
        sugar := sugar } := by
  obtain ⟨hs, hc, hz⟩ := scatter field columns row hv dense hsize hzero row.size le_rfl
  generalize (List.range' 0 row.size).foldl _ dense = out at hs hc hz
  have hmono (k : Nat) (hk : k < row.size) : column row 0 ≤ column row k ∧
      column row k ≤ column row (row.size - 1) := by
    constructor
    · rcases Nat.eq_zero_or_pos k with h | h
      · rw [h]
      · exact Nat.le_of_lt (hv.increasing 0 k h hk)
    · rcases Nat.lt_or_ge k (row.size - 1) with h | h
      · exact Nat.le_of_lt (hv.increasing k _ h (by omega))
      · rw [show k = row.size - 1 by omega]
  -- every cell is the row's value
  have hcell (j : Nat) (hj : j < columns) :
      (∃ k < row.size, column row k = j ∧ cell field out j = coeff field row k) ∨
      ((∀ k < row.size, column row k ≠ j) ∧ cell field out j = 0) := by
    by_cases h : ∃ k < row.size, column row k = j
    · obtain ⟨k, hk, rfl⟩ := h
      exact Or.inl ⟨k, hk, rfl, hc k hk⟩
    · refine Or.inr ⟨fun k hk heq => h ⟨k, hk, heq⟩, hz j hj fun k hk heq => h ⟨k, hk, heq⟩⟩
  have hfirst (j : Nat) (hj : j < columns) (hlt : j < column row 0) : cell field out j = 0 :=
    hz j hj fun k hk heq => by have := (hmono k hk).1; omega
  refine ⟨hs, ?_, hv.column_lt _ (by omega), ?_, Nat.le_of_lt (hv.column_lt _ hpos), ?_, ?_,
    ?_, ?_⟩
  · intro j hj
    rcases hcell j hj with ⟨k, hk, _, he⟩ | ⟨_, he⟩
    · rw [he]; exact hv.coeff_lt k hk
    · rw [he]; exact (HexGroebnerTheory.fieldPrime field).pos
  · intro j hj hlt
    dsimp only at hlt
    exact hz j hj fun k hk heq => by have := (hmono k hk).2; simp only [column] at this heq; omega
  · intro j hlt _
    exact hfirst j (lt_trans hlt (hv.column_lt _ hpos)) hlt
  · exact Or.inl ⟨rfl, fun j hlt => hfirst j (lt_trans hlt (hv.column_lt _ hpos)) hlt⟩
  · intro _
    refine ⟨rfl, ?_⟩
    have : denseVec field columns out = rowVec field row := by
      ext j
      rw [denseVec_apply]
      split_ifs with hj
      · rcases hcell j hj with ⟨k, hk, rfl, he⟩ | ⟨hne, he⟩
        · rw [he, rowVec_apply_column field columns row hv k hk]
        · rw [he, rowVec_apply_eq_zero field row j hne, Nat.cast_zero]
      · rw [rowVec_apply_eq_zero field row j fun k hk heq => hj (heq ▸ hv.column_lt k hk)]
    rw [this, sub_self]
    exact zero_mem _
  · intro h; exact absurd rfl h

/-- The installed pivot of a reducer row without a pivot in its leading column. -/
private theorem scaled (field : PrimeField) (columns : Nat) (row out : SparseRow)
    (hv : RowValid field columns row) (hpos : 0 < row.size) (inv : UInt64)
    (hone : (coeff field row 0 * inv.toNat) % field.modulus.toNat = 1)
    (hinv : inv.toNat < field.modulus.toNat)
    (hcols : out.columns = row.columns) (hsz : out.coefficients.size = row.coefficients.size)
    (hcoeff : ∀ k < row.size, coeff field out k = coeff field row k * inv.toNat % field.modulus.toNat) :
    0 < inv.toNat ∧ RowValid field columns out ∧ Monic field out ∧ lead out = lead row ∧
      rowVec field out = ((inv.toNat : ℕ) : K field) • rowVec field row := by
  have hp := HexGroebnerTheory.fieldPrime field
  have hsize : out.size = row.size := by simp only [SparseRow.size, hcols]
  have hcol (k : Nat) : column out k = column row k := by simp only [column, hcols]
  have hpos' : 0 < inv.toNat := by
    rcases Nat.eq_zero_or_pos inv.toNat with h | h
    · rw [h, Nat.mul_zero, Nat.zero_mod] at hone; exact absurd hone (by norm_num)
    · exact h
  refine ⟨hpos', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by omega, ?_⟩, hcol 0, ?_⟩
  · rw [hcols, hv.columns_size, hsize]
  · rw [hsz, hv.coefficients_size, hsize]
  · intro k hk; rw [hcol]; exact hv.column_lt k (by omega)
  · intro i j hij hj; rw [hcol, hcol]; exact hv.increasing i j hij (by omega)
  · intro k hk
    rw [hcoeff k (by omega)]
    apply Nat.pos_of_ne_zero
    intro h
    have hdvd := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
    · have := hv.coeff_pos k (by omega); have := hv.coeff_lt k (by omega)
      exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact absurd (Nat.le_of_dvd hpos' h1) (by omega)
  · intro k hk; rw [hcoeff k (by omega)]; exact Nat.mod_lt _ hp.pos
  · rw [hcoeff 0 hpos, hone]
  · simp only [rowVec, prefixVec, hsize, Finset.smul_sum, Finsupp.smul_single, hcol]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcoeff k (Finset.mem_range.mp hk), ZMod.natCast_mod, Nat.cast_mul, smul_eq_mul, mul_comm]

set_option linter.deprecated.syntax false in
theorem step_input (s : State) (hphase : s.phase = .input) (hinv : Inv s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜Inv st⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  have hinv' := hinv
  simp only [Inv, hphase] at hinv'
  obtain ⟨hres, hall, hcore, hdsize, hdzero⟩ := hinv'
  have hres' : s.result = none := by apply hres; simp
  have e : (if s.reducers.size ≤ s.input then s.targets[s.input - s.reducers.size]!
      else s.reducers[s.input]!) = rowOf s := by
    simp only [rowOf, inputRow]; split_ifs <;> first | rfl | omega
  clear hinv hres
  unfold step work install zeroRow completeRow isTarget takeDense
  mvcgen
  all_goals (have hh := (‹_ = s›).symm; subst hh)
  all_goals simp_all +zetaDelta
  · refine ⟨fun _ => rfl, hall, hcore, ?_⟩
    have := hcore.input_le
    simp only [total]; omega
  · simp only [liftPre]
    split
    · rename_i r stats hr
      have hin : s.input < s.reducers.size + s.targets.size := by assumption
      have hv : RowValid s.field s.columns (rowOf s) := hall s.input hin
      mvcgen
      all_goals simp_all +zetaDelta
      · -- zero row
        have hz : (rowOf s).size = 0 := by assumption
        have hz' : rowVec s.field (rowOf s) = 0 := by simp [rowVec, prefixVec, hz]
        simp only [Inv]
        refine ⟨fun _ => trivial, hall, ?_, hdsize, hdzero⟩
        exact core_zero hcore hin (by rw [hz']; exact zero_mem _) (fun _ h => by simp only [rowOf] at hz; omega) _
      · -- reducer installed directly
        have hpos : 0 < (rowOf s).size := Nat.pos_of_ne_zero (by assumption)
        have hcond : s.input < s.reducers.size ∧
            Packed.read Width.u32 s.slots (Packed.read Width.u32 (rowOf s).columns 0).toNat = 0 :=
          by assumption
        simp only [liftPre]
        split
        · rename_i inv stats2 hrun
          obtain ⟨hone, hinvlt⟩ := inverse_spec s.field s.limits _ (hv.coeff_pos 0 hpos)
            (hv.coeff_lt 0 hpos) _ _ inv hrun
          mvcgen
          simp only [liftPre]
          split
          · rename_i out stats3 hrun2
            obtain ⟨hcols, hsz, hcoeff⟩ := scaleSparse_spec s.field s.limits s.columns _ inv hv hinvlt
              _ _ out hrun2
            obtain ⟨hipos, hov, hom, hol, hovec⟩ :=
              scaled s.field s.columns (rowOf s) out hv hpos inv hone hinvlt hcols hsz hcoeff
            have hslot0 : slot s.slots (lead (rowOf s)) = 0 := by
              have h := congrArg UInt64.toNat hcond.2
              rw [MatrixBytes.packed_read] at h
              simpa [slot, lead, column, Width.bytes, Nat.mul_comm] using h
            have hc := core_install hcore hin out (lead (rowOf s)) inv (s.sugars[s.input]?.getD 0)
              (rowVec s.field (rowOf s)) (fun h => absurd h.2 (by omega)) hov hom hol
              (hv.column_lt 0 hpos) hslot0 (by rw [sub_self]; exact zero_mem _) hipos hinvlt hovec
              (fun h => absurd h (by omega)) (fun _ _ => Or.inr rfl)
            have hslotEq : (s.pivots.size + 1).toUInt64 = UInt64.ofNat s.pivots.size + 1 := by
              rw [Nat.toUInt64_eq, UInt64.ofNat_add]; rfl
            rw [hslotEq] at hc
            mvcgen
            all_goals simp +zetaDelta only [Inv]
            · exfalso
              obtain ⟨-, h⟩ := ‹_ = true ∧ s.reducers.size ≤ s.input›
              omega
            · exact ⟨fun _ => trivial, hall, hc, hdsize, hdzero⟩
          · trivial
        · trivial
      · -- scan
        have hpos : 0 < (rowOf s).size := Nat.pos_of_ne_zero (by assumption)
        simp only [liftPre]
        split
        · rename_i u stats2 hrun
          have hne : s.input < s.reducers.size →
              ¬Packed.read Width.u32 s.slots (Packed.read Width.u32 (rowOf s).columns 0).toNat = 0 :=
            by assumption
          mvcgen
          rename_i tt
          simp only [tt, Inv]
          refine ⟨fun _ => trivial, hall, hcore, hin, hpos, ?_, ?_⟩
          · intro h hz
            apply hne h
            apply UInt64.toNat_inj.mp
            rw [MatrixBytes.packed_read]
            simpa [slot, lead, column, Width.bytes, Nat.mul_comm] using hz
          · exact scatter_scan s.field s.columns s.slots s.nativePivots _ (rowOf s) hv hpos s.dense
              hdsize hdzero _
        · trivial
    · trivial

end HexGroebnerTheory.Refines.Elimination
