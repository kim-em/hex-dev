/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixRows
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Semantics of the native gather kernel.

`gather_inv` shows that one bounded call of `Native.Gather.portable` that
completes or suspends preserves `GatherInv`: the output row holds exactly
the scaled nonzero accumulator values passed so far, in increasing column
order, and their cells are cleared. On completion the cursor has reached
`stop`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Rows
open Hex.Groebner

private theorem width_pos (field : PrimeField) : 0 < field.width.bytes := by
  cases field.width <;> decide

/-- Every canonical residue fits the field's scalar width. -/
theorem modulus_le_width (field : PrimeField) : field.modulus.toNat ≤ 256 ^ field.width.bytes := by
  have hb := field.bound
  unfold PrimeField.width
  split
  · rename_i h
    simp only [Width.bytes, pow_one]
    exact UInt64.le_iff_toNat_le.mp h
  · split
    · rename_i _ h
      simp only [Width.bytes]
      exact UInt64.le_iff_toNat_le.mp h
    · simp only [Width.bytes]
      omega

private theorem prime (field : PrimeField) : Nat.Prime field.modulus.toNat :=
  Nat.prime_def.mpr field.prime

/-- Aligned cells of distinct columns occupy disjoint byte ranges. -/
private theorem aligned_disjoint (w i j : Nat) (h : i ≠ j) : w * i + w ≤ w * j ∨ w * j + w ≤ w * i := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left
    calc w * i + w = w * (i + 1) := by ring
      _ ≤ w * j := Nat.mul_le_mul_left _ h
  · right
    calc w * j + w = w * (j + 1) := by ring
      _ ≤ w * i := Nat.mul_le_mul_left _ h

private theorem prefixVec_congr (field : PrimeField) (r r' : SparseRow) (n : Nat)
    (h : ∀ k < n, column r k = column r' k ∧ coeff field r k = coeff field r' k) :
    prefixVec field r n = prefixVec field r' n := by
  simp only [prefixVec]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(h k (Finset.mem_range.mp hk)).1, (h k (Finset.mem_range.mp hk)).2]

private theorem outRow_size (g : Native.Gather.State) : (outRow g).size = g.columns.size / 4 := rfl

/-- Skipping a zero cell preserves the invariant. -/
private theorem skip_inv (field : PrimeField) (columns : Nat) (d : Nat → Nat) (start factor : Nat)
    (g : Native.Gather.State) (hinv : GatherInv field columns d start factor g)
    (hlt : g.cursor < columns) (hzero : cell field g.dense g.cursor = 0) :
    GatherInv field columns d start factor { g with cursor := g.cursor + 1 } := by
  have hdz : d g.cursor = 0 := by
    have := hinv.cells g.cursor hlt
    simp only [Nat.lt_irrefl, ite_false] at this
    omega
  refine ⟨hinv.size, by have := hinv.start_le; simp; omega, by simp; omega, ?_,
    hinv.columns_size, hinv.coefficients_size, ?_, hinv.increasing, hinv.coeff_pos, hinv.coeff_lt, ?_⟩
  · intro j hj
    have := hinv.cells j hj
    simp only
    by_cases hjc : j = g.cursor
    · subst hjc; simp [hzero]
    · by_cases hjl : j < g.cursor
      · simp [hjl] at this; simp [this, show j < g.cursor + 1 by omega]
      · simp [hjl] at this; simp [this, show ¬ j < g.cursor + 1 by omega]
  · intro k hk
    have := hinv.column_mem k hk
    show start ≤ column (outRow g) k ∧ column (outRow g) k < g.cursor + 1
    omega
  · change rowVec field (outRow g) = _
    rw [hinv.vec, Finset.sum_Ico_succ_top hinv.start_le, hdz]
    simp

/-- Appending a nonzero cell preserves the invariant. -/
private theorem push_inv (field : PrimeField) (columns : Nat) (d : Nat → Nat) (start : Nat)
    (factor : Nat) (g : Native.Gather.State) (hinv : GatherInv field columns d start factor g)
    (hlt : g.cursor < columns) (hcols : columns ≤ 4294967295)
    (hfactor : 0 < factor) (hfactor' : factor < field.modulus.toNat)
    (ha : cell field g.dense g.cursor ≠ 0) (ha' : cell field g.dense g.cursor < field.modulus.toNat) :
    GatherInv field columns d start factor
      ⟨Native.write g.dense field.width.bytes (g.cursor * field.width.bytes) 0,
        Native.Gather.push 4 g.columns g.cursor,
        Native.Gather.push field.width.bytes g.coefficients
          (cell field g.dense g.cursor * factor % field.modulus.toNat), g.cursor + 1⟩ := by
  set p := field.modulus.toNat with hp
  set a := cell field g.dense g.cursor with ha_def
  have hda : d g.cursor = a := by
    have := hinv.cells g.cursor hlt
    simp only [Nat.lt_irrefl, ite_false] at this
    omega
  have hsize := hinv.size
  have hcs := hinv.columns_size
  have hks := hinv.coefficients_size
  set n := (outRow g).size with hn
  let g' : Native.Gather.State :=
    ⟨Native.write g.dense field.width.bytes (g.cursor * field.width.bytes) 0,
      Native.Gather.push 4 g.columns g.cursor,
      Native.Gather.push field.width.bytes g.coefficients (a * factor % p), g.cursor + 1⟩
  have hn' : (outRow g').size = n + 1 := by
    simp only [outRow, SparseRow.size, g', MatrixBytes.size_push] at hcs ⊢
    omega
  have hcol (k : Nat) (hk : k < n) : column (outRow g') k = column (outRow g) k := by
    simp only [column, MatrixBytes.packed_read, Width.bytes, outRow, g']
    exact MatrixBytes.read_push_lt _ _ _ _ _ (by simp only [outRow, SparseRow.size] at hcs hn; omega)
  have hcoe (k : Nat) (hk : k < n) : coeff field (outRow g') k = coeff field (outRow g) k := by
    simp only [coeff, MatrixBytes.packed_read, outRow, g']
    exact MatrixBytes.read_push_lt _ _ _ _ _ (by
      rw [hks]
      calc k * field.width.bytes + field.width.bytes = (k + 1) * field.width.bytes := by ring
        _ ≤ n * field.width.bytes := Nat.mul_le_mul_right _ hk)
  have hcolN : column (outRow g') n = g.cursor := by
    simp only [column, MatrixBytes.packed_read, Width.bytes, outRow, g']
    have : n * 4 = g.columns.size := by simp only [outRow, SparseRow.size] at hcs hn; omega
    rw [this, MatrixBytes.read_push_self, Nat.mod_eq_of_lt (by norm_num; omega)]
  have hvalue_lt : a * factor % p < p := Nat.mod_lt _ (by have := (prime field).two_le; omega)
  have hcoeN : coeff field (outRow g') n = a * factor % p := by
    simp only [coeff, MatrixBytes.packed_read, outRow, g']
    have : n * field.width.bytes = g.coefficients.size := by rw [hks]
    rw [this, MatrixBytes.read_push_self, Nat.mod_eq_of_lt (lt_of_lt_of_le hvalue_lt (modulus_le_width field))]
  have hvalue_pos : 0 < a * factor % p := by
    apply Nat.pos_of_ne_zero
    intro h
    have hdvd := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.Prime.dvd_mul (prime field)).mp hdvd with h | h
    · exact ha (Nat.eq_zero_of_dvd_of_lt h ha')
    · exact absurd (Nat.eq_zero_of_dvd_of_lt h hfactor') (by omega)
  show GatherInv field columns d start factor g'
  refine ⟨by simp [g', Native.size_write, hsize], by have := hinv.start_le; simp [g']; omega,
    by simp [g']; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [cell, g']
    by_cases hjc : j = g.cursor
    · subst hjc
      rw [Nat.mul_comm field.width.bytes g.cursor, MatrixBytes.read_write_self _ _ _ _ (by
        rw [hsize]
        calc g.cursor * field.width.bytes + field.width.bytes
            = (g.cursor + 1) * field.width.bytes := by ring
          _ ≤ columns * field.width.bytes := Nat.mul_le_mul_right _ hj)]
      simp
    · rw [MatrixBytes.read_write_disjoint _ _ _ _ _ _ (by
        rw [Nat.mul_comm g.cursor field.width.bytes]
        exact aligned_disjoint field.width.bytes j g.cursor hjc)]
      have := hinv.cells j hj
      simp only [cell] at this
      rw [this]
      by_cases hjl : j < g.cursor
      · simp [hjl, show j < g.cursor + 1 by omega]
      · simp [hjl, show ¬ j < g.cursor + 1 by omega]
  · rw [hn']; simp only [g', MatrixBytes.size_push]; rw [hcs]; ring
  · rw [hn']; simp only [g', MatrixBytes.size_push]; rw [hks]; ring
  · intro k hk
    rw [hn'] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [hcol k hk]; have := hinv.column_mem k hk; simp only [g']; omega
    · subst hk; rw [hcolN]; exact ⟨hinv.start_le, by simp [g']⟩
  · intro i j hij hj
    rw [hn'] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [hcol i (by omega), hcol j hj]; exact hinv.increasing i j hij hj
    · subst hj; rw [hcol i hij, hcolN]; exact (hinv.column_mem i hij).2
  · intro k hk
    rw [hn'] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [hcoe k hk]; exact hinv.coeff_pos k hk
    · subst hk; rw [hcoeN]; exact hvalue_pos
  · intro k hk
    rw [hn'] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [hcoe k hk]; exact hinv.coeff_lt k hk
    · subst hk; rw [hcoeN]; exact hvalue_lt
  · simp only [rowVec, hn', prefixVec_succ]
    rw [prefixVec_congr field (outRow g') (outRow g) n (fun k hk => ⟨hcol k hk, hcoe k hk⟩)]
    change rowVec field (outRow g) + _ = _
    rw [hinv.vec, hcolN, hcoeN, show g'.cursor = g.cursor + 1 from rfl,
      Finset.sum_Ico_succ_top hinv.start_le, hda]

private theorem read_cell (field : PrimeField) (data : ByteArray) (c : Nat) :
    Native.read data field.width.bytes (c * field.width.bytes) = cell field data c := by
  rw [cell, Nat.mul_comm]

set_option maxHeartbeats 4000000 in
set_option linter.deprecated.syntax false in
open Std.Do in
private theorem gather_spec (field : PrimeField) (columns : Nat) (d : Nat → Nat) (start : Nat)
    (g : Native.Gather.State) (stop entries bytes work : Nat) (factor : UInt64)
    (hfactor : 0 < factor.toNat) (hfactor' : factor.toNat < field.modulus.toNat)
    (hinv : GatherInv field columns d start factor.toNat g) :
    Std.Do.Triple (m := Id)
      (Native.Gather.portable field.modulus g stop 4096 entries bytes work factor) ⌜True⌝
      (PostCond.noThrow fun out => ⌜(out.status = 0 ∨ out.status = 1) →
        GatherInv field columns d start factor.toNat out.state ∧
          (out.status = 1 → stop ≤ out.state.cursor)⌝) := by
  have hdiv : g.dense.size / field.width.bytes = columns := by
    rw [hinv.size, Nat.mul_div_cancel _ (width_pos field)]
  unfold Native.Gather.portable
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun out _ => ⌜(out.status = 0 ∨ out.status = 1) →
        GatherInv field columns d start factor.toNat out.state ∧
          (out.status = 1 → stop ≤ out.state.cursor)⌝)
      (onContinue := fun _ out => ⌜out.status = 0 ∧
        GatherInv field columns d start factor.toNat out.state⌝)
  all_goals simp only [native_width, read_cell, hdiv] at *
  all_goals simp_all
  case vc9 =>
    rename_i hcur _ _ _ _ hb hguard ha' ha _ _
    simp only [and_assoc] at hguard
    obtain ⟨-, -, -, -, hc, -, hs, -, -⟩ := hguard
    exact push_inv field columns d start _ _ hb.2.2 (by omega) hc hfactor hfactor' ha ha'
  case vc10 =>
    rename_i hcur _ _ _ hb hguard ha' ha _ _
    simp only [and_assoc] at hguard
    obtain ⟨-, -, hp, -, hc, -, hs, -, -⟩ := hguard
    simpa using push_inv field columns d start 1 _ hb.2.2 (by omega) hc (by omega) hp ha ha'
  case vc11 =>
    rename_i hcur hb hguard _ hz
    simp only [and_assoc] at hguard
    obtain ⟨-, -, -, -, -, -, hs, -, -⟩ := hguard
    exact skip_inv field columns d start _ _ hb.2.2 (by omega) hz

/-- One bounded gather call that completes or suspends preserves the gather
invariant; on completion the cursor has reached `stop`. -/
theorem gather_inv (field : PrimeField) (columns : Nat) (d : Nat → Nat) (start : Nat)
    (g : Native.Gather.State) (stop entries bytes work : Nat) (factor : UInt64)
    (hfactor : 0 < factor.toNat) (hfactor' : factor.toNat < field.modulus.toNat)
    (hinv : GatherInv field columns d start factor.toNat g)
    (hstatus : (Native.Gather.portable field.modulus g stop 4096 entries bytes work factor).status = 0 ∨
      (Native.Gather.portable field.modulus g stop 4096 entries bytes work factor).status = 1) :
    GatherInv field columns d start factor.toNat
        (Native.Gather.portable field.modulus g stop 4096 entries bytes work factor).state ∧
      ((Native.Gather.portable field.modulus g stop 4096 entries bytes work factor).status = 1 →
        stop ≤ (Native.Gather.portable field.modulus g stop 4096 entries bytes work factor).state.cursor) :=
  (gather_spec field columns d start g stop entries bytes work factor hfactor hfactor' hinv) True.intro hstatus

/-- info: 'HexGroebnerTheory.Refines.Rows.gather_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gather_inv

end HexGroebnerTheory.Refines.Rows
