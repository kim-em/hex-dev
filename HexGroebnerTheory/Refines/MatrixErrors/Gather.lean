/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixGather
import all HexGroebnerTheory.Refines.MatrixGather
public import HexGroebnerTheory.Refines.MatrixErrors.Scan
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

noncomputable section

namespace HexGroebnerTheory.Refines.MatrixErrors
open Hex.Groebner Rows

/-- The gathered row has at most one entry per passed column. -/
theorem out_size {field : PrimeField} {columns : Nat} {d : Nat → Nat} {start factor : Nat}
    {g : Native.Gather.State} (hinv : GatherInv field columns d start factor g) :
    (outRow g).size + start ≤ g.cursor := by
  by_cases h0 : (outRow g).size = 0
  · have := hinv.start_le; omega
  have hk : ∀ k < (outRow g).size, start + k ≤ column (outRow g) k := by
    intro k hk
    induction k with
    | zero => have := (hinv.column_mem 0 hk).1; omega
    | succ k ih =>
      have := hinv.increasing k (k + 1) (by omega) hk
      have := ih (by omega)
      omega
  have := hk _ (show (outRow g).size - 1 < (outRow g).size by omega)
  have := (hinv.column_mem _ (show (outRow g).size - 1 < (outRow g).size by omega)).2
  omega

theorem gather_cell {field : PrimeField} {columns : Nat} {d : Nat → Nat} {start factor : Nat}
    {g : Native.Gather.State} (hinv : GatherInv field columns d start factor g)
    (hd : ∀ j < columns, d j < field.modulus.toNat) (hc : g.cursor < columns) :
    cell field g.dense g.cursor < field.modulus.toNat := by
  rw [hinv.cells _ hc]
  simp only [Nat.lt_irrefl, ite_false]
  exact hd _ hc

theorem gather_last {field : PrimeField} {columns : Nat} {d : Nat → Nat} {start factor : Nat}
    {g : Native.Gather.State} (hinv : GatherInv field columns d start factor g)
    (h : (decide (g.columns.size > 0) &&
      decide (Native.read g.columns 4 (g.columns.size - 4) ≥ g.cursor)) = true) : False := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := hinv.columns_size
  have hpos : 0 < (outRow g).size := by
    simp only [outRow, SparseRow.size] at hc ⊢; omega
  have hm := (hinv.column_mem _ (show (outRow g).size - 1 < (outRow g).size by omega)).2
  have hr := MatrixBytes.packed_read .u32 (outRow g).columns ((outRow g).size - 1)
  simp only [column] at hm
  rw [hr] at hm
  simp only [outRow, Width.bytes] at hm hc
  rw [show g.columns.size - 4 = ((outRow g).size - 1) * 4 by simp only [outRow] at hc ⊢; omega] at h
  simp only [outRow] at h
  omega

theorem gather_address {field : PrimeField} {columns : Nat} {d : Nat → Nat} {start factor : Nat}
    {g : Native.Gather.State} (hinv : GatherInv field columns d start factor g) {stop : Nat}
    (hstop : stop ≤ columns) (hlt : ¬g.cursor ≥ stop)
    (hsize : columns * (field.width.bytes + 4) < USize.size)
    (h : (decide (g.columns.size + 4 ≥ USize.size) ||
      decide (g.coefficients.size + field.width.bytes ≥ USize.size)) = true) : False := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hs := out_size hinv
  have hc := hinv.columns_size
  have hk := hinv.coefficients_size
  have hle : (outRow g).size + 1 ≤ columns := by omega
  have h1 : ((outRow g).size + 1) * field.width.bytes ≤ columns * field.width.bytes :=
    Nat.mul_le_mul_right _ hle
  have h2 : columns * (field.width.bytes + 4) = columns * field.width.bytes + 4 * columns := by ring
  have h3 : ((outRow g).size + 1) * field.width.bytes =
    (outRow g).size * field.width.bytes + field.width.bytes := by ring
  simp only [outRow] at hc hk h1 h3 hle
  omega

set_option maxHeartbeats 4000000 in
set_option linter.deprecated.syntax false in
open Std.Do in
private theorem gather_spec (field : PrimeField) (columns : Nat) (d : Nat → Nat) (start : Nat)
    (g : Native.Gather.State) (stop entries bytes work : Nat) (factor : UInt64)
    (hfactor : 0 < factor.toNat) (hfactor' : factor.toNat < field.modulus.toNat)
    (hinv : GatherInv field columns d start factor.toNat g)
    (hd : ∀ j < columns, d j < field.modulus.toNat)
    (hstop : stop ≤ columns) (hcur : g.cursor ≤ stop)
    (hsize : columns * (field.width.bytes + 4) < USize.size) (hcols : columns ≤ 4294967295) :
    Std.Do.Triple (m := Id)
      (Native.Gather.portable field.modulus g stop 4096 entries bytes work factor) ⌜True⌝
      (PostCond.noThrow fun out => ⌜(out.status = 0 ∨ out.status = 1 ∨ out.status = 2 ∨
          out.status = 3 ∨ out.status = 4) ∧
        (out.status = 0 → out.state.cursor = g.cursor + 4096 ∧ out.state.cursor ≤ stop)⌝) := by
  have hdiv : g.dense.size / field.width.bytes = columns := by
    rw [hinv.size, Nat.mul_div_cancel _ (width_pos field)]
  unfold Native.Gather.portable
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun out _ => ⌜out.status = 1 ∨ out.status = 2 ∨ out.status = 3 ∨
        out.status = 4⌝)
      (onContinue := fun cursor out => ⌜out.status = 0 ∧
        GatherInv field columns d start factor.toNat out.state ∧
        out.state.cursor = g.cursor + cursor.prefix.length ∧ out.state.cursor ≤ stop⌝)
  all_goals simp only [native_width, read_cell, hdiv] at *
  case vc1.isTrue =>
    exfalso
    rename_i h
    have hmod : g.dense.size % field.width.bytes = 0 := by rw [hinv.size]; exact Nat.mul_mod_left _ _
    have hc := hinv.columns_size
    have hk := hinv.coefficients_size
    have hf0 : factor ≠ 0 := fun h => by rw [h] at hfactor; simp at hfactor
    have hp2 := modulus_two field
    have hpb := field.bound
    simp only [outRow, SparseRow.size] at hc hk
    have hc4 : g.columns.size % 4 = 0 := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq, hf0, hc4, hmod,
      ← hk, not_true_eq_false, or_false] at h
    omega
  case vc3.step.isFalse.isTrue =>
    exfalso
    obtain ⟨-, -, hI, -, hle⟩ := (‹_ ∨ _›).resolve_right (by simp)
    have := gather_cell hI hd (by omega)
    omega
  case vc4.step.isFalse.isFalse.isTrue.isTrue =>
    exfalso
    obtain ⟨-, -, hI, -⟩ := (‹_ ∨ _›).resolve_right (by simp)
    exact gather_last hI ‹_›
  case vc7.step.isFalse.isFalse.isTrue.isFalse.isFalse.isFalse.isTrue =>
    exfalso
    obtain ⟨-, -, hI, -⟩ := (‹_ ∨ _›).resolve_right (by simp)
    exact gather_address hI hstop ‹_› hsize ‹_›
  case vc9.step.isFalse.isFalse.isTrue.isFalse.isFalse.isFalse.isFalse.isTrue.isFalse =>
    obtain ⟨-, hst, hI, hcur', hle⟩ := (‹_ ∨ _›).resolve_right (by simp)
    refine Or.inl ⟨trivial, hst, push_inv field columns d start _ _ hI (by omega) hcols hfactor
      hfactor' (by simpa using ‹(_ != 0) = true›) (gather_cell hI hd (by omega)), ?_, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  case vc10.step.isFalse.isFalse.isTrue.isFalse.isFalse.isFalse.isFalse.isFalse =>
    obtain ⟨-, hst, hI, hcur', hle⟩ := (‹_ ∨ _›).resolve_right (by simp)
    have hf1 : factor = 1 := by simpa using ‹¬(factor != 1) = true›
    refine Or.inl ⟨trivial, hst, ?_, ?_, by omega⟩
    · have := push_inv field columns d start 1 _ (by rw [hf1] at hI; simpa using hI) (by omega) hcols
        (by omega) (by have := modulus_two field; omega) (by simpa using ‹(_ != 0) = true›)
        (gather_cell hI hd (by omega))
      rw [hf1]; simpa using this
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  case vc11.step.isFalse.isFalse.isFalse =>
    obtain ⟨-, hst, hI, hcur', hle⟩ := (‹_ ∨ _›).resolve_right (by simp)
    refine Or.inl ⟨trivial, hst, skip_inv field columns d start _ _ hI (by omega)
      (by simpa using ‹¬(_ != 0) = true›), ?_, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  case vc12.isFalse.pre =>
    exact Or.inl ⟨trivial, trivial, hinv, by simp, hcur⟩
  case vc13.isFalse.post.success.h_1 =>
    rename_i r a hra hI' _
    obtain ⟨h, -⟩ | ⟨a', ha', -, hs⟩ := hI'
    · rw [h] at hra; cases hra
    · rw [ha'] at hra
      injection hra with e
      subst e
      refine ⟨Or.inr hs, fun h0 => ?_⟩
      rcases hs with h | h | h | h <;> exact absurd (h0.symm.trans h) (by decide)
  case vc14.isFalse.post.success.h_2 =>
    rcases ‹_ ∨ _› with ⟨-, hst, -, hcur', hle⟩ | ⟨a, ha, -⟩
    · have hlen : ([:4096].toList).length = 4096 := by simp [Std.Legacy.Range.toList]
      rw [hlen] at hcur'
      exact ⟨Or.inl hst, fun _ => ⟨hcur', hle⟩⟩
    · rw [ha] at ‹_ = none›; cases ‹some _ = none›
  all_goals exact Or.inr ⟨_, rfl, trivial, by simp⟩

/-- One bounded gather call that resumes a gather state satisfying `GatherInv`,
with canonical accumulator values and addressable output, never reports a
geometry (status 5) or noncanonical (status 6) failure. Ending its quantum
(status 0) advances the cursor by exactly 4096 columns without passing `stop`. -/
theorem gather_progress (field : PrimeField) (columns : Nat) (d : Nat → Nat) (start : Nat)
    (g : Native.Gather.State) (stop entries bytes work : Nat) (factor : UInt64)
    (hfactor : 0 < factor.toNat) (hfactor' : factor.toNat < field.modulus.toNat)
    (hinv : GatherInv field columns d start factor.toNat g)
    (hd : ∀ j < columns, d j < field.modulus.toNat)
    (hstop : stop ≤ columns) (hcur : g.cursor ≤ stop)
    (hsize : columns * (field.width.bytes + 4) < USize.size) (hcols : columns ≤ 4294967295) :
    let out := Native.Gather.portable field.modulus g stop 4096 entries bytes work factor
    (out.status = 0 ∨ out.status = 1 ∨ out.status = 2 ∨ out.status = 3 ∨ out.status = 4) ∧
      (out.status = 0 → out.state.cursor = g.cursor + 4096 ∧ out.state.cursor ≤ stop) :=
  (gather_spec field columns d start g stop entries bytes work factor hfactor hfactor' hinv hd
    hstop hcur hsize hcols) True.intro

/--
info: 'HexGroebnerTheory.Refines.MatrixErrors.gather_progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gather_progress

end HexGroebnerTheory.Refines.MatrixErrors
