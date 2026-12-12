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

/-! Preservation of the semantic invariant by the scan phase. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Hex.Groebner.MatrixState Rows Step Std.Do

/-- The gather state entered after a nonzero scan result. -/
private theorem gather_inv (s : State) (hres : s.result = none) (hvalid : AllValid s)
    (hcore : CoreOf s) (hscan : ScanPhase s) (O : Native.Scan.State)
    (hO : ScanInv s.field s.columns s.slots s.nativePivots (pivotSpan s) (rowVec s.field (rowOf s)) O)
    (hpd : O.pending = 0) (hdn : s.columns ≤ O.column ∨ O.last < O.column) (hl : O.leading ≠ 0)
    (inv : UInt64)
    (hinv : if s.independent = true ∧ s.reducers.size ≤ s.input then inv = 1
      else cell s.field O.dense (O.leading - 1) * inv.toNat % s.field.modulus.toNat = 1 ∧
        inv.toNat < s.field.modulus.toNat)
    (sugar quanta : Nat) (stats : MatrixStats) :
    Inv { s with
      phase := .gather
      leading := O.leading - 1
      inverse := inv
      quanta := quanta
      sugar := sugar
      stats := stats
      scan := { O with dense := ∅ }
      gather := ⟨O.dense, ∅, ∅, O.leading - 1⟩ } := by
  obtain ⟨hD, hred, -, hlz⟩ := scan_done _ _ _ _ _ _ _ hO hpd hdn
  obtain ⟨hle, hslot, hne, hbefore⟩ := hlz hl
  have hlast := hO.last_lt
  refine ⟨fun _ => hres, hvalid, hcore, hscan.1, hscan.2.1, hscan.2.2.1,
    fun j => cell s.field O.dense j, fun j hj => hO.canonical j hj, hD, hred, hbefore, hne, hslot,
    hle, hlast, hO.beyond, hinv, ?_⟩
  exact {
    size := hO.size
    start_le := le_rfl
    cursor_le := by dsimp only; omega
    cells := fun j _ => by
      show cell _ O.dense j = if j < O.leading - 1 then 0 else cell _ O.dense j
      split
      · exact hbefore j ‹_›
      · rfl
    columns_size := by simp [outRow, SparseRow.size]
    coefficients_size := by simp [outRow, SparseRow.size]
    column_mem := fun k hk => absurd hk (by simp [outRow, SparseRow.size])
    increasing := fun _ _ _ hj => absurd hj (by simp [outRow, SparseRow.size])
    coeff_pos := fun k hk => absurd hk (by simp [outRow, SparseRow.size])
    coeff_lt := fun k hk => absurd hk (by simp [outRow, SparseRow.size])
    vec := by simp [outRow, rowVec, prefixVec, SparseRow.size] }

set_option linter.deprecated.syntax false in
theorem step_scan (s : State) (hphase : s.phase = .scan) (hinv : Inv s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜Inv st⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  have hres : s.result = none := hinv.1 (by rw [hphase]; exact Phase.noConfusion)
  simp only [Inv, hphase] at hinv
  obtain ⟨_, hvalid, hcore, hscan⟩ := hinv
  have hsz : s.scan.dense.size = s.columns * s.field.width.bytes := hscan.2.2.2.size
  have hout := scanRows_spec s.field s.columns s.slots s.nativePivots s.densePivots false s.scan
    (s.limits.work - s.stats.work) hsz
  have hS : ∀ i < s.nativePivots.size, rowVec s.field (nativeRow s.nativePivots[i]!) ∈ pivotSpan s := by
    intro i hi
    have hi' : i < s.pivots.size := hcore.native_size ▸ hi
    rw [hcore.native i hi']
    exact Submodule.subset_span ⟨i, ⟨Nat.zero_le _, hi'⟩, rfl⟩
  have hsi := fun h => scan_inv s.field s.columns s.slots s.nativePivots (pivotSpan s)
    (rowVec s.field (rowOf s)) s.scan (s.limits.work - s.stats.work) hcore.table hS hscan.2.2.2 h
  have hread : ∀ (d : ByteArray) (k : Nat),
      (Packed.read s.field.width d k).toNat = cell s.field d k := fun d k => by
    rw [MatrixBytes.packed_read, cell, Nat.mul_comm]
  generalize Native.Scan.portable s.field.modulus s.slots s.nativePivots s.scan 4096
    (s.limits.work - s.stats.work) 0 false = P at hout hsi
  unfold step work zeroRow completeRow isTarget takeScan
  mvcgen
  all_goals subst_vars
  all_goals try (simp only [hphase, reduceCtorEq] at *; done)
  simp only [liftPre]
  split
  · rename_i r stats hr
    mvcgen
    all_goals simp +zetaDelta only [Inv, ScanPhase, GatherPhase, CoreOf, AllValid, total, rowOf,
        pivotSpan, bne_iff_ne, beq_iff_eq, Bool.and_eq_true, not_and, ne_eq,
        Decidable.not_not] at *
    · rename_i _ _ _ _ _ h1 hl0
      have h := hsi (Or.inr h1)
      obtain ⟨hD, -, hz, -⟩ := scan_done _ _ _ _ _ _ _ h.1 (h.2 h1).1 (h.2 h1).2
      have hzero := hz hl0
      rw [denseVec_eq_zero _ _ _ hzero, zero_sub] at hD
      refine ⟨fun _ => hres, hvalid, ?_, h.1.size, hzero⟩
      simp only [decide_eq_true_eq, ge_iff_le]
      exact core_zero hcore hscan.1 (by simpa using neg_mem hD)
        (fun hi _ => hscan.2.2.1 hi) _
    · rename_i _ _ _ _ _ h1 hl0 hind
      have h := hsi (Or.inr h1)
      simp only [liftPre]
      split
      · mvcgen
        refine gather_inv _ hres hvalid hcore hscan _ h.1 (h.2 h1).1 (h.2 h1).2 hl0 1 ?_ _ _ _
        simp only [decide_eq_true_eq, ge_iff_le] at hind
        simp [hind]
      · trivial
    · rename_i _ _ _ _ _ h1 hl0 hind
      have h := hsi (Or.inr h1)
      obtain ⟨-, -, -, hlz⟩ := scan_done _ _ _ _ _ _ _ h.1 (h.2 h1).1 (h.2 h1).2
      obtain ⟨hle, -, hne, -⟩ := hlz hl0
      have hcell := h.1.canonical _ (lt_of_le_of_lt hle h.1.last_lt)
      simp only [liftPre]
      split
      · rename_i inv _ hinvr
        have hspec := inverse_spec _ _ _ (by rw [hread]; omega) (by rw [hread]; exact hcell) _ _ _
          hinvr
        rw [hread] at hspec
        mvcgen
        simp only [liftPre]
        split
        · mvcgen
          refine gather_inv _ hres hvalid hcore hscan _ h.1 (h.2 h1).1 (h.2 h1).2 hl0 inv ?_ _ _ _
          simp only [decide_eq_true_eq, ge_iff_le] at hind
          split
          · exact absurd ‹_ ∧ _›.2 (hind ‹_ ∧ _›.1)
          · exact hspec
        · trivial
      · trivial
    · rename_i _ _ _ h01 _ h1
      simp only [hphase]
      exact ⟨fun _ => hres, hvalid, hcore, hscan.1, hscan.2.1, hscan.2.2.1, (hsi (Or.inl (Decidable.byContradiction fun h =>
        h1 (h01 h)))).1⟩
  · trivial

end HexGroebnerTheory.Refines.Elimination
