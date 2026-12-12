/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.EliminationKernel
public import HexGroebner.EliminationKernel
public import HexGroebner.EliminationDispatchProof
import all HexGroebner.Elimination
public import HexGroebner.ScanProof
public import HexGroebner.EliminationScanProof
public import HexGroebnerTheory.Refines.Independence.Kernel

@[expose] public section

/-! Successful untraced eliminations do not depend on the allowances.

The numeric fields of `MatrixLimits` only gate an elimination: they decide
whether it fails, never what it returns. Dense pivot preparation (enabled by
`densePivots`) charges work and bytes but its dense row is never stored, the
native scan and gather kernels use their allowances only to stop
(`scan_same`, `gather_same`), and the optional bulk providers and bounded
continuation return the reference result (`Elimination.run_spec`). Hence two
successful runs with arbitrary `MatrixLimits`, including its flags, and the same
`native` and `independent` arguments return the same echelon form and
remainders; only the counters may differ.

`run_same` covers both the native route (`native := true`) and the scalar
route (`native := false`) of `Elimination.run` without provenance;
`reference_same`, `eliminateWith_same` and `reduceRowsWith_same` restate it for
the reference and the public entry points. -/

namespace HexGroebnerTheory.Refines.Independence

open Hex.Groebner

private theorem scan_trace (modulus : UInt64) (slots : ByteArray) (pivots : Array Native.Scan.Pivot)
    (initial : Native.Scan.State) (quantum work trace : Nat) :
    Native.Scan.portable modulus slots pivots initial quantum work trace false =
      Native.Scan.portable modulus slots pivots initial quantum work 0 false := rfl

private theorem record_untraced (limits : MatrixLimits) (trace : Array RowOp) (op : RowOp) :
    record limits false trace op = pure (trace, none) := rfl

private theorem nativeScan_same (field : PrimeField) (L₁ L₂ : MatrixLimits) (columns : Nat)
    (slots : ByteArray) (pivots : Array Pivot) (nativePivots : Array Native.Scan.Pivot)
    (first : Nat) (scan : Scan) :
    Same (nativeScan field L₁ columns slots pivots nativePivots first scan false)
      (nativeScan field L₂ columns slots pivots nativePivots first scan false) := by
  unfold nativeScan
  simp only [Native.Scan.transition, Native.Scan.untraced_events, record_untraced]
  refine Same.bind (Same.forIn_range _ _ fun a b => ?_) fun o => ?_
  · refine Same.get_bind fun s₁ s₂ => ?_
    simp only [Bool.false_eq_true, ite_false, Bool.false_and]
    rw [scan_trace _ _ _ _ _ (L₁.work - s₁.work), scan_trace _ _ _ _ _ (L₂.work - s₂.work)]
    generalize hr₁ : Native.Scan.portable field.modulus slots nativePivots b.2.1 4096
      (L₁.work - s₁.work) 0 false = r₁
    generalize hr₂ : Native.Scan.portable field.modulus slots nativePivots b.2.1 4096
      (L₂.work - s₂.work) 0 false = r₂
    have e₁ : r₁.events = #[] := hr₁ ▸ Native.Scan.untraced_events _ _ _ _ _ _ _
    have e₂ : r₂.events = #[] := hr₂ ▸ Native.Scan.untraced_events _ _ _ _ _ _ _
    have t₁ : r₁.status ≠ 3 := hr₁ ▸ (Native.Scan.untraced_status _ _ _ _ _ _ 0).1
    have t₂ : r₂.status ≠ 3 := hr₂ ▸ (Native.Scan.untraced_status _ _ _ _ _ _ 0).1
    by_cases w₁ : r₁.status = 2
    · refine Same.of_fails _ ?_
      fails_walk
    by_cases w₂ : r₂.status = 2
    · refine Same.of_fails_right _ ?_
      fails_walk
    obtain rfl : r₁ = r₂ := by
      rw [← hr₁, ← hr₂]
      apply scan_same
      · rw [hr₁]; exact fun h => h.elim w₁ t₁
      · rw [hr₂]; exact fun h => h.elim w₂ t₂
    same_walk
  · same_walk

private theorem nativeGather_same (field : PrimeField) (L₁ L₂ : MatrixLimits) (dense : ByteArray)
    (column last : Nat) (factor : UInt64) :
    Same (nativeGather field L₁ dense column last factor)
      (nativeGather field L₂ dense column last factor) := by
  unfold nativeGather
  simp only [Native.Gather.gather]
  refine Same.bind (Same.forIn_range _ _ fun a b => ?_) fun o => ?_
  · refine Same.get_bind fun s₁ s₂ => ?_
    obtain ⟨r₁, hr₁⟩ : ∃ r, Native.Gather.portable field.modulus b.2 (last + 1) 4096
      (L₁.outputEntries - s₁.outputEntries) (L₁.packedBytes - s₁.packedBytes) (L₁.work - s₁.work)
      factor = r := ⟨_, rfl⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r, Native.Gather.portable field.modulus b.2 (last + 1) 4096
      (L₂.outputEntries - s₂.outputEntries) (L₂.packedBytes - s₂.packedBytes) (L₂.work - s₂.work)
      factor = r := ⟨_, rfl⟩
    simp only [hr₁, hr₂]
    by_cases w₁ : r₁.status = 2 ∨ r₁.status = 3 ∨ r₁.status = 4
    · refine Same.of_fails _ ?_
      rcases w₁ with w₁ | w₁ | w₁ <;> fails_walk
    by_cases w₂ : r₂.status = 2 ∨ r₂.status = 3 ∨ r₂.status = 4
    · refine Same.of_fails_right _ ?_
      rcases w₂ with w₂ | w₂ | w₂ <;> fails_walk
    obtain rfl : r₁ = r₂ := by
      rw [← hr₁, ← hr₂]
      apply gather_same
      · rw [hr₁]; exact w₁
      · rw [hr₂]; exact w₂
    same_walk
  · same_walk

theorem inverse_same (field : PrimeField) (ctx : BarrettCtx field.modulus) (L₁ L₂ : MatrixLimits)
    (a : UInt64) : Same (Matrix.inverse field ctx L₁ a) (Matrix.inverse field ctx L₂ a) := by
  unfold Matrix.inverse Matrix.inverseWith
  same_walk

theorem scaleSparse_same (field : PrimeField) (ctx : BarrettCtx field.modulus)
    (L₁ L₂ : MatrixLimits) (row : SparseRow) (inverse : UInt64) :
    Same (Matrix.scaleSparse field ctx L₁ row inverse) (Matrix.scaleSparse field ctx L₂ row inverse) := by
  unfold Matrix.scaleSparse
  same_walk

private theorem eliminate_same (field : PrimeField) (L₁ L₂ : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool) :
    Same (eliminate field L₁ columns reducers targets false sugars native independent)
      (eliminate field L₂ columns reducers targets false sugars native independent) := by
  unfold eliminate
  simp only [record_untraced]
  repeat' (first
    | with_reducible exact nativeScan_same _ _ _ _ _ _ _ _ _
    | with_reducible exact nativeGather_same _ _ _ _ _ _ _
    | with_reducible exact inverse_same _ _ _ _ _
    | with_reducible exact scaleSparse_same _ _ _ _ _ _
    | with_reducible exact Same.unit _ _
    | with_reducible exact Same.throw_left _ _
    | with_reducible exact Same.throw_right _ _
    | with_reducible exact Same.throw_bind_left _ _ _
    | with_reducible exact Same.throw_bind_right _ _ _
    | with_reducible exact Same.pure _
    | (with_reducible refine Same.ite_same ?_ ?_) <;> intro _
    | (with_reducible refine Same.ite ?_ ?_ ?_ ?_) <;> intro _ _
    | with_reducible refine Same.get_bind fun _ _ => ?_
    | with_reducible refine Same.bind ?_ fun _ => ?_
    | with_reducible refine Same.forIn_range _ _ fun _ _ => ?_
    | with_reducible refine Same.forIn_list _ _ fun _ _ => ?_
    | with_reducible refine Same.forIn_array _ _ fun _ _ => ?_
    | split)

/-- Two successful reference eliminations of the same matrix return the same
echelon form and remainders, whatever their numeric allowances and flags. -/
theorem reference_same (field : PrimeField) (L₁ L₂ : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    {r₁ r₂ : Echelon × Array RemainderRow}
    (h₁ : (Elimination.reference field L₁ columns reducers targets sugars independent).result = .ok r₁)
    (h₂ : (Elimination.reference field L₂ columns reducers targets sugars independent).result = .ok r₂) :
    r₁ = r₂ :=
  eliminate_same field L₁ L₂ columns reducers targets sugars true independent {} {} r₁ r₂ h₁ h₂

/-- Two successful untraced elimination runs of the same matrix and route
(`native`) return the same echelon form and remainders: rows, pivot columns,
multipliers, sugars and reducer rank agree. Only the counters may differ. -/
theorem run_same (field : PrimeField) (L₁ L₂ : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    {r₁ r₂ : Echelon × Array RemainderRow}
    (h₁ : (Elimination.run field L₁ columns reducers targets false sugars native independent).result =
      .ok r₁)
    (h₂ : (Elimination.run field L₂ columns reducers targets false sugars native independent).result =
      .ok r₂) :
    r₁ = r₂ := by
  cases native with
  | true =>
    rw [Elimination.run_spec] at h₁ h₂
    exact reference_same field L₁ L₂ columns reducers targets sugars independent h₁ h₂
  | false =>
    exact eliminate_same field L₁ L₂ columns reducers targets sugars false independent {} {} r₁ r₂ h₁ h₂

/-- Two successful untraced `eliminateWith` calls on the same matrix and route
return the same echelon form. -/
theorem eliminateWith_same (field : PrimeField) (L₁ L₂ : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native : Bool) {e₁ e₂ : Echelon}
    (h₁ : (eliminateWith field L₁ columns reducers targets false sugars native).result = .ok e₁)
    (h₂ : (eliminateWith field L₂ columns reducers targets false sugars native).result = .ok e₂) :
    e₁ = e₂ := by
  simp only [eliminateWith] at h₁ h₂
  cases hr₁ : (Elimination.run field L₁ columns reducers targets false sugars native false).result <;>
    cases hr₂ : (Elimination.run field L₂ columns reducers targets false sugars native false).result <;>
    simp_all only [Except.map, reduceCtorEq, Except.ok.injEq]
  rename_i a₁ a₂
  rw [← h₁, ← h₂, run_same field L₁ L₂ columns reducers targets sugars native false hr₁ hr₂]

/-- Two successful untraced `reduceRowsWith` calls on the same matrix and route
return the same remainders. -/
theorem reduceRowsWith_same (field : PrimeField) (L₁ L₂ : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native : Bool) {e₁ e₂ : Remainders}
    (h₁ : (reduceRowsWith field L₁ columns reducers targets false sugars native).result = .ok e₁)
    (h₂ : (reduceRowsWith field L₂ columns reducers targets false sugars native).result = .ok e₂) :
    e₁ = e₂ := by
  simp only [reduceRowsWith] at h₁ h₂
  cases hr₁ : (Elimination.run field L₁ columns reducers targets false sugars native true).result <;>
    cases hr₂ : (Elimination.run field L₂ columns reducers targets false sugars native true).result <;>
    simp_all only [Except.map, reduceCtorEq, Except.ok.injEq]
  rename_i a₁ a₂
  rw [← h₁, ← h₂, run_same field L₁ L₂ columns reducers targets sugars native true hr₁ hr₂]

/-- info: 'HexGroebnerTheory.Refines.Independence.run_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_same

/-- info: 'HexGroebnerTheory.Refines.Independence.eliminateWith_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eliminateWith_same

/-- info: 'HexGroebnerTheory.Refines.Independence.reduceRowsWith_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduceRowsWith_same

end HexGroebnerTheory.Refines.Independence
