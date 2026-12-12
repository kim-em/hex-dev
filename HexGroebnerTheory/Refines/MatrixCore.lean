/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixSpec
public import HexGroebnerTheory.Refines.MatrixScan
public import HexGroebnerTheory.Refines.MatrixGather
public import HexGroebnerTheory.Refines.MatrixArith
public import HexGroebner.MatrixProof

@[expose] public section

/-! The pivot-table invariant of sparse elimination.

`Core` relates the elimination data after `input` rows to the inputs: the pivot
table seen by the scan kernel, the span of the pivots, the reducer pivots,
target pivots in creation order with their multipliers, and the independent
remainders. It is stated on the data rather than on a continuation state, so
row transitions are statements about explicit updated arrays. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Rows

variable (field : PrimeField)

/-- Input row `i`: reducers first, then targets. -/
def inputRow (reducers targets : Array SparseRow) (i : Nat) : SparseRow :=
  if i < reducers.size then reducers[i]! else targets[i - reducers.size]!

/-- Vectors of the pivots with indices in `[lo, hi)`. -/
def pivotSet (pivots : Array Pivot) (lo hi : Nat) : Set (ℕ →₀ K field) :=
  (fun i => rowVec field pivots[i]!.row) '' Set.Ico lo hi

/-- Vectors of the first `n` inputs that contribute pivots: every reducer, and
targets unless the solve is independent. -/
def inputSet (reducers targets : Array SparseRow) (independent : Bool) (n : Nat) :
    Set (ℕ →₀ K field) :=
  (fun i => rowVec field (inputRow reducers targets i)) ''
    {i | i < n ∧ (i < reducers.size ∨ independent = false)}

/-- The pivot-table invariant after `input` processed rows. -/
structure Core (columns : Nat) (reducers targets : Array SparseRow) (independent : Bool)
    (input : Nat) (slots : ByteArray) (pivots : Array Pivot)
    (nativePivots : Array Native.Scan.Pivot) (remainders : Array RemainderRow) (rank : Nat) :
    Prop where
  bound : reducers.size + targets.size ≤ 4294967295
  table : PivotTable field columns slots nativePivots
  native_size : nativePivots.size = pivots.size
  native : ∀ i < pivots.size, nativeRow nativePivots[i]! = pivots[i]!.row
  size_le : pivots.size ≤ input
  rank_le : rank ≤ pivots.size
  from_target : ∀ i < pivots.size, pivots[i]!.fromTarget = decide (rank ≤ i)
  reducer_phase : input ≤ reducers.size ∨ independent = true → pivots.size = rank
  input_le : input ≤ reducers.size + targets.size
  span : Submodule.span (K field) (pivotSet field pivots 0 pivots.size) =
    Submodule.span (K field) (inputSet field reducers targets independent input)
  reducer_span : reducers.size ≤ input →
    Submodule.span (K field) (pivotSet field pivots 0 rank) =
      Submodule.span (K field) (Elimination.vecs field reducers)
  reducer_lead : ∀ i < reducers.size, i < input → 0 < reducers[i]!.size →
    slot slots (lead reducers[i]!) ≠ 0 ∧ slot slots (lead reducers[i]!) ≤ rank
  created : ∃ origin : ℕ → ℕ, ∀ i, rank ≤ i → i < pivots.size →
    reducers.size + origin i < input ∧ (∀ j, rank ≤ j → j < i → origin j < origin i) ∧
    0 < pivots[i]!.multiplier.toNat ∧ pivots[i]!.multiplier.toNat < field.modulus.toNat ∧
    (∃ v ∈ Submodule.span (K field) (Elimination.vecs field reducers ∪ pivotSet field pivots rank i),
      rowVec field pivots[i]!.row =
        ((pivots[i]!.multiplier.toNat : ℕ) : K field) • (rowVec field targets[origin i]! - v)) ∧
    ∀ j < i, rowVec field pivots[i]!.row (lead pivots[j]!.row) = 0
  remaining : if independent then
      remainders.size = input - reducers.size ∧ ∀ k < remainders.size,
        RowValid field columns remainders[k]!.row ∧
        (∃ v ∈ Submodule.span (K field) (Elimination.vecs field reducers),
          rowVec field remainders[k]!.row = rowVec field targets[k]! - v) ∧
        ∀ c < columns, slot slots c ≠ 0 → rowVec field remainders[k]!.row c = 0
    else remainders = #[]

/-- The pivot table of a fresh workspace. -/
theorem core_empty (columns : Nat) (reducers targets : Array SparseRow) (independent : Bool)
    (hbound : reducers.size + targets.size ≤ 4294967295) :
    Core field columns reducers targets independent 0 (Matrix.zeros (columns * 4)) #[] #[] #[] 0 where
  bound := hbound
  table := {
    slots_size := by rw [Matrix.zeros_size]
    valid := by simp
    monic := by simp
    slot_lead := by simp
    lead_slot := by intro c _ h; simp [slot, MatrixBytes.read_zeros] at h }
  native_size := by simp
  native := by simp
  size_le := by simp
  rank_le := by simp
  from_target := by simp
  reducer_phase := by simp
  input_le := by simp
  span := by simp [pivotSet, inputSet]
  reducer_span := by
    intro h
    have hR : reducers.size = 0 := by omega
    have : Elimination.vecs field reducers = ∅ := by
      ext v
      simp only [Elimination.vecs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro r hr
      have := Array.size_pos_of_mem hr
      omega
    simp [pivotSet, this]
  reducer_lead := by intro i _ hi; simp at hi
  created := ⟨id, by simp⟩
  remaining := by split <;> simp

/-- Pivots in increasing leading-column order. -/
def orderedPivots (columns : Nat) (slots : ByteArray) (pivots : Array Pivot) : Array Pivot :=
  (List.range' 0 columns).foldl (fun ordered column =>
    if (Packed.read .u32 slots column).toNat = 0 then ordered
    else ordered.push pivots[(Packed.read .u32 slots column).toNat - 1]!) #[]

end HexGroebnerTheory.Refines.Elimination
