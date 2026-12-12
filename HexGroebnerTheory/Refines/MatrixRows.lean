/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixBytes
public import HexGroebner.NativeScan
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic

@[expose] public section

/-! Vector denotations of packed matrix rows.

A sparse row over `field` denotes the vector `rowVec field r : ℕ →₀ K` with
`K = ZMod p`: entry `k` contributes its coefficient
`Packed.read field.width r.coefficients k` at its column
`Packed.read .u32 r.columns k`. A dense accumulator denotes the vector of its
first `columns` little-endian cells. This module also fixes the predicates
shared by the scan, gather and state invariants: valid rows (`RowValid`),
monic rows, the pivot table seen by the scan kernel (`PivotTable`), and the
loop invariants of the native scan (`ScanInv`) and gather (`GatherInv`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Rows
open Hex.Groebner

/-- The scalar field `ZMod p` of a prime field record. -/
abbrev K (field : PrimeField) := ZMod field.modulus.toNat

/-- Column of entry `k`. -/
def column (r : SparseRow) (k : Nat) : Nat := (Packed.read .u32 r.columns k).toNat

/-- Coefficient residue of entry `k`. -/
def coeff (field : PrimeField) (r : SparseRow) (k : Nat) : Nat :=
  (Packed.read field.width r.coefficients k).toNat

/-- The vector of the first `n` entries of a row. -/
def prefixVec (field : PrimeField) (r : SparseRow) (n : Nat) : ℕ →₀ K field :=
  ∑ k ∈ Finset.range n, Finsupp.single (column r k) ((coeff field r k : Nat) : K field)

/-- The vector denoted by a sparse row. -/
def rowVec (field : PrimeField) (r : SparseRow) : ℕ →₀ K field := prefixVec field r r.size

/-- Leading column: the first, smallest, column of a nonzero row. Columns
index a decreasing monomial list, so this is the leading monomial. -/
def lead (r : SparseRow) : Nat := column r 0

/-- A valid row: consistent byte sizes, strictly increasing columns below
`columns`, and nonzero canonical coefficients. -/
structure RowValid (field : PrimeField) (columns : Nat) (r : SparseRow) : Prop where
  columns_size : r.columns.size = 4 * r.size
  coefficients_size : r.coefficients.size = r.size * field.width.bytes
  column_lt : ∀ k < r.size, column r k < columns
  increasing : ∀ i j, i < j → j < r.size → column r i < column r j
  coeff_pos : ∀ k < r.size, 0 < coeff field r k
  coeff_lt : ∀ k < r.size, coeff field r k < field.modulus.toNat

/-- A nonzero row whose first coefficient is one. -/
def Monic (field : PrimeField) (r : SparseRow) : Prop := 0 < r.size ∧ coeff field r 0 = 1

/-- Little-endian scalar cell `j` of a dense accumulator. -/
def cell (field : PrimeField) (data : ByteArray) (j : Nat) : Nat :=
  Native.read data field.width.bytes (field.width.bytes * j)

/-- The vector of the first `columns` cells of a dense accumulator. -/
def denseVec (field : PrimeField) (columns : Nat) (data : ByteArray) : ℕ →₀ K field :=
  ∑ j ∈ Finset.range columns, Finsupp.single j ((cell field data j : Nat) : K field)

/-- Slot `c` of the column-to-pivot map: pivot index plus one, or zero. -/
def slot (slots : ByteArray) (c : Nat) : Nat := Native.read slots 4 (4 * c)

/-- The sparse row of a scan pivot descriptor. -/
def nativeRow (q : Native.Scan.Pivot) : SparseRow := ⟨q.columns, q.coefficients⟩

/-- The pivot table seen by the scan kernel: valid monic rows, each
registered in the slot of its leading column, and every nonzero slot naming
the pivot whose leading column it is. -/
structure PivotTable (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) : Prop where
  slots_size : slots.size = columns * 4
  valid : ∀ i < pivots.size, RowValid field columns (nativeRow pivots[i]!)
  monic : ∀ i < pivots.size, Monic field (nativeRow pivots[i]!)
  slot_lead : ∀ i < pivots.size, slot slots (lead (nativeRow pivots[i]!)) = i + 1
  lead_slot : ∀ c < columns, slot slots c ≠ 0 →
    slot slots c ≤ pivots.size ∧ lead (nativeRow pivots[slot slots c - 1]!) = c

/-- Invariant of the native scan over a row with vector `t`, reducing by
pivots whose vectors lie in `S`. The accumulator plus the not yet applied
part of a pending pivot update stays in `t + S`; every pivot column already
passed is cleared; cells beyond `last` are zero; and `leading` records the
first nonzero cell, which has no pivot. -/
structure ScanInv (field : PrimeField) (columns : Nat) (slots : ByteArray)
    (pivots : Array Native.Scan.Pivot) (S : Submodule (K field) (ℕ →₀ K field))
    (t : ℕ →₀ K field) (st : Native.Scan.State) : Prop where
  size : st.dense.size = columns * field.width.bytes
  canonical : ∀ j < columns, cell field st.dense j < field.modulus.toNat
  last_lt : st.last < columns
  beyond : ∀ j < columns, st.last < j → cell field st.dense j = 0
  column_le : st.column ≤ columns
  reduced : ∀ j < st.column, slot slots j ≠ 0 → cell field st.dense j = 0
  leading : (st.leading = 0 ∧ ∀ j < st.column, cell field st.dense j = 0) ∨
    (st.leading ≠ 0 ∧ st.leading - 1 < st.column ∧ slot slots (st.leading - 1) = 0 ∧
      cell field st.dense (st.leading - 1) ≠ 0 ∧ ∀ j < st.leading - 1, cell field st.dense j = 0)
  idle : st.pending = 0 → st.entry = 0 ∧ denseVec field columns st.dense - t ∈ S
  pending : st.pending ≠ 0 →
    st.pending ≤ pivots.size ∧ st.column < columns ∧ slot slots st.column = st.pending ∧
    st.entry ≤ (nativeRow pivots[st.pending - 1]!).size ∧
    column (nativeRow pivots[st.pending - 1]!) ((nativeRow pivots[st.pending - 1]!).size - 1) ≤
      st.last ∧
    st.factor.toNat < field.modulus.toNat ∧
    (st.entry = 0 → cell field st.dense st.column = st.factor.toNat) ∧
    (0 < st.entry → cell field st.dense st.column = 0) ∧
    denseVec field columns st.dense +
      ((st.factor.toNat : Nat) : K field) • prefixVec field (nativeRow pivots[st.pending - 1]!) st.entry
        - t ∈ S

/-- The row gathered so far. -/
def outRow (g : Native.Gather.State) : SparseRow := ⟨g.columns, g.coefficients⟩

/-- Invariant of the native gather of accumulator values `d` from column
`start`, scaled by `factor`: cells before the cursor are cleared, later cells
still hold `d`, and the output row holds exactly the scaled nonzero values
of `d` on `[start, cursor)`, in increasing column order. -/
structure GatherInv (field : PrimeField) (columns : Nat) (d : Nat → Nat) (start factor : Nat)
    (g : Native.Gather.State) : Prop where
  size : g.dense.size = columns * field.width.bytes
  start_le : start ≤ g.cursor
  cursor_le : g.cursor ≤ columns
  cells : ∀ j < columns, cell field g.dense j = if j < g.cursor then 0 else d j
  columns_size : g.columns.size = 4 * (outRow g).size
  coefficients_size : g.coefficients.size = (outRow g).size * field.width.bytes
  column_mem : ∀ k < (outRow g).size, start ≤ column (outRow g) k ∧ column (outRow g) k < g.cursor
  increasing : ∀ i j, i < j → j < (outRow g).size → column (outRow g) i < column (outRow g) j
  coeff_pos : ∀ k < (outRow g).size, 0 < coeff field (outRow g) k
  coeff_lt : ∀ k < (outRow g).size, coeff field (outRow g) k < field.modulus.toNat
  vec : rowVec field (outRow g) =
    ∑ j ∈ Finset.Ico start g.cursor, Finsupp.single j (((d j * factor) % field.modulus.toNat : Nat) : K field)

/-! Basic facts. -/

theorem prefixVec_zero (field : PrimeField) (r : SparseRow) : prefixVec field r 0 = 0 := by
  simp [prefixVec]

theorem prefixVec_succ (field : PrimeField) (r : SparseRow) (n : Nat) :
    prefixVec field r (n + 1) =
      prefixVec field r n + Finsupp.single (column r n) ((coeff field r n : Nat) : K field) := by
  simp [prefixVec, Finset.sum_range_succ]

@[simp] theorem rowVec_empty (field : PrimeField) : rowVec field ({} : SparseRow) = 0 := by
  simp [rowVec, prefixVec, SparseRow.size]

/-- A row has no entry at a column none of its first `n` entries uses. -/
theorem prefixVec_apply_eq_zero (field : PrimeField) (r : SparseRow) (n j : Nat)
    (h : ∀ k < n, column r k ≠ j) : prefixVec field r n j = 0 := by
  simp only [prefixVec, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  simp [h k (Finset.mem_range.mp hk)]

/-- A row has no entry at a column none of its entries uses. -/
theorem rowVec_apply_eq_zero (field : PrimeField) (r : SparseRow) (j : Nat)
    (h : ∀ k < r.size, column r k ≠ j) : rowVec field r j = 0 :=
  prefixVec_apply_eq_zero field r r.size j h

/-- With strictly increasing columns, entry `k` is the row's value at its column. -/
theorem prefixVec_apply_column (field : PrimeField) (r : SparseRow) (n k : Nat)
    (hinc : ∀ i j, i < j → j < n → column r i < column r j) (hk : k < n) :
    prefixVec field r n (column r k) = ((coeff field r k : Nat) : K field) := by
  simp only [prefixVec, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hne
    rw [Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    exfalso
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd heq (Nat.ne_of_lt (hinc i k h hk))
    · exact absurd heq.symm (Nat.ne_of_lt (hinc k i h (Finset.mem_range.mp hi)))
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

theorem rowVec_apply_column (field : PrimeField) (columns : Nat) (r : SparseRow)
    (hv : RowValid field columns r) (k : Nat) (hk : k < r.size) :
    rowVec field r (column r k) = ((coeff field r k : Nat) : K field) :=
  prefixVec_apply_column field r r.size k hv.increasing hk

/-- A valid row has no entry before its leading column. -/
theorem rowVec_apply_lt_lead (field : PrimeField) (columns : Nat) (r : SparseRow)
    (hv : RowValid field columns r) (j : Nat) (hj : j < lead r) : rowVec field r j = 0 := by
  apply rowVec_apply_eq_zero
  intro k hk heq
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; exact absurd heq (Nat.ne_of_gt hj)
  · have := hv.increasing 0 k h hk
    simp only [lead] at hj
    omega

theorem denseVec_apply (field : PrimeField) (columns : Nat) (data : ByteArray) (j : Nat) :
    denseVec field columns data j = if j < columns then ((cell field data j : Nat) : K field) else 0 := by
  simp only [denseVec, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp

/-- Two accumulators with the same first `columns` cells denote the same vector. -/
theorem denseVec_congr (field : PrimeField) (columns : Nat) (a b : ByteArray)
    (h : ∀ j < columns, cell field a j = cell field b j) :
    denseVec field columns a = denseVec field columns b := by
  simp only [denseVec]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem denseVec_eq_zero (field : PrimeField) (columns : Nat) (data : ByteArray)
    (h : ∀ j < columns, cell field data j = 0) : denseVec field columns data = 0 := by
  simp only [denseVec]
  apply Finset.sum_eq_zero
  intro j hj
  simp [h j (Finset.mem_range.mp hj)]

end HexGroebnerTheory.Refines.Rows
