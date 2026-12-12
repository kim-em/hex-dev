/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Thresholds.Charges
public import HexGroebnerTheory.Refines.Thresholds.Scan
public import HexGroebnerTheory.Refines.MatrixInv

@[expose] public section

/-! Remaining charges of a matrix continuation.

`need s` bounds, counter by counter, every charge that any execution path from
the continuation state `s` can still make: validation of the unvalidated rows,
the workspace, every unprocessed row (input visit, scatter, scan blocks and
pivot updates, normalization, gather and the optional dense preparation of its
pivot) and the final ordering. The bound for a row depends only on the column
count and the field width. `Budget T s` says the limits admit the column and
row counts and lie above the cap `T`, which leaves room for `need s`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner Hex.Groebner.MatrixState
open HexGroebnerTheory.Refines.Elimination (inputRow)

/-- Work bound of one input row over `C` columns: visit, scatter, scan blocks,
one pivot row per column, inversion, the gather interval and its products,
and dense preparation. -/
def rowWork (C : Nat) : Nat := C * C + 4 * C + 53377

/-- Packed-byte bound of one input row: its gathered or scaled payload and the
dense preparation of its pivot. -/
def rowBytes (C w : Nat) : Nat := C * (4 + w) + 32768

/-- Sum of `f i` over the rows `i ∈ [a, b)`. -/
def rest (f : Nat → Nat) (a b : Nat) : Nat := ∑ i ∈ Finset.Ico a b, f i

/-- Entries of input row `i`. -/
def entriesOf (reducers targets : Array SparseRow) (i : Nat) : Nat :=
  (inputRow reducers targets i).size

/-- Payload bytes of input row `i`. -/
def bytesOf (reducers targets : Array SparseRow) (i : Nat) : Nat :=
  (inputRow reducers targets i).columns.size + (inputRow reducers targets i).coefficients.size

/-- Remaining charges of a continuation state, counter by counter. -/
def need (s : State) : Cost :=
  let C := s.columns
  let n := s.reducers.size + s.targets.size
  let w := s.field.width.bytes
  let ws := C * (w + 4)
  let left := n - s.input - 1
  match s.phase with
  | .check | .validate =>
    { work := rest (fun i => 1 + entriesOf s.reducers s.targets i) s.validation n + ws + (n - s.input) * rowWork C + C
      inputEntries := rest (entriesOf s.reducers s.targets) s.validation n
      outputEntries := (n - s.input) * C
      packedBytes := rest (bytesOf s.reducers s.targets) s.validation n + ws + (n - s.input) * rowBytes C w }
  | .workspace =>
    { work := ws + (n - s.input) * rowWork C + C, outputEntries := (n - s.input) * C
      packedBytes := ws + (n - s.input) * rowBytes C w }
  | .input =>
    { work := (n - s.input) * rowWork C + C, outputEntries := (n - s.input) * C
      packedBytes := (n - s.input) * rowBytes C w }
  | .scan =>
    { work := left * rowWork C + scanWork C s.scan + 62 + C + C + 53250 + C
      outputEntries := left * C + C
      packedBytes := left * rowBytes C w + rowBytes C w }
  | .gather =>
    { work := left * rowWork C + (s.scan.last + 1 - s.gather.cursor) + 53250 + C
      outputEntries := left * C + (s.scan.last + 1 - s.gather.cursor)
      packedBytes := left * rowBytes C w + (s.scan.last + 1 - s.gather.cursor) * (4 + w) + 32768 }
  | .order => { work := C }
  | .done => {}

/-- The four bounded counters of `T` lie below those of `L`. -/
def Below (T L : MatrixLimits) : Prop :=
  T.work ≤ L.work ∧ T.inputEntries ≤ L.inputEntries ∧ T.outputEntries ≤ L.outputEntries ∧
    T.packedBytes ≤ L.packedBytes

/-- The limits admit the shape, the cap `T` lies below the limits and leaves
room for every remaining charge, and a terminal state holds no error. -/
def Budget (T : MatrixLimits) (s : State) : Prop :=
  s.columns ≤ s.limits.columns ∧ s.reducers.size + s.targets.size ≤ s.limits.rows ∧
    (s.phase = .done → ∀ e, s.result ≠ some (.error e)) ∧ Below T s.limits ∧
    Fits T s.stats (need s)

theorem rest_succ (f : Nat → Nat) {a b : Nat} (h : a < b) :
    rest f a b = f a + rest f (a + 1) b := by
  unfold rest
  exact Finset.sum_eq_sum_Ico_succ_bot h f

theorem rest_le (f : Nat → Nat) {a b : Nat} (h : b ≤ a) : rest f a b = 0 := by
  unfold rest
  rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

/-- Total number of entries of the input rows. -/
def entries (reducers targets : Array SparseRow) : Nat :=
  rest (entriesOf reducers targets) 0 (reducers.size + targets.size)

/-- Limits sufficient for eliminating `reducers` and `targets` over `columns`
columns: validation, workspace, and per row `C^2 + 4C + 53377` work and
`C(4 + w) + 32768` packed bytes (scan blocks, one pivot row per column,
inversion, gather, normalization and dense pivot preparation). -/
def threshold (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow) :
    MatrixLimits :=
  let n := reducers.size + targets.size
  let w := field.width.bytes
  { columns, rows := n
    work := n + entries reducers targets + columns * (w + 4) + n * rowWork columns + columns
    inputEntries := entries reducers targets
    outputEntries := n * columns
    packedBytes := entries reducers targets * (4 + w) + columns * (w + 4) + n * rowBytes columns w }

/-- `limits` admits at least the column and row counts of `T` and at least its
work, input-entry, output-entry and packed-byte allowances. -/
def Exceeds (limits T : MatrixLimits) : Prop :=
  T.columns ≤ limits.columns ∧ T.rows ≤ limits.rows ∧ Below T limits

theorem rest_one (f : Nat → Nat) (a b : Nat) :
    rest (fun i => 1 + f i) a b = (b - a) + rest f a b := by
  unfold rest
  rw [Finset.sum_add_distrib]
  simp

end HexGroebnerTheory.Refines.Thresholds
