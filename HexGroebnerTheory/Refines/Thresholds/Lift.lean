/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Symbolic
import all HexGroebner.Runtime
import all HexGroebner.Elimination
public import HexGroebner.Symbolic
public import HexGroebnerTheory.Refines.Thresholds.Reference

@[expose] public section

/-! Thresholds for the matrix calls of the symbolic solve.

`SymbolicMatrix.solve` and its back-substitution `interreduce` run the matrix
kernel under `matrixLimits limits columns reducers entries inputBytes`, which
turns the remaining F4 allowances of the workspace into matrix limits: the
column gate is the monomial allowance, the row limit is the remaining matrix
rows, the input entries are exactly the translated entries, the output entries
are the remaining matrix entries beyond them, the packed bytes are the
remaining bytes beyond `allocatedBytes + table.bytes` plus the already charged
input payload, and the work is the remaining work.

`charge field columns reducers targets` is the F4-level cost of one call,
counter by counter, as a function of the input shape: `C` columns, `n` rows,
`E` entries and width `w`. When the workspace admits it (`Admits`), the
derived matrix limits dominate the kernel threshold (`matrixLimits_dominates`),
so the untraced native kernel succeeds (`eliminateWith_ok`, `reduceRowsWith_ok`), and
merging its counters with `Statistics.recordMatrix` grows `work`,
`matrixEntries`, `matrixRows` and `allocatedBytes` by at most the charge
(`record_le`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner

/-- F4-level cost of one matrix call: work, matrix entries (input plus
output), matrix rows, and newly allocated packed bytes (workspace and output
payload beyond the already live input payload). -/
structure Charge where
  work : Nat
  matrixEntries : Nat
  matrixRows : Nat
  packedBytes : Nat

/-- The F4-level cost of eliminating `reducers` and `targets` over `columns`
columns. -/
def charge (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow) : Charge :=
  let n := reducers.size + targets.size
  let w := field.width.bytes
  { work := (threshold field columns reducers targets).work
    matrixEntries := entries reducers targets + n * columns
    matrixRows := n
    packedBytes := columns * (w + 4) + n * rowBytes columns w }

/-- The F4 allowances leave room above the current statistics for the charge
`c` of a call over `columns` columns, with the monomial allowance as column
gate and packed bytes counted beyond `allocatedBytes + table.bytes`. -/
def Admits (limits : Limits) (s : Workspace) (columns : Nat) (c : Charge) : Prop :=
  columns ≤ limits.monomials ∧ s.statistics.work + c.work ≤ limits.work ∧
    s.statistics.matrixEntries + c.matrixEntries ≤ limits.matrixEntries ∧
    s.statistics.matrixRows + c.matrixRows ≤ limits.matrixRows ∧
    s.statistics.allocatedBytes + s.table.bytes + c.packedBytes ≤ limits.packedBytes

/-- The matrix limits that `SymbolicMatrix.matrixLimits` derives from the F4
allowances `limits` in workspace `s` (`matrixLimits_eq`). -/
def limitsAt (limits : Limits) (columns : Nat) (reducers : Array SparseRow)
    (entries' inputBytes : Nat) (s : Workspace) : MatrixLimits :=
  { columns := limits.monomials, rows := limits.matrixRows - s.statistics.matrixRows
    inputEntries := entries'
    outputEntries := limits.matrixEntries - s.statistics.matrixEntries - entries'
    packedBytes := limits.packedBytes - s.statistics.allocatedBytes - s.table.bytes + inputBytes
    work := limits.work - s.statistics.work
    densePivots := limits.densePivots, binaryPivots := limits.binaryPivots,
    delayedReduction := limits.delayedReduction && Elimination.prefersDelayed columns reducers
    threads := (min limits.threads 255).toUInt8 }

/-- Under `Admits`, the matrix limits of a call dominate the kernel threshold.
`shape`, `entries'` and `inputBytes` are the values passed to `matrixLimits`:
the rows selecting delayed reduction, the translated entry count and an upper
bound of the input payload. -/
theorem limitsAt_dominates (field : PrimeField) (limits : Limits) (columns : Nat)
    (reducers targets shape : Array SparseRow) (entries' inputBytes : Nat) (s : Workspace)
    (hE : entries' = entries reducers targets)
    (hB : entries reducers targets * (4 + field.width.bytes) ≤ inputBytes)
    (h : Admits limits s columns (charge field columns reducers targets)) :
    Exceeds (limitsAt limits columns shape entries' inputBytes s)
      (threshold field columns reducers targets) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [Exceeds, Below, threshold, charge, limitsAt] at *
  refine ⟨h1, by omega, by omega, by omega, by omega, by omega⟩

/-- Merging the counters of a call within the threshold grows the F4
statistics by at most its charge. -/
theorem record_le (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (s : Statistics) (stats : MatrixStats) (inputBytes targets' : Nat)
    (hB : entries reducers targets * (4 + field.width.bytes) ≤ inputBytes)
    (hfit : Fits (threshold field columns reducers targets) stats {}) :
    let c := charge field columns reducers targets
    let s' := s.recordMatrix stats inputBytes (reducers.size + targets.size) targets'
    s'.work ≤ s.work + c.work ∧ s'.matrixEntries ≤ s.matrixEntries + c.matrixEntries ∧
      s'.matrixRows ≤ s.matrixRows + c.matrixRows ∧
      s'.allocatedBytes ≤ s.allocatedBytes + c.packedBytes := by
  simp only [Fits, threshold, charge, Statistics.recordMatrix] at *
  omega

/-- Above the threshold, untraced native `eliminateWith` on admissible input
succeeds within the threshold. -/
theorem eliminateWith_ok (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat)
    (h : MatrixErrors.Admissible field columns reducers targets sugars)
    (hl : Exceeds limits (threshold field columns reducers targets)) :
    (∃ v, (eliminateWith field limits columns reducers targets false sugars true).result =
      .ok v) ∧
    Fits (threshold field columns reducers targets)
      (eliminateWith field limits columns reducers targets false sugars true).stats {} := by
  obtain ⟨⟨v, hv⟩, hfit⟩ := run_ok field limits columns reducers targets sugars false h hl
  refine ⟨⟨v.1, ?_⟩, hfit⟩
  simp only [eliminateWith, hv, Except.map]

/-- Above the threshold, untraced native `reduceRowsWith` on admissible input
succeeds within the threshold. -/
theorem reduceRowsWith_ok (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat)
    (h : MatrixErrors.Admissible field columns reducers targets sugars)
    (hl : Exceeds limits (threshold field columns reducers targets)) :
    (∃ v, (reduceRowsWith field limits columns reducers targets false sugars true).result =
      .ok v) ∧
    Fits (threshold field columns reducers targets)
      (reduceRowsWith field limits columns reducers targets false sugars true).stats {} := by
  obtain ⟨⟨v, hv⟩, hfit⟩ := run_ok field limits columns reducers targets sugars true h hl
  refine ⟨⟨⟨v.2, v.1.trace⟩, ?_⟩, hfit⟩
  simp only [reduceRowsWith, hv, Except.map]

/--
info: 'HexGroebnerTheory.Refines.Thresholds.limitsAt_dominates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms limitsAt_dominates

end HexGroebnerTheory.Refines.Thresholds

end

end

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner

/-- `matrixLimits` reads the workspace and returns `limitsAt`. -/
theorem matrixLimits_eq (limits : Limits) (columns : Nat) (reducers : Array SparseRow)
    (entries' inputBytes : Nat) (s : Workspace) :
    (SymbolicMatrix.matrixLimits limits columns reducers entries' inputBytes).run s =
      (.ok (limitsAt limits columns reducers entries' inputBytes s), s) := rfl

end HexGroebnerTheory.Refines.Thresholds
