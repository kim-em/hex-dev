/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Elimination
public import HexGroebnerTheory.Refines.MatrixErrors.Step
public import HexGroebnerTheory.Refines.MatrixErrors.Scalar

public section

/-! The elimination kernel reports no internal error on admissible input.

This is the "no internal error" clause of the elimination contract in
`PLAN-refines.md` (the Lean `EliminationSpec` describes successful results).
On `Admissible` input (at most `2^32 - 1` columns and input rows, an
addressable dense workspace, sugar labels that are absent or one per input
row, and valid input rows), the portable reference `Elimination.reference`
(`reference_exhausted`), the untraced dispatch `Elimination.run` on both its
native and scalar routes (`dispatch_exhausted`), and the public entry points
`eliminateWith` and `reduceRowsWith` without provenance return no
`MatrixError` other than `exhausted r` with `r ≠ .traceNodes`, for all limits.

The shape conditions of `Admissible` are needed: `run_dimensions_of_columns`
and `run_dimensions_of_rows` show that more than `2^32 - 1` columns or input
rows fail with `dimensions` under every limit, and `run_dimensions_of_sugars`
that a mismatched nonempty sugar array does once the column and row limits
admit the shape. Invalid rows fail with `rowLength`, `column` or
`coefficient`. The workspace bound holds automatically for fewer than `2^29`
columns (`workspace_of_columns`), and on 64-bit platforms for every admissible
column count (`workspace_of_size`). The `rowUpdate` fallbacks of the bounded
continuation are unreachable because the completion quanta suffice for every
scan and gather (see `MatrixErrors.Step`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.MatrixErrors
open Hex.Groebner

theorem workspace_of_columns (field : PrimeField) {columns : Nat} (h : columns < 536870912) :
    columns * (field.width.bytes + 4) < USize.size := by
  have hw : field.width.bytes ≤ 4 := by cases field.width <;> decide
  have := USize.le_size
  have : columns * (field.width.bytes + 4) ≤ columns * 8 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem workspace_of_size (field : PrimeField) {columns : Nat} (h64 : USize.size = 2 ^ 64)
    (h : columns ≤ 4294967295) : columns * (field.width.bytes + 4) < USize.size := by
  have hw : field.width.bytes ≤ 4 := by cases field.width <;> decide
  have : columns * (field.width.bytes + 4) ≤ columns * 8 := Nat.mul_le_mul_left _ (by omega)
  rw [h64]
  omega

/-- On admissible input the portable reference eliminator fails only by
exhausting a limit. -/
theorem reference_exhausted (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (hinput : Admissible field columns reducers targets sugars) (e : MatrixError)
    (h : (Hex.Groebner.Elimination.reference field limits columns reducers targets sugars
      independent).result = .error e) :
    ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := by
  have hfin := MatrixState.finish_reference field limits columns reducers targets sugars
    independent 64 false
  apply finish_exhausted field limits columns reducers targets sugars independent hinput 64 e
  rw [hfin]
  exact h

/-- On admissible input the untraced elimination dispatch fails only by
exhausting a limit, on both the native and the scalar route. -/
theorem dispatch_exhausted (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (hinput : Admissible field columns reducers targets sugars) (e : MatrixError)
    (h : (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      independent).result = .error e) :
    ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := by
  cases native with
  | true =>
    rw [Hex.Groebner.Elimination.run_spec] at h
    exact reference_exhausted field limits columns reducers targets sugars independent hinput e h
  | false =>
    exact scalar_exhausted field limits columns reducers targets sugars independent hinput e h

/-- On admissible input an untraced `eliminateWith` call fails only by
exhausting a limit. -/
theorem eliminateWith_exhausted (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native : Bool)
    (hinput : Admissible field columns reducers targets sugars) (e : MatrixError)
    (h : (eliminateWith field limits columns reducers targets false sugars native).result =
      .error e) :
    ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := by
  apply dispatch_exhausted field limits columns reducers targets sugars native false hinput e
  simp only [eliminateWith] at h
  cases hr : (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars
    native false).result with
  | ok x => rw [hr] at h; cases h
  | error e' => rw [hr] at h; cases h; rfl

/-- On admissible input an untraced `reduceRowsWith` call fails only by
exhausting a limit. -/
theorem reduceRowsWith_exhausted (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native : Bool)
    (hinput : Admissible field columns reducers targets sugars) (e : MatrixError)
    (h : (reduceRowsWith field limits columns reducers targets false sugars native).result =
      .error e) :
    ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := by
  apply dispatch_exhausted field limits columns reducers targets sugars native true hinput e
  simp only [reduceRowsWith] at h
  cases hr : (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars
    native true).result with
  | ok x => rw [hr] at h; cases h
  | error e' => rw [hr] at h; cases h; rfl

/--
info: 'HexGroebnerTheory.Refines.MatrixErrors.reference_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reference_exhausted

/--
info: 'HexGroebnerTheory.Refines.MatrixErrors.dispatch_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dispatch_exhausted

/--
info: 'HexGroebnerTheory.Refines.MatrixErrors.eliminateWith_exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eliminateWith_exhausted

/--
info: 'HexGroebnerTheory.Refines.MatrixErrors.reduceRowsWith_exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reduceRowsWith_exhausted

/--
info: 'HexGroebnerTheory.Refines.MatrixErrors.run_dimensions_of_columns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms run_dimensions_of_columns

end HexGroebnerTheory.Refines.MatrixErrors
