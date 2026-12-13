/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Thresholds.Step
public import HexGroebnerTheory.Refines.MatrixErrors
public import HexGroebner.EliminationProof
public import HexGroebner.EliminationDispatchProof

@[expose] public section

/-! Explicit limits under which the reference eliminator succeeds.

`threshold field columns reducers targets` is a `MatrixLimits` value computed
from the shape of the input alone: the column count `C`, the number `n` of
input rows, their total number `E` of entries and the coefficient width `w`.
Whenever `limits` dominates it on the column, row, work, input-entry,
output-entry and packed-byte counters (`Exceeds`), whatever the flags, the
portable reference eliminator on admissible input returns `.ok`, and each of
its four bounded counters stays within the threshold (`reference_ok`). The
untraced native dispatch inherits this (`run_ok`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner Hex.Groebner.MatrixState
open HexGroebnerTheory.Refines.Elimination (inputRow)

/-- On admissible input, every limits dominating the threshold make the
reference eliminator succeed, with each of its four bounded counters within
the threshold. -/
theorem reference_ok (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (h : MatrixErrors.Admissible field columns reducers targets sugars)
    (hl : Exceeds limits (threshold field columns reducers targets)) :
    (∃ v, (Elimination.reference field limits columns reducers targets sugars independent).result =
      .ok v) ∧
    Fits (threshold field columns reducers targets)
      (Elimination.reference field limits columns reducers targets sugars independent).stats {} := by
  have hfin := finish_reference field limits columns reducers targets sugars independent 64 false
  have hok := finish_ok _ field limits columns reducers targets sugars independent h
    (start_budget h hl) 64
  rw [hfin] at hok
  exact hok

/-- The untraced native dispatch inherits `reference_ok`. -/
theorem run_ok (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (h : MatrixErrors.Admissible field columns reducers targets sugars)
    (hl : Exceeds limits (threshold field columns reducers targets)) :
    (∃ v, (Elimination.run field limits columns reducers targets false sugars true
      independent).result = .ok v) ∧
    Fits (threshold field columns reducers targets)
      (Elimination.run field limits columns reducers targets false sugars true independent).stats
      {} := by
  rw [Elimination.run_spec]
  exact reference_ok field limits columns reducers targets sugars independent h hl

/--
info: 'HexGroebnerTheory.Refines.Thresholds.reference_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reference_ok

end HexGroebnerTheory.Refines.Thresholds
