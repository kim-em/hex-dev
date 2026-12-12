/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Thresholds.Scalar.Loop
public import HexGroebnerTheory.Refines.Thresholds.Reference
import all HexGroebner.EliminationKernel
import all HexGroebnerTheory.Refines.Thresholds.Scalar.Loop
import all HexGroebnerTheory.Refines.Thresholds.Step

@[expose] public section

/-! Explicit limits under which the scalar elimination route succeeds.

The scalar route (`native := false`) of the untraced elimination returns `.ok`
on admissible input whenever the limits dominate
`threshold field columns reducers targets`, and each of its four bounded
counters stays within the threshold (`scalar_ok`). Together with the native
route (`run_ok`), the untraced elimination succeeds under the threshold for
either route (`run_ok_any`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner Std.Do

/-- On admissible input, every limits dominating the threshold make the scalar
elimination route succeed, with each of its four bounded counters within the
threshold. -/
theorem scalar_ok (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (h : MatrixErrors.Admissible field columns reducers targets sugars)
    (hl : Exceeds limits (threshold field columns reducers targets)) :
    (∃ v, (Elimination.run field limits columns reducers targets false sugars false
      independent).result = .ok v) ∧
    Fits (threshold field columns reducers targets)
      (Elimination.run field limits columns reducers targets false sugars false independent).stats
      {} := by
  obtain ⟨hc, hr, hb⟩ := hl
  have ht := Scalar.loop_triple field limits (threshold field columns reducers targets) columns
    reducers targets sugars independent h hc hr hb (by simp [threshold]) (by simp [threshold])
    (by simp [threshold]) (by simp [threshold])
  simp only [Elimination.run, Bool.false_and, Bool.false_eq_true, ite_false]
  generalize hrun : (eliminate field limits columns reducers targets false sugars false
    independent).run {} = r
  obtain ⟨res, st⟩ := r
  rw [Triple.iff] at ht
  have result := ht {} (by simp)
  change (eliminate field limits columns reducers targets false sugars false independent) {} =
    (res, st) at hrun
  cases res with
  | ok v =>
    simp [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hrun] at result
    exact ⟨⟨v, rfl⟩, result⟩
  | error e =>
    simp [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hrun] at result

/-- The untraced elimination succeeds under the threshold on either route. -/
theorem run_ok_any (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (h : MatrixErrors.Admissible field columns reducers targets sugars)
    (hl : Exceeds limits (threshold field columns reducers targets)) :
    (∃ v, (Elimination.run field limits columns reducers targets false sugars native
      independent).result = .ok v) ∧
    Fits (threshold field columns reducers targets)
      (Elimination.run field limits columns reducers targets false sugars native independent).stats
      {} := by
  cases native with
  | true => exact run_ok field limits columns reducers targets sugars independent h hl
  | false => exact scalar_ok field limits columns reducers targets sugars independent h hl

/--
info: 'HexGroebnerTheory.Refines.Thresholds.scalar_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms scalar_ok

/--
info: 'HexGroebnerTheory.Refines.Thresholds.run_ok_any' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_ok_any

end HexGroebnerTheory.Refines.Thresholds
