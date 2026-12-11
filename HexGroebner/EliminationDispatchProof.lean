/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Elimination
import all HexGroebner.EliminationKernel
public import HexGroebner.Elimination
public import HexGroebner.EliminationProof

public section

namespace Hex.Groebner.Elimination

/-- The optimized untraced route has exactly the deterministic reference result. -/
theorem run_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    run field limits columns reducers targets false sugars true independent =
      reference field limits columns reducers targets sugars independent := by
  have h : (bulk field limits columns reducers targets sugars independent).getD
      (reference field limits columns reducers targets sugars independent) =
      reference field limits columns reducers targets sugars independent := by
    unfold bulk
    split
    · exact Frame.finish_spec field limits columns reducers targets sugars independent
    · exact attemptPortable_spec field limits columns reducers targets sugars independent
  unfold run
  simp only [MatrixState.finish_reference]
  change (match bulk field limits columns reducers targets sugars independent with
    | some result => result
    | none => if columns ≤ 65536 ∧ reducers.size+targets.size ≤ 65536 then
        reference field limits columns reducers targets sugars independent
      else reference field limits columns reducers targets sugars independent) = _
  simp only [ite_self]
  cases hx : bulk field limits columns reducers targets sugars independent with
  | none => rfl
  | some result => simpa only [hx, Option.getD_some] using h

/-- info: 'Hex.Groebner.Elimination.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_spec


end Hex.Groebner.Elimination
