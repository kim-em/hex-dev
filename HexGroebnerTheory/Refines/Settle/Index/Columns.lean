/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index.Basic
public import HexGroebnerTheory.Refines.Columns
import all HexGroebnerTheory.Refines.Settle.Index.Basic
import all HexGroebner.Runtime
import all HexGroebner.ColumnMap
import all HexGroebner.Native

/-! Stability of `ColumnMap.build`.

The layout of a column map is chosen by the geometry of the columns alone,
and each layout charges a fixed amount of work and packed bytes (bucket
initialisation and every attempted insertion probe for the open-addressed
layout), so `ColumnMap.build` returns a fixed map within a fixed requirement
(`columnMap_stable`); its only other failure is the hard cap
`.representation .address`. The postcondition carries the merged
correctness `Columns.build_ok`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation Columns

variable {f : Flags} {P : Workspace → Prop}

private theorem zeros_native (out : ByteArray) (count : Nat) (b : Bool) :
    (if b = true then Native.Columns.zeros out count else Native.Columns.zerosPortable out count) =
      Native.Columns.zerosPortable out count := by
  split <;> rfl

private theorem zeros_stable (size : Nat) :
    Stable f (fun _ => True) (fun L => ColumnMap.zeros size L.nativeRows) (fun _ _ => True) := by
  unfold ColumnMap.zeros
  simp only [zeros_native]
  refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_
    (fun _ _ _ => trivial)) fun _ => Stable.pure _ fun _ _ => trivial
  intro i _ _ acc
  rcases Native.Columns.zerosPortable acc (min 4096 (size - i * 4096)) with _ | next
  · dsimp only
    exact Stable.throw_bind (by trivial)
  · dsimp only
    exact Stable.pure _ fun _ _ => trivial

private theorem buildHash_stable (columns : Array Nat) :
    Stable f (fun _ => True) (fun L => ColumnMap.buildHash L columns) (fun _ _ => True) := by
  unfold ColumnMap.buildHash
  refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_
    (fun _ _ _ => trivial)) fun _ => Stable.pure _ fun _ _ => trivial
  exact fun _ _ _ _ => Stable.pure _ fun _ _ => trivial

private theorem index_stable (columns : Array Nat) :
    Stable f (fun _ => True) (fun L => ColumnMap.index L columns) (fun _ _ => True) := by
  unfold ColumnMap.index
  dsimp only
  refine Stable.ite (fun _ => buildHash_stable _) fun _ => ?_
  refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Stable.allocate (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (zeros_stable _) fun _ => ?_
  refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_
    (fun _ _ _ => trivial)) fun _ => ?_
  · intro i _ _ acc
    refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_
      (fun _ _ _ => trivial)) fun _ => ?_
    · intro j _ _ acc'
      refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
      exact Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => Stable.pure _ fun _ _ => trivial
    · exact Stable.ite (fun _ => Stable.bind (buildHash_stable _) fun _ => Stable.pure _ fun _ _ => trivial)
        fun _ => Stable.pure _ fun _ _ => trivial
  · split <;> exact Stable.pure _ fun _ _ => trivial

private theorem build (columns : Array Nat) :
    Stable f (fun _ => True) (fun L => ColumnMap.build L columns) (fun _ _ => True) := by
  unfold ColumnMap.build
  refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.ite (fun _ => ?_) fun _ => Stable.ite (fun _ => index_stable _) fun _ => buildHash_stable _
  refine Stable.bind (Stable.spend (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Stable.allocate (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (zeros_stable _) fun _ => ?_
  refine Stable.bind (Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_
    (fun _ _ _ => trivial)) fun _ => Stable.pure _ fun _ _ => trivial
  exact fun _ _ _ _ => Stable.pure _ fun _ _ => trivial

@[expose] public section

/-- `ColumnMap.build` is stable. On distinct columns a run represents them
with aligned geometry and changes only the work and allocation counters
(`Columns.build_ok`). -/
theorem columnMap_stable (columns : Array Nat) :
    Stable f P (fun L => ColumnMap.build L columns) (fun m s' => ∃ s, P s ∧
      (columns.toList.Nodup → Represents m columns ∧ Aligned m ∧ Columns.Charges s s')) :=
  (((build columns).weaken (P' := P) (fun _ _ => trivial) fun _ _ h => h).and_run
    (R := fun s m s' => columns.toList.Nodup → Represents m columns ∧ Aligned m ∧ Columns.Charges s s')
    fun _ _ _ _ _ _ h hnd => build_ok h hnd).weaken (fun _ h => h) fun _ _ h => h.2

end

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.columnMap_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.columnMap_stable
