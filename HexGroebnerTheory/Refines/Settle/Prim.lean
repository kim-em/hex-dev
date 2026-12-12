/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Basic
import all HexGroebner.Runtime
import all HexGroebner.Monomial

@[expose] public section

/-!
# Settling of the allowance primitives

`Computation.spend` and `Computation.allocate` settle with headroom equal to their
charge; `allocate` can still exit through the address cap.
-/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner

theorem table_bytes (w : Workspace) : (data w).1.bytes = w.table.bytes := by
  unfold data MonomialTable.bytes MonomialTable.workspaceBytes
  rfl

/-- `spend` succeeds with headroom of its charge and leaves the data alone. -/
theorem spend {fl : Flags} (n : Nat) (d : Data) :
    Run (fun L => Computation.spend L n) fl bot { work := n } d (.ok ()) d := by
  intro w hw L _ _ hfit
  have h := hfit.work
  simp only at h
  have hn : ¬ w.statistics.work + n > L.work := by omega
  simp only [Computation.spend, exec_bind, exec_get, exec_set, hn, ite_false]
  refine ⟨trivial, hw, ?_⟩
  exact ⟨by simp, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- `allocate` succeeds with headroom of its charge plus the table bytes, unless the
charge exceeds the address space. -/
theorem allocate {fl : Flags} (amount : Nat) (d : Data) :
    Run (fun L => Computation.allocate L amount) fl bot { bytes := amount + d.1.bytes } d
      (if amount ≥ USize.size then .error (.representation .address) else .ok ()) d := by
  intro w hw L _ _ hfit
  have h := hfit.bytes
  rw [← hw, table_bytes] at h
  simp only at h
  have hn : ¬ w.statistics.allocatedBytes + amount + w.table.bytes > L.packedBytes := by omega
  simp only [Computation.allocate, exec_bind, exec_get, exec_ite, exec_throw, exec_set, hn, ite_false]
  split
  · exact ⟨rfl, hw, Cost.Within.refl _ _ |>.mono (c := 0) ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  · refine ⟨rfl, hw, ?_⟩
    exact ⟨Nat.le_add_right _ _, by simp, Nat.le_add_right _ _, Nat.le_add_right _ _,
      Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem spend_settles {fl : Flags} (n : Nat) (d : Data) :
    Settles (fun L => Computation.spend L n) fl d fun _ d' => d' = d :=
  Settles.of_run (spend n d) rfl

theorem allocate_settles {fl : Flags} (amount : Nat) (d : Data) :
    Settles (fun L => Computation.allocate L amount) fl d fun _ d' => d' = d := by
  refine Settles.of_run (allocate amount d) ?_
  split <;> trivial

/-- info: 'HexGroebnerTheory.Refines.Settle.allocate_settles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allocate_settles

end HexGroebnerTheory.Refines.Settle
