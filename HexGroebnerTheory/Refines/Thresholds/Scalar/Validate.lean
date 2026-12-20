/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Thresholds.Need
public import HexGroebnerTheory.Refines.MatrixErrors.Step
import all HexGroebnerTheory.Refines.Thresholds.Step

@[expose] public section

/-! Charges of the validation phase.

`Runs` composes along monadic bind, and validating all admissible input rows
charges one visit plus the entries of each row in work, the entries in input
entries, and `4 + w` bytes per entry in packed bytes (`runs_validateRows`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner Rows
open HexGroebnerTheory.Refines.Elimination (inputRow)

/-- Counterwise sum of two costs. -/
def Cost.add (a b : Cost) : Cost :=
  { work := a.work + b.work, inputEntries := a.inputEntries + b.inputEntries
    outputEntries := a.outputEntries + b.outputEntries
    packedBytes := a.packedBytes + b.packedBytes }

theorem Runs.bind {α β : Type} {limits : MatrixLimits} {a : Matrix.Work α} {f : α → Matrix.Work β}
    {c d : Cost} (ha : Runs limits a c) (hf : ∀ x, Runs limits (f x) d) :
    Runs limits (a >>= f) (c.add d) := by
  intro st hfit
  simp only [Fits, Cost.add] at hfit
  obtain ⟨x, st1, h1, g1⟩ := ha st (by simp only [Fits]; omega)
  simp only [Grows] at g1
  obtain ⟨y, st2, h2, g2⟩ := hf x st1 (by simp only [Fits]; omega)
  simp only [Grows] at g2
  refine ⟨y, st2, ?_, by simp only [Grows, Cost.add]; omega⟩
  change (a >>= f) st = _
  change a st = _ at h1
  change f x st1 = _ at h2
  simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.bind, h1]
  exact h2

theorem Runs.pure {α : Type} {limits : MatrixLimits} (x : α) :
    Runs limits (pure x : Matrix.Work α) {} := by
  intro st _
  exact ⟨x, st, rfl, by simp [Grows]⟩

theorem Runs.mono {α : Type} {limits : MatrixLimits} {a : Matrix.Work α} {c d : Cost}
    (ha : Runs limits a c) (hw : c.work ≤ d.work) (hi : c.inputEntries ≤ d.inputEntries)
    (ho : c.outputEntries ≤ d.outputEntries) (hp : c.packedBytes ≤ d.packedBytes) :
    Runs limits a d := by
  intro st hfit
  simp only [Fits] at hfit
  obtain ⟨x, st', h, g⟩ := ha st (by simp only [Fits]; omega)
  exact ⟨x, st', h, by simp only [Grows] at g ⊢; omega⟩

/-- Validation from row `c` charges the remaining visits, entries and payloads. -/
theorem runs_validateFrom (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow)
    (hv : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (c : Nat) :
    Runs limits (Matrix.validateFrom field limits columns reducers targets c)
      { work := rest (fun i => 1 + entriesOf reducers targets i) c (reducers.size + targets.size)
        inputEntries := rest (entriesOf reducers targets) c (reducers.size + targets.size)
        packedBytes := rest (bytesOf reducers targets) c (reducers.size + targets.size) } := by
  suffices ∀ k c, reducers.size + targets.size - c = k → Runs limits
      (Matrix.validateFrom field limits columns reducers targets c)
      { work := rest (fun i => 1 + entriesOf reducers targets i) c (reducers.size + targets.size)
        inputEntries := rest (entriesOf reducers targets) c (reducers.size + targets.size)
        packedBytes := rest (bytesOf reducers targets) c (reducers.size + targets.size) } from
    this _ c rfl
  intro k
  induction k with
  | zero =>
    intro c hc
    rw [Matrix.validateFrom_of_le _ _ _ _ _ _ (by omega)]
    exact (Runs.pure ()).mono (by simp) (by simp) (by simp) (by simp)
  | succ k ih =>
    intro c hc
    have hlt : c < reducers.size + targets.size := by omega
    rw [Matrix.validateFrom_succ _ _ _ _ _ _ hlt]
    have h := Runs.bind (runs_validate field limits columns c _ (hv c hlt))
      fun _ => ih (c + 1) (by omega)
    refine h.mono ?_ ?_ ?_ ?_ <;>
      simp only [Cost.add, validateCost, rest_succ _ hlt, entriesOf, bytesOf, inputRow] <;> omega

/-- Validation of admissible input charges `n + E` work, `E` input entries and
`E (4 + w)` packed bytes, for `n` rows with `E` entries in total. -/
theorem runs_validateRows (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat)
    (h : MatrixErrors.Admissible field columns reducers targets sugars) :
    Runs limits (Matrix.validateRows field limits columns reducers targets false)
      { work := reducers.size + targets.size + entries reducers targets
        inputEntries := entries reducers targets
        packedBytes := entries reducers targets * (4 + field.width.bytes) } := by
  rw [← Matrix.validateFrom_zero field limits columns reducers targets false]
  have hv := (MatrixErrors.start_shape (limits := {}) (independent := false) h).valid
  have := runs_validateFrom field limits columns reducers targets (fun i hi => hv i hi) 0
  rw [rest_one, rest_bytes h] at this
  exact this.mono (by simp [entries]) (by simp [entries]) le_rfl le_rfl

end HexGroebnerTheory.Refines.Thresholds
