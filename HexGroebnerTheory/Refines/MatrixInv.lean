/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.MatrixState
public import HexGroebner.MatrixState
public import HexGroebner.MatrixProof
public import HexGroebnerTheory.Refines.MatrixCore
import all HexGroebnerTheory.Refines.MatrixStep

/-! Semantic invariant of the portable matrix continuation.

`Inv` describes every reachable continuation state: validated inputs, a pivot
table whose vectors span the processed inputs, target pivots in creation order
with their multipliers, independent remainders, the scan and gather loop
invariants of the current row, and, on completion, `EliminationSpec`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Hex.Groebner.MatrixState Rows Step

def total (s : State) : Nat := s.reducers.size + s.targets.size

/-- The current input row. -/
abbrev rowOf (s : State) : SparseRow := inputRow s.reducers s.targets s.input

/-- The span of all current pivots. -/
abbrev pivotSpan (s : State) : Submodule (K s.field) (ℕ →₀ K s.field) :=
  Submodule.span (K s.field) (pivotSet s.field s.pivots 0 s.pivots.size)

/-- The pivot-table invariant of a continuation state. -/
abbrev CoreOf (s : State) : Prop :=
  Core s.field s.columns s.reducers s.targets s.independent s.input s.slots s.pivots
    s.nativePivots s.remainders s.rank

def Fresh (s : State) : Prop :=
  s.input = 0 ∧ s.pivots = #[] ∧ s.nativePivots = #[] ∧ s.remainders = #[] ∧ s.rank = 0

def AllValid (s : State) : Prop :=
  ∀ i < total s, RowValid s.field s.columns (inputRow s.reducers s.targets i)

/-- The current row is being reduced by the scan kernel. -/
def ScanPhase (s : State) : Prop :=
  s.input < total s ∧ 0 < (rowOf s).size ∧
  (s.input < s.reducers.size → slot s.slots (lead (rowOf s)) ≠ 0) ∧
  ScanInv s.field s.columns s.slots s.nativePivots (pivotSpan s) (rowVec s.field (rowOf s)) s.scan

/-- The reduced current row, with accumulator values `d`, is being normalized
and gathered from its leading column `s.leading`. -/
def GatherPhase (s : State) : Prop :=
  s.input < total s ∧ 0 < (rowOf s).size ∧
  (s.input < s.reducers.size → slot s.slots (lead (rowOf s)) ≠ 0) ∧
  ∃ d : ℕ → ℕ, (∀ j < s.columns, d j < s.field.modulus.toNat) ∧
    (∑ j ∈ Finset.range s.columns, Finsupp.single j ((d j : ℕ) : K s.field)) -
      rowVec s.field (rowOf s) ∈ pivotSpan s ∧
    (∀ c < s.columns, slot s.slots c ≠ 0 → d c = 0) ∧ (∀ j < s.leading, d j = 0) ∧
    d s.leading ≠ 0 ∧ slot s.slots s.leading = 0 ∧ s.leading ≤ s.scan.last ∧
    s.scan.last < s.columns ∧ (∀ j < s.columns, s.scan.last < j → d j = 0) ∧
    (if s.independent = true ∧ s.reducers.size ≤ s.input then s.inverse = 1
      else d s.leading * s.inverse.toNat % s.field.modulus.toNat = 1 ∧
        s.inverse.toNat < s.field.modulus.toNat) ∧
    GatherInv s.field s.columns d s.leading s.inverse.toNat s.gather

/-- The semantic invariant of every reachable continuation state. -/
def Inv (s : State) : Prop :=
  (s.phase ≠ .done → s.result = none) ∧
  match s.phase with
  | .check => Fresh s ∧ s.validation = 0
  | .validate => Fresh s ∧ total s ≤ 4294967295 ∧ s.validation ≤ total s ∧
      ∀ i < s.validation, RowValid s.field s.columns (inputRow s.reducers s.targets i)
  | .workspace => Fresh s ∧ total s ≤ 4294967295 ∧ AllValid s
  | .input => AllValid s ∧ CoreOf s ∧ s.dense.size = s.columns * s.field.width.bytes ∧
      ∀ j < s.columns, cell s.field s.dense j = 0
  | .scan => AllValid s ∧ CoreOf s ∧ ScanPhase s
  | .gather => AllValid s ∧ CoreOf s ∧ GatherPhase s
  | .order => AllValid s ∧ CoreOf s ∧ s.input = total s
  | .done => ∀ x, s.result = some (.ok x) → AllValid s ∧
      EliminationSpec s.field s.columns s.reducers s.targets s.independent x

/-! Generic step reasoning. -/

open Std.Do

/-- A step triple with error postcondition `True` gives the invariant of every
successful successor. -/
theorem run_of_triple (s : State) (P : State → Prop)
    (h : Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜P st⌝, fun _ _ => ⌜True⌝, PUnit.unit))
    (out : State) (hrun : (step false).run s = (.ok (), out)) : P out := by
  rw [Triple.iff] at h
  have result := h s rfl
  change step false s = (.ok (), out) at hrun
  simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hrun] using result

end HexGroebnerTheory.Refines.Elimination
