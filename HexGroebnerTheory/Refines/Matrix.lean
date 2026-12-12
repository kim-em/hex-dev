/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.MatrixState
import all HexGroebner.MatrixStateProof
public import HexGroebner.MatrixState
public import HexGroebner.EliminationProof
import all HexGroebnerTheory.Refines.MatrixStep
import all HexGroebnerTheory.Refines.MatrixInv
import all HexGroebnerTheory.Refines.MatrixPhases
import all HexGroebnerTheory.Refines.MatrixPhaseInput
import all HexGroebnerTheory.Refines.MatrixPhaseScan
import all HexGroebnerTheory.Refines.MatrixPhaseGather
public import HexGroebnerTheory.Refines.MatrixSpec

public section

/-! The semantic contract of the reference elimination kernel.

`reference_spec` proves `EliminationSpec` for every successful run of
the portable reference `Elimination.reference`, for every field, column count,
input rows, sugar labels and resource limits, including every value of the
dense-pivot (`densePivots`), binary (`binaryPivots`) and delayed-reduction
flags. Validity of the input rows is not assumed: success implies it
(`reference_valid`).

The proof runs the portable matrix continuation (`MatrixState`), which
`MatrixState.finish_reference` identifies with the reference, and shows that
every phase preserves the semantic invariant `Inv`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Hex.Groebner.MatrixState Rows Step Std.Do


private theorem step_inv (s out : State) (hinv : Inv s) (hphase : s.phase ≠ .done)
    (hrun : (step false).run s = (.ok (), out)) : Inv out := by
  cases h : s.phase
  · exact run_of_triple s Inv (step_check s h hinv) out hrun
  · exact run_of_triple s Inv (step_validate s h hinv) out hrun
  · exact run_of_triple s Inv (step_workspace s h hinv) out hrun
  · exact run_of_triple s Inv (step_input s h hinv) out hrun
  · exact run_of_triple s Inv (step_scan s h hinv) out hrun
  · exact run_of_triple s Inv (step_gather s h hinv) out hrun
  · exact run_of_triple s Inv (step_order s h hinv) out hrun
  · exact absurd h hphase

private theorem next_inv (s : State) (hinv : Inv s) : Inv (nextPortable s) := by
  by_cases hdone : s.phase = .done
  · have : (s.phase == .done) = true := by rw [hdone]; rfl
    simpa [nextPortable, advancePhase, this, Id.run, Pure.pure] using hinv
  · have : (s.phase == .done) = false := by
      cases h : s.phase <;> simp_all <;> rfl
    cases hr : (step false).run s with
    | mk r out =>
      change step false s = (r, out) at hr
      cases r with
      | ok u =>
        have := step_inv s out hinv hdone (by cases u; exact hr)
        simp [nextPortable, advancePhase, Id.run, ExceptT.run, Pure.pure, *]
      | error e =>
        simp only [nextPortable, advancePhase, Id.run, ExceptT.run, *]
        simp [Inv, Pure.pure]

private theorem phase_inv (s : State) (hinv : Inv s) : Inv (advancePhase s false) :=
  next_inv s hinv

set_option linter.deprecated.syntax false in
open Std.Do in
private theorem advance_inv_spec (s : State) (steps : Nat) (hinv : Inv s) :
    Triple (m := Id) (advanceWith s steps false) ⌜True⌝
      (PostCond.noThrow fun out => ⌜Inv out⌝) := by
  unfold advanceWith
  dsimp only [Id.run]
  mvcgen invariants
  · ⟨fun ⟨_, out⟩ => ⌜Inv out⌝, ExceptConds.false⟩
  all_goals simp_all [phase_inv]

private theorem advance_inv (s : State) (steps : Nat) (hinv : Inv s) :
    Inv (advancePortable s steps) :=
  (advance_inv_spec s steps hinv) True.intro

set_option linter.deprecated.syntax false in
open Std.Do in
private theorem finish_inv_spec (s : State) (quantum : Nat) (hinv : Inv s) :
    Triple (m := Id) (finishState quantum s false) ⌜True⌝
      (PostCond.noThrow fun out => ⌜Inv out ∧ out.identity = s.identity⌝) := by
  have step : ∀ out : State, Inv out ∧ out.identity = s.identity →
      Inv (advancePortable out (max 1 quantum)) ∧
        (advancePortable out (max 1 quantum)).identity = s.identity := by
    intro out h
    refine ⟨advance_inv out _ h.1, ?_⟩
    rw [← advance_spec, advance_identity, h.2]
  unfold finishState
  dsimp only [Id.run]
  mvcgen invariants
  · ⟨fun ⟨_, out⟩ => ⌜Inv out ∧ out.identity = s.identity⌝, ExceptConds.false⟩
  all_goals simp_all

private theorem start_inv (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    Inv (start field limits columns reducers targets sugars independent) := by
  simp [Inv, start, Fresh]

private theorem reference_done (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (x : Echelon × Array RemainderRow)
    (h : (Hex.Groebner.Elimination.reference field limits columns reducers targets sugars
      independent).result = .ok x) :
    (∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i)) ∧
      EliminationSpec field columns reducers targets independent x := by
  have hfin := MatrixState.finish_reference field limits columns reducers targets sugars
    independent 64 false
  have hspec := (finish_inv_spec (start field limits columns reducers targets sugars independent)
    64 (start_inv ..)) True.intro
  generalize hout : finishState 64 (start field limits columns reducers targets sugars independent)
    false = out at hspec
  obtain ⟨hinv, hid⟩ := hspec
  simp only [Id.run] at hinv hid
  have hres : out.result.getD (.error .rowUpdate) = .ok x := by
    have := congrArg Prod.fst hfin
    simp only [finishWith, hout] at this
    rw [this, h]
  have hdone : out.phase = .done := by
    by_contra hne
    rw [hinv.1 hne] at hres
    cases hres
  have hsome : out.result = some (.ok x) := by
    cases hr : out.result with
    | none => rw [hr] at hres; cases hres
    | some r => rw [hr] at hres; simp only [Option.getD_some] at hres; rw [hres]
  have hdone' : ∀ x, out.result = some (.ok x) → AllValid out ∧
      EliminationSpec out.field out.columns out.reducers out.targets out.independent x := by
    have := hinv.2
    simp only [hdone] at this
    exact this
  have spec := hdone' x hsome
  simp only [AllValid, total] at spec
  simp only [State.identity, start, Prod.mk.injEq] at hid
  obtain ⟨hf, -, hc, hr, ht, -, hi⟩ := hid
  rw [hf, hc, hr, ht, hi] at spec
  exact spec

/-- Every successful run of the portable reference eliminator satisfies the
semantic contract `EliminationSpec`. -/
theorem reference_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (x : Echelon × Array RemainderRow)
    (h : (Hex.Groebner.Elimination.reference field limits columns reducers targets sugars
      independent).result = .ok x) :
    EliminationSpec field columns reducers targets independent x :=
  (reference_done field limits columns reducers targets sugars independent x h).2

/-- A successful run of the portable reference eliminator has validated every
input row. -/
theorem reference_valid (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (x : Echelon × Array RemainderRow)
    (h : (Hex.Groebner.Elimination.reference field limits columns reducers targets sugars
      independent).result = .ok x) :
    (∀ r ∈ reducers, RowValid field columns r) ∧ ∀ t ∈ targets, RowValid field columns t := by
  have hv := (reference_done field limits columns reducers targets sugars independent x h).1
  constructor
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
    have := hv i (by omega)
    simpa [inputRow, hi] using this
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ht
    have := hv (reducers.size + i) (by omega)
    simpa [inputRow, hi] using this

/--
info: 'HexGroebnerTheory.Refines.Elimination.reference_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reference_spec

/--
info: 'HexGroebnerTheory.Refines.Elimination.reference_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reference_valid

end HexGroebnerTheory.Refines.Elimination
