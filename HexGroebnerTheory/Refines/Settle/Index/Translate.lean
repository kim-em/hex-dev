/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index.Columns
public import HexGroebner.Symbolic
import all HexGroebnerTheory.Refines.Settle.Index.Basic
import all HexGroebner.Runtime
import all HexGroebner.Symbolic
import all HexGroebnerTheory.Refines.Solve.Errors

/-! Stability of `SymbolicMatrix.translate`.

Translation builds the column map, encodes each reducer and target row (with
the `nativeRows` flag fixed by the flag class), and checks the row and entry
counters. Reserving the row count and entry count makes those checks pass, so
the translated input is fixed by the matrix (`translate_stable`). The
postcondition carries the merged `SolveErrors.translate_bounds` and
`SolveErrors.translate_admissible`. `translate` is private, so `translate_stable`
is reached through `import all`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

variable {f : Flags} {P : Workspace → Prop}

private theorem row_stable (context : Context) (positions : ColumnMap) (p : Polynomial) :
    Stable f P (fun L => SymbolicMatrix.row context L positions p) (fun _ _ => True) := by
  refine Stable.congr (y := fun L => do
      spend L (p.size * positions.lookupCost)
      allocate L p.support.size
      let some columns := positions.encode p.support f.nativeRows |
        throw (.representation .index)
      return (⟨columns, p.coefficients⟩ : SparseRow)) ?_ fun L hL => ?_
  · repeat' stable_step
  · have h : L.nativeRows = f.nativeRows := by rw [← hL]; rfl
    unfold SymbolicMatrix.row
    rw [h]
    congr 1

/-- A loop translating one row per element. -/
private theorem rows_stable {α β : Type} (context : Context) (positions : ColumnMap) (xs : Array α)
    (init : β) (poly : α → Polynomial) (k : α → β → SparseRow → β) :
    Stable f P (fun L => forIn xs init fun a b =>
      SymbolicMatrix.row context L positions (poly a) >>= fun r => pure (ForInStep.yield (k a b r)))
      (fun _ _ => True) := by
  refine Stable.weaken (P := fun _ => True) ?_ (fun _ _ => trivial) (fun _ _ h => h)
  refine Stable.forIn_array (fun _ _ _ => True) (fun _ _ => True) (fun _ _ _ _ _ => ?_)
    (fun _ _ _ => trivial)
  exact Stable.bind (Q := fun _ _ => True)
    (Stable.weaken (row_stable _ _ _) (fun _ h => h) (fun _ _ _ => trivial))
    fun _ => Stable.pure _ fun _ _ => trivial

/-- The final read of `translate`: its counter tests pass under the row and
entry requirements. -/
private theorem check_stable (context : Context) (matrix : SymbolicMatrix)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (entries inputBytes : Nat) :
    Stable f P (fun L => (MonadState.get : Hex.Groebner.Computation Workspace) >>= fun s =>
      if reducers.size + targets.size > 4294967295 then throw (.representation .index)
      else if matrix.columns.size * (context.field.width.bytes + 4) ≥ USize.size then
        throw (.representation .address)
      else if s.statistics.matrixRows + (reducers.size + targets.size) > L.matrixRows then
        throw (.exhausted .matrixRows)
      else if s.statistics.matrixEntries + entries > L.matrixEntries then
        throw (.exhausted .matrixEntries)
      else pure (⟨reducers, targets, sugars, entries, inputBytes⟩ : SymbolicMatrix.Input))
      (fun _ _ => True) := by
  refine Stable.guard (y := fun _ =>
      if reducers.size + targets.size > 4294967295 then throw (.representation .index) else
      if matrix.columns.size * (context.field.width.bytes + 4) ≥ USize.size then
        throw (.representation .address) else
      pure (⟨reducers, targets, sugars, entries, inputBytes⟩ : SymbolicMatrix.Input))
    (fun _ => { matrixRows := reducers.size + targets.size, matrixEntries := entries })
    (by repeat' stable_step) fun s L _ _ hfit => ?_
  have h1 := hfit.matrixRows
  have h2 := hfit.matrixEntries
  simp only at h1 h2
  have n1 : ¬ (s.statistics.matrixRows + (reducers.size + targets.size) > L.matrixRows) := by omega
  have n2 : ¬ (s.statistics.matrixEntries + entries > L.matrixEntries) := by omega
  show (if _ then _ else _ : Hex.Groebner.Computation SymbolicMatrix.Input).run s = _
  simp only [n1, n2, ite_false]

private theorem throw_bind {β γ : Type} (e : ComputeError) (g : β → Hex.Groebner.Computation γ) :
    (throw e >>= g : Hex.Groebner.Computation γ) = throw e := rfl

private theorem stable (context : Context) (matrix : SymbolicMatrix) (independent : Bool) :
    Stable f P (fun L => SymbolicMatrix.translate context L matrix independent) (fun _ _ => True) := by
  unfold SymbolicMatrix.translate
  simp only [throw_bind]
  refine Stable.ite (fun _ => Stable.throw (by trivial)) (fun _ => ?_)
  refine Stable.bind (Q := fun _ _ => True)
    (Stable.weaken (columnMap_stable _) (fun _ h => h) (fun _ _ _ => trivial)) fun positions => ?_
  refine Stable.bind (Q := fun _ _ => True) (rows_stable _ _ _ _ _ _) fun rs => ?_
  refine Stable.ite (fun _ => ?_) (fun _ => ?_)
  · refine Stable.bind (Q := fun _ _ => True) (Stable.pure _ fun _ _ => trivial) fun ts => ?_
    exact Stable.bind (Q := fun _ _ => True) (rows_stable _ _ _ _ _ _) fun _ => check_stable _ _ _ _ _ _ _
  · refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ => ?_
    refine Stable.bind (Q := fun _ _ => True) (Stable.pure _ fun _ _ => trivial) fun ts => ?_
    exact Stable.bind (Q := fun _ _ => True) (rows_stable _ _ _ _ _ _) fun _ => check_stable _ _ _ _ _ _ _

/-- Total entry count of rows. -/
def rowsSize (rs : List SparseRow) : Nat := (rs.map (·.size)).sum

/-- Total packed bytes of rows. -/
def rowsBytes (rs : List SparseRow) : Nat :=
  (rs.map fun r => r.columns.size + r.coefficients.size).sum

open Solve in
private theorem holds_true {α : Type} (x : Except ComputeError α × Workspace) :
    Holds x (fun _ _ => True) (fun _ _ => True) := by
  rcases x with ⟨_ | _, _⟩ <;> trivial

open Solve in
/-- The row loop of `translate` adds the entry count and bytes of the rows it appends. -/
private theorem rows_count {α : Type} (context : Context) (limits : Limits) (m : ColumnMap)
    (pol : α → Hex.Groebner.Polynomial) (sug : α → Nat) (xs : List α)
    (init : Array SparseRow × Nat × Nat × Array Nat) (s : Workspace) :
    Holds ((forIn xs init fun p b => do
        let r ← SymbolicMatrix.row context limits m (pol p)
        pure (ForInStep.yield (b.1.push r, b.2.1 + r.size,
          b.2.2.1 + r.columns.size + r.coefficients.size, b.2.2.2.push (sug p)))).run s)
      (fun out _ => ∃ rs, out.1.toList = init.1.toList ++ rs ∧ out.2.1 = init.2.1 + rowsSize rs ∧
        out.2.2.1 = init.2.2.1 + rowsBytes rs) (fun _ _ => True) := by
  induction xs generalizing init s with
  | nil => exact ⟨[], by simp, by simp [rowsSize], by simp [rowsBytes]⟩
  | cons x xs ih =>
    rw [List.forIn_cons, holds_bind, holds_bind]
    refine holds_mono (holds_true _) ?_ (fun _ _ _ => trivial)
    rintro r s1 -
    rw [holds_pure]
    refine holds_mono (ih _ s1) ?_ (fun _ _ h => h)
    rintro out s2 ⟨rs, h1, h2, h3⟩
    refine ⟨r :: rs, by simp [h1], ?_, ?_⟩
    · simp only [h2, rowsSize, List.map_cons, List.sum_cons]; omega
    · simp only [h3, rowsBytes, List.map_cons, List.sum_cons]; omega

open Solve in
/-- A successful translation counts the entries and bytes of its rows. -/
private theorem translate_counts {context : Context} {limits : Limits} {M : SymbolicMatrix}
    {independent : Bool} {s s' : Workspace} {inp : SymbolicMatrix.Input}
    (h : (SymbolicMatrix.translate context limits M independent).run s = (.ok inp, s')) :
    inp.entries = rowsSize inp.reducers.toList + rowsSize inp.targets.toList ∧
      inp.inputBytes = rowsBytes inp.reducers.toList + rowsBytes inp.targets.toList := by
  have H : Holds ((SymbolicMatrix.translate context limits M independent).run s)
      (fun inp _ => inp.entries = rowsSize inp.reducers.toList + rowsSize inp.targets.toList ∧
        inp.inputBytes = rowsBytes inp.reducers.toList + rowsBytes inp.targets.toList)
      (fun _ _ => True) := by
    unfold SymbolicMatrix.translate
    simp only [holds_bind, holds_ite, holds_throw, holds_get, holds_pure, ← Array.forIn_toList]
    split
    · trivial
    rcases hbr : (ColumnMap.build limits M.columns).run s with ⟨_ | m, s1⟩
    · trivial
    rw [holds_ok]
    refine holds_mono (rows_count context limits m (fun x : SymbolicReducer => x.polynomial)
      (fun x => x.sugar) M.reducers.toList _ s1) ?_ (fun _ _ h => h)
    rintro red s2 ⟨rs, hrs, hen, hby⟩
    simp only [List.nil_append] at hrs
    have tail : ∀ (ordered : List BasisElement) s3,
        Holds ((forIn ordered (#[], red.2.1, red.2.2.1, red.2.2.2)
            fun (p : BasisElement) (b : Array SparseRow × Nat × Nat × Array Nat) => do
            let r ← SymbolicMatrix.row context limits m p.polynomial
            pure (ForInStep.yield (b.1.push r, b.2.1 + r.size,
              b.2.2.1 + r.columns.size + r.coefficients.size, b.2.2.2.push p.sugar))).run s3)
          (fun a s' =>
            if red.1.size + a.1.size > 4294967295 then True
            else if M.columns.size * (context.field.width.bytes + 4) ≥ USize.size then True
            else if s'.statistics.matrixRows + (red.1.size + a.1.size) > limits.matrixRows then True
            else if s'.statistics.matrixEntries + a.2.1 > limits.matrixEntries then True
            else a.2.1 = rowsSize red.1.toList + rowsSize a.1.toList ∧
              a.2.2.1 = rowsBytes red.1.toList + rowsBytes a.1.toList)
          (fun _ _ => True) := by
      intro ordered s3
      refine holds_mono (rows_count context limits m (fun x : BasisElement => x.polynomial)
        (fun x => x.sugar) ordered _ s3) ?_ (fun _ _ h => h)
      rintro tg s4 ⟨ts, hts, hen', hby'⟩
      simp only [List.nil_append] at hts
      split; · trivial
      split; · trivial
      split; · trivial
      split; · trivial
      refine ⟨?_, ?_⟩
      · rw [hen', hen, hrs, hts]; simp
      · rw [hby', hby, hrs, hts]; simp
    split
    · exact tail M.targets.toList s2
    · refine holds_mono (holds_spend limits _ s2) (fun _ s3 _ => ?_) (fun _ _ _ => trivial)
      exact tail _ s3
  exact H.ok h

open Solve MatrixErrors in
/-- The facts a successful `translate` from `s` to `s'` establishes: the entry
and byte counts of its rows, `SolveErrors.translate_bounds` (frame, index and
address bounds, rows of the reducers and of a permutation of the targets,
sugars) and, from a valid symbolic matrix, `SolveErrors.translate_admissible`. -/
def Translated (context : Context) (M : SymbolicMatrix) (independent : Bool) (s : Workspace)
    (inp : SymbolicMatrix.Input) (s' : Workspace) : Prop :=
  (inp.entries = rowsSize inp.reducers.toList + rowsSize inp.targets.toList ∧
    inp.inputBytes = rowsBytes inp.reducers.toList + rowsBytes inp.targets.toList) ∧
  (M.columns.toList.Nodup →
    (∀ r ∈ M.reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ M.columns) →
    (∀ t ∈ M.targets, ∀ id ∈ Support.ids t.polynomial.support, id ∈ M.columns) →
    Frame s s' ∧ M.columns.size ≤ 4294967295 ∧
      inp.reducers.size + inp.targets.size ≤ 4294967295 ∧
      M.columns.size * (context.field.width.bytes + 4) < USize.size ∧
      List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList
        inp.reducers.toList ∧
      ∃ ordered : List BasisElement, ordered.Perm M.targets.toList ∧
        (independent = true → ordered = M.targets.toList) ∧
        List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) ordered inp.targets.toList ∧
        inp.sugars.toList = M.reducers.toList.map (·.sugar) ++ ordered.map (·.sugar)) ∧
  (Valid context s.table M →
    Admissible context.field M.columns.size inp.reducers inp.targets inp.sugars)

/-- `translate` is stable, and a successful run from a workspace satisfying `P`
establishes `Translated`. -/
theorem translate_stable (context : Context) (M : SymbolicMatrix) (independent : Bool) :
    Stable f P (fun L => SymbolicMatrix.translate context L M independent) (fun inp s' => ∃ s, P s ∧
      Translated context M independent s inp s') :=
  ((stable (P := P) context M independent).and_run (R := Translated context M independent)
    fun _ _ _ _ _ _ h => ⟨translate_counts h,
      fun hnd hred htar => SolveErrors.translate_bounds h hnd hred htar,
      fun hM => SolveErrors.translate_admissible h hM⟩).weaken (fun _ h => h) fun _ _ h => h.2

/--
info: '_private.HexGroebnerTheory.Refines.Settle.Index.Translate.0.HexGroebnerTheory.Refines.Settle.translate_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms translate_stable

end HexGroebnerTheory.Refines.Settle
