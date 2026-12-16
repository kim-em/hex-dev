/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Symbolic
import all HexGroebner.Runtime
import all HexGroebner.Elimination
public import HexGroebner.Symbolic
public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebnerTheory.Refines.Thresholds.Lift
public import HexGroebnerTheory.Refines.Independence.Eliminate
public import HexGroebnerTheory.Refines.Dispatch
public import HexGroebnerTheory.Refines.Solve.Pivots
import all HexGroebnerTheory.Refines.Solve.Errors

/-!
# Stable matrix-kernel calls of a symbolic solve

`SymbolicMatrix.solve` translates a symbolic matrix, runs the matrix kernel
within the remaining parent allowances (`block`), optionally back-substitutes
among the new pivots (`SymbolicMatrix.interreduce`, itself one more kernel
call) and decodes the rows. This file proves the kernel calls `Stable`: for
every projected input, above an explicit requirement (`kernelNeed`, from the
kernel threshold lifted through `matrixLimits`) the call returns the result of
any successful run, whatever the allowances, and its counters grow within the
requirement.

* `block_stable`: a generic kernel call that settles above its threshold.
* `pivots_stable`, `remainders_stable`: the kernel calls of `eliminate` and
  `reduce`.
* `interreduce_stable`: back-substitution.
-/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner

/-- One matrix-kernel call within the remaining parent allowances, as `solve` and
`interreduce` make it. `K native limits` is the kernel's result and statistics;
`shape` holds the rows whose shape selects delayed reduction. -/
def block {X : Type} (K : Bool → MatrixLimits → Except MatrixError X × MatrixStats)
    (L : Limits) (columns : Nat) (shape : Array SparseRow)
    (entries inputBytes rows targets : Nat) : Hex.Groebner.Computation X := do
  let s ← get
  let ml ← SymbolicMatrix.matrixLimits L columns shape entries inputBytes
  set { s with statistics := (s.statistics.recordMatrix (K L.nativeRows ml).2
    (inputBytes := inputBytes) (rows := rows) (targets := targets)) }
  SymbolicMatrix.matrixOutcome (K L.nativeRows ml).1

/-- The joint-elimination kernel of `solve`, returning the target pivots. -/
def pivotKernel (field : PrimeField) (columns : Nat) (inp : SymbolicMatrix.Input) (native : Bool)
    (ml : MatrixLimits) : Except MatrixError (Array (SparseRow × UInt64 × Nat)) × MatrixStats :=
  ((eliminateWith field ml columns inp.reducers inp.targets false inp.sugars native).result.map
    (fun e => e.rows.filterMap fun r =>
      if r.fromTarget then some (r.row, r.multiplier, r.sugar) else none),
   (eliminateWith field ml columns inp.reducers inp.targets false inp.sugars native).stats)

/-- The independent-reduction kernel of `solve`, returning one remainder per target. -/
def remainderKernel (field : PrimeField) (columns : Nat) (inp : SymbolicMatrix.Input)
    (native : Bool) (ml : MatrixLimits) :
    Except MatrixError (Array (SparseRow × UInt64 × Nat)) × MatrixStats :=
  ((reduceRowsWith field ml columns inp.reducers inp.targets false inp.sugars native).result.map
    (fun e => e.rows.map fun r => (r.row, (1 : UInt64), r.sugar)),
   (reduceRowsWith field ml columns inp.reducers inp.targets false inp.sugars native).stats)

/-- The rest of a solve after the kernel call. -/
def finishRows (context : Context) (L : Limits) (M : SymbolicMatrix) (monic independent : Bool)
    (rows : Array (SparseRow × UInt64 × Nat)) : Hex.Groebner.Computation (Array BasisElement) := do
  let skip := independent || !monic || rows.size < 2 ||
    SymbolicMatrix.unitPivot (← get).table M.columns (rows.back?.map (·.1) |>.getD {})
  let rows ← if skip then pure rows else SymbolicMatrix.interreduce context L M.columns.size rows
  let mut output := #[]
  for (row,multiplier,sugar) in rows do
    output := output.push (← SymbolicMatrix.decode context L M.columns row multiplier sugar monic)
  return output

theorem eliminate_eq (context : Context) (L : Limits) (M : SymbolicMatrix) (monic : Bool) :
    SymbolicMatrix.eliminate context L M monic = (do
      let inp ← SymbolicMatrix.translate context L M false
      let rows ← block (pivotKernel context.field M.columns.size inp) L M.columns.size inp.reducers
        inp.entries inp.inputBytes (inp.reducers.size + inp.targets.size) inp.targets.size
      finishRows context L M monic false rows) := by
  unfold SymbolicMatrix.eliminate SymbolicMatrix.solve block pivotKernel finishRows
  simp only [Bool.false_eq_true, ite_false, bind_assoc]

theorem reduce_eq (context : Context) (L : Limits) (M : SymbolicMatrix) :
    SymbolicMatrix.reduce context L M = (do
      let inp ← SymbolicMatrix.translate context L M true
      let rows ← block (remainderKernel context.field M.columns.size inp) L M.columns.size
        inp.reducers inp.entries inp.inputBytes (inp.reducers.size + inp.targets.size)
        inp.targets.size
      finishRows context L M false true rows) := by
  unfold SymbolicMatrix.reduce SymbolicMatrix.solve block remainderKernel finishRows
  simp only [ite_true, bind_assoc]

/-- A kernel settles on a shape: above its threshold it succeeds within the
threshold, on either route. -/
def Settles {X : Type} (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (K : Bool → MatrixLimits → Except MatrixError X × MatrixStats) : Prop :=
  ∀ native limits, Thresholds.Exceeds limits (Thresholds.threshold field columns reducers targets) →
    (∃ x, (K native limits).1 = .ok x) ∧
    Thresholds.Fits (Thresholds.threshold field columns reducers targets) (K native limits).2 {}

/-- The F4 requirement of one kernel call. -/
def kernelNeed (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow) : Need :=
  let c := Thresholds.charge field columns reducers targets
  { work := c.work, packedBytes := c.packedBytes, monomials := columns,
    matrixEntries := c.matrixEntries, matrixRows := c.matrixRows }

theorem block_run {X : Type} (K : Bool → MatrixLimits → Except MatrixError X × MatrixStats)
    (L : Limits) (C : Nat) (shape : Array SparseRow) (entries inputBytes rows targets : Nat)
    (s : Workspace) :
    (block K L C shape entries inputBytes rows targets).run s =
      (SymbolicMatrix.matrixOutcome
        (K L.nativeRows (Thresholds.limitsAt L C shape entries inputBytes s)).1).run
        { s with statistics := (s.statistics.recordMatrix
          (K L.nativeRows (Thresholds.limitsAt L C shape entries inputBytes s)).2
          (inputBytes := inputBytes) (rows := rows) (targets := targets)) } := rfl

theorem outcome_ok {α : Type} (a : α) (s : Workspace) :
    (SymbolicMatrix.matrixOutcome (.ok a : Except MatrixError α)).run s = (.ok a, s) := rfl

/-- A kernel call that settles on an admissible shape is stable: it returns
the result of any successful run, its counters grow within `kernelNeed`, and
every successful result satisfies `R`. -/
theorem block_stable {X : Type} (K : Bool → MatrixLimits → Except MatrixError X × MatrixStats)
    (field : PrimeField) (f : Flags) (C : Nat) (reducers targets : Array SparseRow)
    {shape : Array SparseRow} (entries inputBytes rows targets' : Nat)
    (hok : Settles field C reducers targets K)
    (hsame : ∀ n l₁ l₂ x₁ x₂, (K n l₁).1 = .ok x₁ → (K n l₂).1 = .ok x₂ → x₁ = x₂)
    (hrows : rows = reducers.size + targets.size)
    (hE : entries = Thresholds.entries reducers targets)
    (hB : Thresholds.entries reducers targets * (4 + field.width.bytes) ≤ inputBytes)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s')
    {R : X → Prop} (hR : ∀ n l x, (K n l).1 = .ok x → R x) :
    Stable f P (fun L => block K L C shape entries inputBytes rows targets')
      (fun x s' => P s' ∧ R x) := by
  intro v
  have h₀ := (hok f.nativeRows (Thresholds.threshold field C reducers targets)
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).1
  refine ⟨kernelNeed field C reducers targets, .ok (Classical.choose h₀, v),
    fun s hv hs L hL hc => ?_⟩
  have hfl : L.nativeRows = f.nativeRows := by rw [← hL]; rfl
  have hadm : Thresholds.Admits L s C (Thresholds.charge field C reducers targets) :=
    ⟨hc.monomials, hc.work, hc.matrixEntries, hc.matrixRows, hc.packedBytes⟩
  have hdom := Thresholds.limitsAt_dominates field L C reducers targets shape entries inputBytes
    s hE hB hadm
  obtain ⟨⟨x, hx⟩, hfit⟩ := hok L.nativeRows _ hdom
  have heq : x = Classical.choose h₀ :=
    hsame _ _ _ _ _ hx (by rw [hfl]; exact Classical.choose_spec h₀)
  have hrec := Thresholds.record_le field C reducers targets s.statistics
    (K L.nativeRows (Thresholds.limitsAt L C shape entries inputBytes s)).2 inputBytes
    targets' hB hfit
  subst hrows
  rw [block_run]
  simp only [hx, outcome_ok]
  refine ⟨by rw [heq], by rw [← hv]; rfl, ?_, hP s _ rfl rfl hs, heq ▸ hR _ _ _ hx⟩
  obtain ⟨h1, h2, h3, h4⟩ := hrec
  constructor <;>
    simp only [packedUsage, kernelNeed, Thresholds.charge, Statistics.recordMatrix] at * <;> omega

/-- The matrix kernel succeeds above the threshold, on both routes and in both
modes, within it. -/
def KernelOk (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (sugars : Array Nat) : Prop :=
  ∀ (limits : MatrixLimits) (native independent : Bool),
    Thresholds.Exceeds limits (Thresholds.threshold field columns reducers targets) →
    (∃ v, (Elimination.run field limits columns reducers targets false sugars native
      independent).result = .ok v) ∧
    Thresholds.Fits (Thresholds.threshold field columns reducers targets)
      (Elimination.run field limits columns reducers targets false sugars native
        independent).stats {}

theorem KernelOk.eliminate {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {sugars : Array Nat} (h : KernelOk field columns reducers targets sugars)
    (limits : MatrixLimits) (native : Bool)
    (hl : Thresholds.Exceeds limits (Thresholds.threshold field columns reducers targets)) :
    (∃ v, (eliminateWith field limits columns reducers targets false sugars native).result =
      .ok v) ∧
    Thresholds.Fits (Thresholds.threshold field columns reducers targets)
      (eliminateWith field limits columns reducers targets false sugars native).stats {} := by
  obtain ⟨⟨v, hv⟩, hfit⟩ := h limits native false hl
  exact ⟨⟨v.1, by simp only [eliminateWith, hv, Except.map]⟩, hfit⟩

theorem KernelOk.reduce {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {sugars : Array Nat} (h : KernelOk field columns reducers targets sugars)
    (limits : MatrixLimits) (native : Bool)
    (hl : Thresholds.Exceeds limits (Thresholds.threshold field columns reducers targets)) :
    (∃ v, (reduceRowsWith field limits columns reducers targets false sugars native).result =
      .ok v) ∧
    Thresholds.Fits (Thresholds.threshold field columns reducers targets)
      (reduceRowsWith field limits columns reducers targets false sugars native).stats {} := by
  obtain ⟨⟨v, hv⟩, hfit⟩ := h limits native true hl
  exact ⟨⟨⟨v.2, v.1.trace⟩, by simp only [reduceRowsWith, hv, Except.map]⟩, hfit⟩

open Solve Elimination Independence in
/-- The joint-elimination kernel call of `solve` is stable; its rows are the
target pivots of an echelon form of the input. -/
theorem pivots_stable (context : Context) (f : Flags) (C : Nat) (inp : SymbolicMatrix.Input)
    (hok : KernelOk context.field C inp.reducers inp.targets inp.sugars)
    (hE : inp.entries = Thresholds.entries inp.reducers inp.targets)
    (hB : Thresholds.entries inp.reducers inp.targets * (4 + context.field.width.bytes) ≤
      inp.inputBytes)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => block (pivotKernel context.field C inp) L C inp.reducers inp.entries
        inp.inputBytes (inp.reducers.size + inp.targets.size) inp.targets.size)
      (fun rows s' => P s' ∧ ∃ E, EchelonSpec context.field C inp.reducers inp.targets E ∧
        rows = targetRows E) := by
  refine block_stable _ context.field f C inp.reducers inp.targets _ _ _ _ ?_ ?_ rfl hE hB hP ?_
  · intro n l hl
    obtain ⟨⟨e, he⟩, hfit⟩ := hok.eliminate l n hl
    exact ⟨⟨_, by simp only [pivotKernel, he, Except.map]; rfl⟩, hfit⟩
  · intro n l₁ l₂ x₁ x₂ h₁ h₂
    simp only [pivotKernel] at h₁ h₂
    cases he₁ : (eliminateWith context.field l₁ C inp.reducers inp.targets false inp.sugars n).result <;>
      cases he₂ : (eliminateWith context.field l₂ C inp.reducers inp.targets false inp.sugars n).result <;>
      simp only [he₁, he₂, Except.map, reduceCtorEq, Except.ok.injEq] at h₁ h₂
    rw [← h₁, ← h₂, eliminateWith_same _ _ _ _ _ _ _ _ he₁ he₂]
  · intro n l x hx
    simp only [pivotKernel] at hx
    cases he : (eliminateWith context.field l C inp.reducers inp.targets false inp.sugars n).result <;>
      simp only [he, Except.map, reduceCtorEq, Except.ok.injEq] at hx
    exact ⟨_, eliminateWith_spec _ _ _ _ _ _ _ _ he, hx.symm⟩

open Solve Elimination Independence in
/-- The independent-reduction kernel call of `solve` is stable; its rows are
the remainders of the targets, each with scalar one. -/
theorem remainders_stable (context : Context) (f : Flags) (C : Nat) (inp : SymbolicMatrix.Input)
    (hok : KernelOk context.field C inp.reducers inp.targets inp.sugars)
    (hE : inp.entries = Thresholds.entries inp.reducers inp.targets)
    (hB : Thresholds.entries inp.reducers inp.targets * (4 + context.field.width.bytes) ≤
      inp.inputBytes)
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => block (remainderKernel context.field C inp) L C inp.reducers inp.entries
        inp.inputBytes (inp.reducers.size + inp.targets.size) inp.targets.size)
      (fun rows s' => P s' ∧ ∃ R : Remainders,
        RemainderSpec context.field C inp.reducers inp.targets R.rows ∧
        rows = R.rows.map fun r => (r.row, (1 : UInt64), r.sugar)) := by
  refine block_stable _ context.field f C inp.reducers inp.targets _ _ _ _ ?_ ?_ rfl hE hB hP ?_
  · intro n l hl
    obtain ⟨⟨e, he⟩, hfit⟩ := hok.reduce l n hl
    exact ⟨⟨_, by simp only [remainderKernel, he, Except.map]; rfl⟩, hfit⟩
  · intro n l₁ l₂ x₁ x₂ h₁ h₂
    simp only [remainderKernel] at h₁ h₂
    cases he₁ : (reduceRowsWith context.field l₁ C inp.reducers inp.targets false inp.sugars n).result <;>
      cases he₂ : (reduceRowsWith context.field l₂ C inp.reducers inp.targets false inp.sugars n).result <;>
      simp only [he₁, he₂, Except.map, reduceCtorEq, Except.ok.injEq] at h₁ h₂
    rw [← h₁, ← h₂, reduceRowsWith_same _ _ _ _ _ _ _ _ he₁ he₂]
  · intro n l x hx
    simp only [remainderKernel] at hx
    cases he : (reduceRowsWith context.field l C inp.reducers inp.targets false inp.sugars n).result <;>
      simp only [he, Except.map, reduceCtorEq, Except.ok.injEq] at hx
    exact ⟨_, (reduceRowsWith_spec _ _ _ _ _ _ _ _ he).1, hx.symm⟩

/-! ## Back-substitution -/

/-- `interreduce` after its work charge. -/
def backBody (context : Context) (limits : Limits) (columns : Nat)
    (rows : Array (SparseRow × UInt64 × Nat)) :
    Hex.Groebner.Computation (Array (SparseRow × UInt64 × Nat)) := do
  let targets := rows.reverse
  let entries := targets.foldl (fun n (row, _, _) => n + row.size) 0
  let inputBytes := targets.foldl (fun n (row, _, _) => n + row.columns.size + row.coefficients.size) 0
  let s ← get
  if s.statistics.matrixRows + targets.size > limits.matrixRows then throw (.exhausted .matrixRows)
  if s.statistics.matrixEntries + entries > limits.matrixEntries then
    throw (.exhausted .matrixEntries)
  let outcome := eliminateWith context.field
    (← SymbolicMatrix.matrixLimits limits columns (targets.map (·.1)) entries inputBytes) columns
    #[] (targets.map (·.1)) false (targets.map (·.2.2)) limits.nativeRows
  set { s with statistics := (s.statistics.recordMatrix outcome.stats
    (inputBytes := inputBytes) (rows := targets.size) (targets := targets.size)) }
  let echelon ← SymbolicMatrix.matrixOutcome outcome.result
  if echelon.rows.size != rows.size then throw (.matrix .dimensions)
  return (rows.zip echelon.rows).map fun ((_, multiplier, _), r) => (r.row, multiplier, r.sugar)

theorem interreduce_eq (context : Context) (limits : Limits) (columns : Nat)
    (rows : Array (SparseRow × UInt64 × Nat)) :
    SymbolicMatrix.interreduce context limits columns rows =
      (Computation.spend limits rows.size >>= fun _ => backBody context limits columns rows) := rfl

/-- The back-substitution kernel: the new pivots as targets, without reducers. -/
def backKernel (field : PrimeField) (columns : Nat) (targets : Array (SparseRow × UInt64 × Nat))
    (native : Bool) (ml : MatrixLimits) : Except MatrixError Echelon × MatrixStats :=
  ((eliminateWith field ml columns #[] (targets.map (·.1)) false (targets.map (·.2.2)) native).result,
   (eliminateWith field ml columns #[] (targets.map (·.1)) false (targets.map (·.2.2)) native).stats)

/-- Entries of the rows of solver rows. -/
def rowEntries (rows : Array (SparseRow × UInt64 × Nat)) : Nat :=
  rows.foldl (fun n (row, _, _) => n + row.size) 0

/-- Payload bytes of the rows of solver rows. -/
def rowBytes (rows : Array (SparseRow × UInt64 × Nat)) : Nat :=
  rows.foldl (fun n (row, _, _) => n + row.columns.size + row.coefficients.size) 0

/-- Back-substitution once its counter checks have passed. -/
def back (context : Context) (limits : Limits) (columns : Nat)
    (rows : Array (SparseRow × UInt64 × Nat)) :
    Hex.Groebner.Computation (Array (SparseRow × UInt64 × Nat)) := do
  let echelon ← block (backKernel context.field columns rows.reverse) limits columns
    (rows.reverse.map (·.1)) (rowEntries rows.reverse) (rowBytes rows.reverse) rows.reverse.size rows.reverse.size
  if echelon.rows.size != rows.size then throw (.matrix .dimensions)
  return (rows.zip echelon.rows).map fun ((_, multiplier, _), r) => (r.row, multiplier, r.sugar)

theorem run_get_bind {α : Type} (g : Workspace → Hex.Groebner.Computation α) (s : Workspace) :
    (get >>= g).run s = (g s).run s := rfl

theorem backBody_run (context : Context) (limits : Limits) (columns : Nat)
    (rows : Array (SparseRow × UInt64 × Nat)) (s : Workspace)
    (hr : s.statistics.matrixRows + rows.size ≤ limits.matrixRows)
    (he : s.statistics.matrixEntries + rowEntries rows.reverse ≤ limits.matrixEntries) :
    (backBody context limits columns rows).run s = (back context limits columns rows).run s := by
  have hr' : ¬ s.statistics.matrixRows + rows.reverse.size > limits.matrixRows := by
    simp only [Array.size_reverse]; omega
  have he' : ¬ s.statistics.matrixEntries + rowEntries rows.reverse > limits.matrixEntries := by
    omega
  unfold backBody back block backKernel
  simp only [bind_assoc]
  rw [run_get_bind, run_get_bind]
  simp only [rowEntries] at he'
  simp only [rowEntries, rowBytes, hr', he', ite_false]

theorem foldl_add {α : Type} (l : List α) (g : α → Nat) (k : Nat) :
    l.foldl (fun n x => n + g x) k = k + (l.map g).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sum_getElem! (l : List SparseRow) :
    ∑ i ∈ Finset.range l.length, (l[i]!).size = (l.map SparseRow.size).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, Finset.sum_range_succ']; simp at ih ⊢; omega

theorem entries_nil (T : Array SparseRow) :
    Thresholds.entries #[] T = (T.toList.map SparseRow.size).sum := by
  rcases T with ⟨l⟩
  simp only [Thresholds.entries, Thresholds.rest, Thresholds.entriesOf,
    Elimination.inputRow, List.size_toArray, ← Finset.range_eq_Ico]
  simpa using sum_getElem! l

theorem rowEntries_eq (rows : Array (SparseRow × UInt64 × Nat)) :
    rowEntries rows = Thresholds.entries #[] (rows.map (·.1)) := by
  rw [entries_nil, rowEntries, ← Array.foldl_toList]
  exact (foldl_add rows.toList (fun x => x.1.size) 0).trans (by simp [Function.comp_def])

theorem rowBytes_eq {field : PrimeField} {C : Nat} (rows : Array (SparseRow × UInt64 × Nat))
    (h : ∀ x ∈ rows, Rows.RowValid field C x.1) :
    rowBytes rows = rowEntries rows * (4 + field.width.bytes) := by
  rw [rowBytes, rowEntries, ← Array.foldl_toList, ← Array.foldl_toList]
  have h' : ∀ x ∈ rows.toList, Rows.RowValid field C x.1 := fun x hx => h x (by simpa using hx)
  generalize rows.toList = l at h'
  have key : ∀ k₁ k₂, k₁ = k₂ * (4 + field.width.bytes) →
      l.foldl (fun n (x : SparseRow × UInt64 × Nat) => n + x.1.columns.size + x.1.coefficients.size) k₁ =
        l.foldl (fun n (x : SparseRow × UInt64 × Nat) => n + x.1.size) k₂ * (4 + field.width.bytes) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro k₁ k₂ hk
      simp only [List.foldl_cons]
      have ha := h' a (by simp)
      refine ih (fun x hx => h' x (by simp [hx])) _ _ ?_
      rw [ha.columns_size, ha.coefficients_size, hk]
      simp only [Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_comm a.1.size 4]
      omega
  exact key 0 0 (by simp)

open Solve Elimination Independence Rows in
/-- Back-substitution among valid monic pivots in increasing leading column is
stable: its rows are the back-substituted rows of an echelon form with one
row per pivot, whatever the allowances above the requirement. -/
theorem interreduce_stable (context : Context) (f : Flags) (C : Nat)
    (rows : Array (SparseRow × UInt64 × Nat))
    (hvalid : ∀ x ∈ rows, RowValid context.field C x.1) (hmonic : ∀ x ∈ rows, Monic context.field x.1)
    (hsorted : rows.toList.Pairwise fun a b => lead a.1 < lead b.1)
    (hok : KernelOk context.field C #[] (rows.reverse.map (·.1)) (rows.reverse.map (·.2.2)))
    {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f P (fun L => SymbolicMatrix.interreduce context L C rows)
      (fun out s' => P s' ∧ ∃ E, EchelonSpec context.field C #[] (rows.reverse.map (·.1)) E ∧
        E.rows.size = rows.size ∧ out = backRows rows E) := by
  have hs := List.pairwise_iff_getElem.mp hsorted
  set T := rows.reverse.map (·.1) with hT
  have hrev : ∀ x ∈ rows.reverse, RowValid context.field C x.1 :=
    fun x hx => hvalid x (Array.mem_reverse.mp hx)
  have htv : ∀ t ∈ T, RowValid context.field C t ∧ 0 < t.size := by
    intro t ht
    simp only [hT, Array.mem_map, Array.mem_reverse] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact ⟨hvalid x hx, (hmonic x hx).1⟩
  have hlead : ∀ i j (hi : i < T.size) (hj : j < T.size),
      lead T[i] = lead T[j] → i = j := by
    intro i j hi hj he
    have hn : T.size = rows.size := by simp [hT]
    simp only [hT, Array.getElem_map, Array.getElem_reverse] at he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hs (rows.size - 1 - j) (rows.size - 1 - i) (by simp; omega) (by simp; omega) (by omega)
      simp only [Array.getElem_toList] at this
      omega
    · have := hs (rows.size - 1 - i) (rows.size - 1 - j) (by simp; omega) (by simp; omega) (by omega)
      simp only [Array.getElem_toList] at this
      omega
  have hfun : (fun L => SymbolicMatrix.interreduce context L C rows) =
      fun L => Computation.spend L rows.size >>= fun _ => backBody context L C rows :=
    funext fun L => interreduce_eq context L C rows
  rw [hfun]
  refine Stable.bind (Stable.spend (Q := fun _ s => P s) rows.size
    (fun s hs => hP s _ rfl rfl hs)) fun _ => ?_
  refine Stable.guard (fun _ => { matrixRows := rows.size, matrixEntries := rowEntries rows.reverse })
    (y := fun L => back context L C rows) ?_
    (fun s L _ _ hc => backBody_run context L C rows s hc.matrixRows hc.matrixEntries)
  refine Stable.bind (block_stable (backKernel context.field C rows.reverse) context.field f C #[] T
    _ _ _ _ ?_ ?_ (by simp [hT]) (rowEntries_eq _) ?_ hP (R := fun E => EchelonSpec context.field C #[] T E)
    ?_) fun E => ?_
  · intro n l hl
    exact hok.eliminate l n hl
  · intro n l₁ l₂ x₁ x₂ h₁ h₂
    exact eliminateWith_same _ _ _ _ _ _ _ _ h₁ h₂
  · rw [rowBytes_eq _ hrev, rowEntries_eq]
  · intro n l x hx
    exact eliminateWith_spec _ _ _ _ _ _ _ _ hx
  by_cases hE : EchelonSpec context.field C #[] T E
  · have hsize : E.rows.size = rows.size := by
      rw [SolveErrors.echelon_size_eq hE htv hlead]; simp [hT]
    have hb : (E.rows.size != rows.size) = false := by simp [hsize]
    simp only [hb, Bool.false_eq_true, ite_false]
    exact Stable.pure _ fun s hs => ⟨hs.1, E, hs.2, hsize, rfl⟩
  · intro v
    exact ⟨{}, .ok (#[], v), fun s _ hs => absurd hs.2 hE⟩

open Solve Rows in
/-- The back-substitution input of valid monic pivots in increasing leading
column is admissible. -/
theorem back_admissible {field : PrimeField} {C : Nat}
    {rows : Array (SparseRow × UInt64 × Nat)} (hcols : C ≤ 4294967295)
    (hspace : C * (field.width.bytes + 4) < USize.size)
    (hvalid : ∀ x ∈ rows, RowValid field C x.1) (hmonic : ∀ x ∈ rows, Monic field x.1)
    (hsorted : rows.toList.Pairwise fun a b => lead a.1 < lead b.1) :
    MatrixErrors.Admissible field C #[] (rows.reverse.map (·.1)) (rows.reverse.map (·.2.2)) := by
  have hsz := SolveErrors.size_le_columns hvalid hmonic hsorted
  exact ⟨hcols, by simp; omega, hspace, Or.inr (by simp), fun r hr => by simp at hr,
    fun t ht => by
      simp only [Array.mem_map, Array.mem_reverse] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      exact hvalid x hx⟩

end HexGroebnerTheory.Refines.Settle
