/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Reducer
public import HexGroebner.ColumnMap
public import HexGroebner.NativeRows
public import HexGroebner.ReducerCache
public import HexGroebner.NativeSignature
public import HexGroebner.NativeDecode
import all HexGroebner.Runtime
import all HexGroebner.ColumnMap

public section

/-! F4 symbolic preprocessing closes the selected supports under multiplied
reducers, assigns decreasing monomial columns once, then calls the packed
Macaulay kernel. Reducer search uses a basis-specific divisibility trie. -/

namespace Hex.Groebner
open Computation

/-- Exact monomial column map and symbolic rows of one Macaulay matrix. -/
structure SymbolicMatrix where
  columns : Array Nat
  reducers : Array SymbolicReducer
  targets : Array BasisElement
  cache : ReducerCache := .empty
  /-- The basis index of the reducer of each reducer leading monomial. -/
  choices : Std.HashMap Nat Nat := {}

namespace SymbolicMatrix

/-- Close every selected term under the required reducers. A monomial is queued
once and has at most one chosen reducer. Multiplication can extend the arena and
trigger checked exponent widening, without invalidating any existing identifier.
Optional initial reducers are nonzero basis multiples with distinct leading IDs;
their source indices and multipliers must refer to this basis/arena, and each
payload must equal that multiplier times its source basis polynomial. A
nonempty `cache` must likewise come from this workspace: its products are
returned on a hit without re-reading their exponents (`ReducerCache.multiply`).
These are trusted internal preconditions; complete certificate replay
independently checks the resulting derivations. `choices` are earlier reducer choices over a
prefix of this basis, reused by `ReducerIndex.choose` while they still divide.
With `record`, the returned `choices` extend them by the leading monomial of every
reducer, charging for a copy of the incoming map; otherwise none are returned. -/
def prepareWith (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (targets : Array BasisElement)
    (cache : ReducerCache := .empty) (initial : Array SymbolicReducer := #[])
    (choices : Std.HashMap Nat Nat := {}) (record := false) :
    Computation SymbolicMatrix := do
  let mut cache := cache
  resetSupport limits
  let mut closed : Std.HashSet Nat := {}
  let seeded := !initial.isEmpty
  for reducer in initial do
    let p := reducer.polynomial
    if p.size == 0 || closed.contains (p.monomial 0) then throw (.matrix .dimensions)
    closed := closed.insert (p.monomial 0)
    spend limits (p.size + 1)
    queueSupport limits p.support
  for target in targets do
    let p := target.polynomial
    spend limits p.size
    queueSupport limits p.support
  let mut cursor := 0
  let mut reducers := initial
  for _ in [:limits.monomials] do
    if cursor ≥ (← get).support.queue.size then break
    let monomial := (← get).support.queue[cursor]!
    cursor := cursor + 1
    if seeded && closed.contains monomial then continue
    if let some reducer ← index.choose context limits basis choices monomial then
      let g := basis[reducer]!.polynomial
      let multiplier ← combine limits .quotient monomial (g.monomial 0)
      let (p, nextCache) ← cache.multiply context limits g multiplier
      cache := nextCache
      reducers := reducers.push ⟨reducer, multiplier, p,
        basis[reducer]!.sugar + (← get).table.degree multiplier⟩
      spend limits p.size
      queueSupport limits p.support
  if cursor < (← get).support.queue.size then throw (.exhausted .monomials)
  let columns ← sortSupport context limits
  spend limits (if record then choices.size + reducers.size else 0)
  let choices := if record then
    reducers.foldl (fun m r => m.insert (r.polynomial.monomial 0) r.basis) choices else {}
  return ⟨columns, reducers, targets, cache, choices⟩

/-- Build a basis-specific reducer index and close the selected supports.
Call `prepareWith` when the immutable basis index can be reused. -/
def prepare (context : Context) (limits : Limits) (basis : Array BasisElement)
    (targets : Array BasisElement) : Computation SymbolicMatrix := do
  prepareWith context limits (← ReducerIndex.build context limits basis) basis targets

private def row (_context : Context) (limits : Limits) (positions : ColumnMap)
    (p : Polynomial) : Computation SparseRow := do
  spend limits (p.size * positions.lookupCost)
  allocate limits p.support.size
  let some columns := positions.encode p.support limits.nativeRows |
    throw (.representation .index)
  return ⟨columns, p.coefficients⟩

/-- The reducer loop of `translate`: one `row` per reducer, in order, with the
entry count, input payload bytes and sugars it accumulates. -/
private def reducerLoop (context : Context) (limits : Limits) (positions : ColumnMap)
    (reducers : Array SymbolicReducer) : Computation (Array SparseRow × Nat × Nat × Array Nat) := do
  let mut rows := #[]
  let mut entries := 0
  let mut inputBytes := 0
  let mut sugars := #[]
  for r in reducers do
    sugars := sugars.push r.sugar
    let r ← row context limits positions r.polynomial
    entries := entries + r.size
    inputBytes := inputBytes + r.columns.size + r.coefficients.size
    rows := rows.push r
  return (rows, entries, inputBytes, sugars)

/-- `reducerLoop` with one native call for a packed column map: when every
support encodes and the summed charges fit, they are made at once; otherwise
the loop runs. -/
private def reducerRows (context : Context) (limits : Limits) (positions : ColumnMap)
    (reducers : Array SymbolicReducer) : Computation (Array SparseRow × Nat × Nat × Array Nat) :=
  match limits.nativeRows, positions with
  | true, .packed ps =>
    match RowBatch.remap ps reducers with
    | some b => do
      let s ← get
      if s.statistics.work + b.terms ≤ limits.work ∧
          s.statistics.allocatedBytes + b.bytes + s.table.bytes ≤ limits.packedBytes ∧
          b.bytes < USize.size then
        set { s with statistics.work := s.statistics.work + b.terms,
                     statistics.allocatedBytes := s.statistics.allocatedBytes + b.bytes }
        return (b.rows, b.entries, b.inputBytes, b.sugars)
      else reducerLoop context limits positions reducers
    | none => reducerLoop context limits positions reducers
  | _, _ => reducerLoop context limits positions reducers

structure Input where
  reducers : Array SparseRow
  targets : Array SparseRow
  sugars : Array Nat
  entries : Nat
  inputBytes : Nat

def translate (context : Context) (limits : Limits) (matrix : SymbolicMatrix)
    (independent : Bool := false) : Computation Input := do
  if matrix.columns.size > 4294967295 then throw (.representation .index)
  let positions ← ColumnMap.build limits matrix.columns
  let mut reducers := #[]
  let mut targets := #[]
  let mut entries := 0
  let mut inputBytes := 0
  let mut sugars := #[]
  for r in matrix.reducers do
    sugars := sugars.push r.sugar
    let r ← row context limits positions r.polynomial
    entries := entries + r.size
    inputBytes := inputBytes + r.columns.size + r.coefficients.size
    reducers := reducers.push r
  let orderedTargets ← if independent || matrix.targets.size ≤ 1 then pure matrix.targets else do
    spend limits (2 * matrix.targets.size * (matrix.targets.size + 1).log2 * positions.lookupCost)
    pure ((matrix.targets.toList.mergeSort
      (fun a b =>
        let x := a.polynomial
        let y := b.polynomial
        let left := if x.size == 0 then matrix.columns.size else positions.getD (x.monomial 0) matrix.columns.size
        let right := if y.size == 0 then matrix.columns.size else positions.getD (y.monomial 0) matrix.columns.size
        left > right || (left == right && x.size ≤ y.size))).toArray)
  for p in orderedTargets do
    sugars := sugars.push p.sugar
    let r ← row context limits positions p.polynomial
    entries := entries + r.size
    inputBytes := inputBytes + r.columns.size + r.coefficients.size
    targets := targets.push r
  let s ← get
  let rows := reducers.size + targets.size
  if rows > 4294967295 then throw (.representation .index)
  if matrix.columns.size * (context.field.width.bytes + 4) ≥ USize.size then
    throw (.representation .address)
  if s.statistics.matrixRows + rows > limits.matrixRows then throw (.exhausted .matrixRows)
  if s.statistics.matrixEntries + entries > limits.matrixEntries then
    throw (.exhausted .matrixEntries)
  return ⟨reducers,targets,sugars,entries,inputBytes⟩

/-- `translate` with its reducer rows from `rowsOf`. -/
private def translateWith (context : Context) (limits : Limits) (matrix : SymbolicMatrix)
    (independent : Bool)
    (rowsOf : ColumnMap → Computation (Array SparseRow × Nat × Nat × Array Nat)) :
    Computation Input := do
  if matrix.columns.size > 4294967295 then throw (.representation .index)
  let positions ← ColumnMap.build limits matrix.columns
  let (reducers, entries₀, inputBytes₀, sugars₀) ← rowsOf positions
  let mut targets := #[]
  let mut entries := entries₀
  let mut inputBytes := inputBytes₀
  let mut sugars := sugars₀
  let orderedTargets ← if independent || matrix.targets.size ≤ 1 then pure matrix.targets else do
    spend limits (2 * matrix.targets.size * (matrix.targets.size + 1).log2 * positions.lookupCost)
    pure ((matrix.targets.toList.mergeSort
      (fun a b =>
        let x := a.polynomial
        let y := b.polynomial
        let left := if x.size == 0 then matrix.columns.size else positions.getD (x.monomial 0) matrix.columns.size
        let right := if y.size == 0 then matrix.columns.size else positions.getD (y.monomial 0) matrix.columns.size
        left > right || (left == right && x.size ≤ y.size))).toArray)
  for p in orderedTargets do
    sugars := sugars.push p.sugar
    let r ← row context limits positions p.polynomial
    entries := entries + r.size
    inputBytes := inputBytes + r.columns.size + r.coefficients.size
    targets := targets.push r
  let s ← get
  let rows := reducers.size + targets.size
  if rows > 4294967295 then throw (.representation .index)
  if matrix.columns.size * (context.field.width.bytes + 4) ≥ USize.size then
    throw (.representation .address)
  if s.statistics.matrixRows + rows > limits.matrixRows then throw (.exhausted .matrixRows)
  if s.statistics.matrixEntries + entries > limits.matrixEntries then
    throw (.exhausted .matrixEntries)
  return ⟨reducers,targets,sugars,entries,inputBytes⟩

/-- `translate` with the batched reducer rows of `reducerRows`. -/
def translateImpl (context : Context) (limits : Limits) (matrix : SymbolicMatrix)
    (independent : Bool := false) : Computation Input :=
  translateWith context limits matrix independent (reducerRows context limits · matrix.reducers)

private theorem step_mono {ps : ByteArray} {xs : List SymbolicReducer} {b b' : RowBatch}
    (h : xs.foldlM (RowBatch.step ps) b = some b') : b.terms ≤ b'.terms ∧ b.bytes ≤ b'.bytes := by
  induction xs generalizing b with
  | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons x xs ih =>
    simp only [List.foldlM_cons] at h
    cases hs : RowBatch.step ps b x with
    | none => simp [hs] at h
    | some b1 =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      have := ih h
      unfold RowBatch.step at hs
      split at hs
      · cases hs
      · cases hs; simp only at this; omega

private theorem run_bind_ok {α β : Type} {x : Computation α} {f : α → Computation β}
    {s s₁ : Workspace} {a : α} (h : x.run s = (.ok a, s₁)) : (x >>= f).run s = (f a).run s₁ := by
  show (ExceptT.bind x f).run s = _
  simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, bind, StateT.bind]
  simp only [ExceptT.run] at h
  rw [h]

private theorem encode_packed (ps support : ByteArray) :
    (ColumnMap.packed ps).encode support true = RowBatch.encode ps support := by
  rfl

private theorem row_packed {context : Context} {limits : Limits} {ps : ByteArray}
    {p : Polynomial} {columns : ByteArray} {s : Workspace} (hn : limits.nativeRows = true)
    (he : (ColumnMap.packed ps).encode p.support true = some columns)
    (hw : s.statistics.work + p.size ≤ limits.work)
    (ha : s.statistics.allocatedBytes + p.support.size + s.table.bytes ≤ limits.packedBytes)
    (hu : p.support.size < USize.size) :
    (row context limits (.packed ps) p).run s =
      (.ok ⟨columns, p.coefficients⟩,
        { s with statistics.work := s.statistics.work + p.size,
                 statistics.allocatedBytes := s.statistics.allocatedBytes + p.support.size }) := by
  have h1 : ¬ limits.work < s.statistics.work + p.size := by omega
  have h2 : ¬ limits.packedBytes < s.statistics.allocatedBytes + p.support.size + s.table.bytes := by omega
  have h3 : ¬ USize.size ≤ p.support.size := by omega
  simp [row, spend, allocate, ColumnMap.lookupCost, hn, he, ExceptT.run, bind, ExceptT.bind,
    ExceptT.bindCont, ExceptT.mk, StateT.bind, get, set, getThe, MonadStateOf.get, MonadStateOf.set,
    StateT.get, StateT.set, ExceptT.lift, liftM, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, Functor.map, StateT.map, h1, h2, h3]

private theorem loop_list (context : Context) (limits : Limits) (ps : ByteArray)
    (hn : limits.nativeRows = true) (xs : List SymbolicReducer) (b b' : RowBatch)
    (h : xs.foldlM (RowBatch.step ps) b = some b') (s : Workspace)
    (hw : s.statistics.work + b'.terms ≤ limits.work + b.terms)
    (ha : s.statistics.allocatedBytes + b'.bytes + s.table.bytes ≤ limits.packedBytes + b.bytes)
    (hu : b'.bytes < USize.size) :
    (forIn xs (b.rows, b.entries, b.inputBytes, b.sugars) fun (r : SymbolicReducer) acc => do
        let row ← row context limits (.packed ps) r.polynomial
        pure (ForInStep.yield (acc.1.push row, acc.2.1 + row.size,
          acc.2.2.1 + row.columns.size + row.coefficients.size, acc.2.2.2.push r.sugar))).run s =
      (.ok (b'.rows, b'.entries, b'.inputBytes, b'.sugars),
        { s with statistics.work := s.statistics.work + (b'.terms - b.terms),
                 statistics.allocatedBytes := s.statistics.allocatedBytes + (b'.bytes - b.bytes) }) := by
  induction xs generalizing b s with
  | nil =>
    cases h
    simp
    rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons] at h
    cases hs : RowBatch.step ps b x with
    | none => simp [hs] at h
    | some b1 =>
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
      have hm := step_mono h
      unfold RowBatch.step at hs
      split at hs
      · cases hs
      rename_i columns he
      cases hs
      simp only at hm
      have hsz : x.polynomial.size = x.polynomial.support.size / 4 := rfl
      rw [List.forIn_cons]
      have hx : (row context limits (.packed ps) x.polynomial).run s =
          (.ok ⟨columns, x.polynomial.coefficients⟩,
            { s with statistics.work := s.statistics.work + x.polynomial.size,
                     statistics.allocatedBytes :=
                       s.statistics.allocatedBytes + x.polynomial.support.size }) :=
        row_packed hn ((encode_packed _ _).trans he) (by omega) (by omega) (by omega)
      refine (run_bind_ok ((run_bind_ok hx).trans rfl)).trans ?_
      have hi := ih _ h
        { s with statistics.work := s.statistics.work + x.polynomial.size,
                 statistics.allocatedBytes :=
                   s.statistics.allocatedBytes + x.polynomial.support.size }
        (by simp only; omega) (by simp only; omega)
      dsimp only at hi ⊢
      refine Eq.trans hi ?_
      congr 3 <;> omega

private theorem reducerLoop_eq_rows : @reducerLoop = @reducerRows := by
  funext context limits positions reducers
  unfold reducerRows
  cases hn : limits.nativeRows <;> cases positions <;> dsimp only
  all_goals try rfl
  rename_i ps
  split
  · rename_i b hb
    apply ExceptT.ext
    funext s
    rw [run_bind_ok (x := (get : Computation Workspace)) (s₁ := s) (a := s) rfl]
    split
    · rename_i hf
      obtain ⟨hw, ha, hu⟩ := hf
      have hl := loop_list context limits ps hn reducers.toList {} b
        (by rw [Array.foldlM_toList]; exact hb) s (by simpa using hw) (by simpa using ha) hu
      unfold reducerLoop
      dsimp only
      refine (run_bind_ok (by rw [← Array.forIn_toList]; exact hl)).trans ?_
      simp only [Nat.sub_zero]
      rfl
    · rfl
  · rfl

private theorem translate_eq_with (context : Context) (limits : Limits) (matrix : SymbolicMatrix)
    (independent : Bool) : translate context limits matrix independent =
      translateWith context limits matrix independent (reducerLoop context limits · matrix.reducers) := by
  unfold translate translateWith reducerLoop
  simp only [bind_assoc, pure_bind]

@[csimp] theorem translate_eq_impl : @translate = @translateImpl := by
  funext context limits matrix independent
  rw [translate_eq_with, translateImpl, reducerLoop_eq_rows]

private def decode (context : Context) (limits : Limits) (columns : Array Nat)
    (row : SparseRow) (multiplier : UInt64) (sugar : Nat) (monic := true) :
    Computation BasisElement := do
  spend limits row.size
  allocate limits row.columns.size
  let p : Polynomial :=
    { support := Native.Decode.remap columns row.columns, coefficients := row.coefficients }
  let p ← if monic || multiplier == 1 then pure p else do
    let factor ← inverse context.field limits multiplier
    p.scale context limits factor
  return ⟨p,sugar⟩

private def matrixLimits (limits : Limits) (columns : Nat) (reducers : Array SparseRow)
    (entries inputBytes : Nat) : Computation MatrixLimits := do
  let s ← get
  let remainingBytes := limits.packedBytes - s.statistics.allocatedBytes - s.table.bytes
  return {
    columns := limits.monomials, rows := limits.matrixRows - s.statistics.matrixRows
    inputEntries := entries
    outputEntries := limits.matrixEntries - s.statistics.matrixEntries - entries
    packedBytes := remainingBytes + inputBytes
    work := limits.work - s.statistics.work
    densePivots := limits.densePivots, binaryPivots := limits.binaryPivots,
      delayedReduction := limits.delayedReduction && Elimination.prefersDelayed columns reducers
    threads := (min limits.threads 255).toUInt8 }

private def matrixOutcome {α : Type} : Except MatrixError α → Computation α
  | .ok e => pure e
  | .error (.exhausted r) => match r with
    | .work => throw (.exhausted .work)
    | .packedBytes => throw (.exhausted .packedBytes)
    | .inputEntries | .outputEntries => throw (.exhausted .matrixEntries)
    | .columns => throw (.exhausted .monomials)
    | .rows => throw (.exhausted .matrixRows)
    -- Provenance is disabled here, so this is an internal invariant failure.
    -- A traced F4 route must supply its own resumable provenance allowance.
    | .traceNodes => throw (.matrix (.exhausted .traceNodes))
  | .error e => throw (.matrix e)

/-- Whether the last, lowest new pivot is the unit monomial. F4 then discards every
other pivot, so back-substitution would only consume allowances. -/
def unitPivot (table : MonomialTable) (columns : Array Nat) (row : SparseRow) : Bool :=
  row.size != 0 && table.degree (columns[(Packed.read .u32 row.columns 0).toNat]?.getD 0) == 0

/-- Back-substitute among the new monic pivots, so they are in reduced echelon form
among themselves. The pivots, in ascending leading column, re-enter elimination as
targets in descending leading column. Each is then fully reduced by the already
reduced pivots to its right; none can cancel another's leading entry, so leading
columns, monic scalars and pivot order are unchanged. New pivots are already
reduced by every known pivot, so no known reducer is supplied. The new pivots
are the rows applied here, so their shape selects delayed reduction. -/
private def interreduce (context : Context) (limits : Limits) (columns : Nat)
    (rows : Array (SparseRow × UInt64 × Nat)) : Computation (Array (SparseRow × UInt64 × Nat)) := do
  spend limits rows.size
  let targets := rows.reverse
  let entries := targets.foldl (fun n (row, _, _) => n + row.size) 0
  let inputBytes := targets.foldl (fun n (row, _, _) => n + row.columns.size + row.coefficients.size) 0
  let s ← get
  if s.statistics.matrixRows + targets.size > limits.matrixRows then throw (.exhausted .matrixRows)
  if s.statistics.matrixEntries + entries > limits.matrixEntries then
    throw (.exhausted .matrixEntries)
  let outcome := eliminateWith context.field
    (← matrixLimits limits columns (targets.map (·.1)) entries inputBytes) columns
    #[] (targets.map (·.1)) false (targets.map (·.2.2)) limits.nativeRows
  set { s with statistics := (s.statistics.recordMatrix outcome.stats
    (inputBytes := inputBytes) (rows := targets.size) (targets := targets.size)) }
  let echelon ← matrixOutcome outcome.result
  if echelon.rows.size != rows.size then throw (.matrix .dimensions)
  return (rows.zip echelon.rows).map fun ((_, multiplier, _), r) => (r.row, multiplier, r.sugar)

/-- Run the matrix kernel within the remaining parent allowances. Its validated
input payload is already live, so only workspace and output payload are newly
charged to the cumulative allocation counter. Joint monic elimination then
back-substitutes among the new pivots, unless one is the unit. -/
private def solve (context : Context) (limits : Limits) (matrix : SymbolicMatrix)
    (monic independent : Bool) :
    Computation (Array BasisElement) := do
  let input ← translate context limits matrix independent
  let reducers := input.reducers
  let targets := input.targets
  let sugars := input.sugars
  let rows := reducers.size+targets.size
  let s ← get
  let matrixLimits ← matrixLimits limits matrix.columns.size reducers input.entries input.inputBytes
  let (result, stats) := if independent then
    let outcome := reduceRowsWith context.field matrixLimits matrix.columns.size reducers targets false sugars limits.nativeRows
    (outcome.result.map (fun e => e.rows.map fun r => (r.row, (1 : UInt64), r.sugar)), outcome.stats)
  else
    let outcome := eliminateWith context.field matrixLimits matrix.columns.size reducers targets false sugars limits.nativeRows
    (outcome.result.map (fun e => e.rows.filterMap fun r =>
      if r.fromTarget then some (r.row, r.multiplier, r.sugar) else none), outcome.stats)
  set { s with statistics := (s.statistics.recordMatrix stats
    (inputBytes := input.inputBytes) (rows := rows) (targets := targets.size)) }
  let rows ← matrixOutcome result
  let skip := independent || !monic || rows.size < 2 ||
    unitPivot (← get).table matrix.columns (rows.back?.map (·.1) |>.getD {})
  let rows ← if skip then pure rows else interreduce context limits matrix.columns.size rows
  let mut output := #[]
  for (row,multiplier,sugar) in rows do
    output := output.push (← decode context limits matrix.columns row multiplier sugar monic)
  return output

/-- Joint target elimination. Return new target rows spanning the quotient by
reducer rows. Rows are monic by default and then back-substituted among
themselves, so new pivots are in reduced echelon form relative to each other
(skipped when one is the unit). `monic := false` undoes each pivot's normalization
and skips back-substitution, so its rows are echelon only. Targets are stably ordered by decreasing leading-column index,
then increasing support size, before using preceding target pivots. -/
def eliminate (context : Context) (limits : Limits) (matrix : SymbolicMatrix) (monic := true) :
    Computation (Array BasisElement) := solve context limits matrix monic false

/-- Independent target reduction with one shared symbolic closure. Every target
retains its input position, zero rows and original scalar. -/
def reduce (context : Context) (limits : Limits) (matrix : SymbolicMatrix) :
    Computation (Array BasisElement) := solve context limits matrix false true

/-- Ordered elimination for the signature route (F4-RB). The matrix has no
targets; its rows are processed in the supplied order by
`Native.Signature.step`, each row with its mode: a reducer or duplicate row
whose leading column is free is installed unreduced, any other duplicate row is
skipped, and every other row, including each selected row, is reduced in
leading and tail terms by the pivots of earlier rows. Each pivot is returned as
its row, its leading monomial and, when `keep row leading` holds, the decoded
monic pivot; rows with no pivot reduced to zero or were skipped. Also returns
the multiply-adds of the processed rows (`Native.Signature.Step.subs`). When
they exceed a given `cap` before the last row (`Native.Signature.Step.stop`),
elimination stops there and returns no pivots, as msolve stops a signature
round whose `nsubs` exceeds its bound.
Native and portable steps return the same rows and counters; each call does at
most `2^40` units of work plus one band of rows. Frames beyond
`Native.Signature.admitted` run `stepCore`. -/
def ordered (context : Context) (limits : Limits) (matrix : SymbolicMatrix)
    (modes : ByteArray) (keep : Nat → Nat → Bool) (cap : Option Nat := none) :
    Computation (Option (Array (Nat × Nat × Option Polynomial)) × Nat) := do
  if !matrix.targets.isEmpty || modes.size != matrix.reducers.size then throw (.matrix .dimensions)
  let input ← translate context limits matrix true
  let ml ← matrixLimits limits matrix.columns.size input.reducers input.entries input.inputBytes
  let rows := input.reducers.map (·.columns)
  let values := input.reducers.map (·.coefficients)
  let columns := matrix.columns.size
  let mut slots := ByteArray.mk (Array.replicate (4 * columns) 0)
  let mut pivotColumns : Array ByteArray := #[]
  let mut pivotValues : Array ByteArray := #[]
  let mut kinds : ByteArray := {}
  let mut stats : MatrixStats := { inputEntries := input.entries, packedBytes := input.inputBytes }
  let mut start := 0
  let mut subs := 0
  let mut stopped := false
  let mut failure : Option MatrixError := none
  for _ in [:rows.size + 1] do
    if start ≥ rows.size || stopped then break
    let budget := min (2^40) (ml.work - stats.work)
    let step := if limits.nativeRows && Native.Signature.admitted columns rows.size pivotColumns.size then
        Native.Signature.step context.field.modulus columns rows values modes start
          pivotColumns pivotValues slots budget (cap.elim (2^62) (· - subs))
      else Native.Signature.stepCore context.field.modulus columns rows values modes start
          pivotColumns pivotValues slots budget (cap.elim (2^62) (· - subs))
    if step.status != 1 || step.next ≤ start then
      failure := some .dimensions
      break
    let entries := step.columns.foldl (fun n c => n + c.size / 4) 0
    let zeros := (step.kinds.toList.filter (· == Native.Signature.zeroKind)).length
    stats := { work := stats.work + step.work
               reductions := stats.reductions + step.reductions
               processedRows := stats.processedRows + (step.next - start)
               zeroRows := stats.zeroRows + zeros
               inputEntries := stats.inputEntries
               outputEntries := stats.outputEntries + entries
               packedBytes := stats.packedBytes + entries * (4 + context.field.width.bytes) }
    if stats.work > ml.work then
      failure := some (.exhausted .work)
      break
    if stats.outputEntries > ml.outputEntries then
      failure := some (.exhausted .outputEntries)
      break
    if stats.packedBytes > ml.packedBytes then
      failure := some (.exhausted .packedBytes)
      break
    for i in [:step.columns.size] do
      let head := (Packed.read .u32 step.columns[i]! 0).toNat
      slots := Packed.set .u32 slots head (pivotColumns.size + 1).toUInt64
      pivotColumns := pivotColumns.push step.columns[i]!
      pivotValues := pivotValues.push step.values[i]!
    kinds := kinds ++ step.kinds
    subs := subs + step.subs
    stopped := cap.isSome && step.stop != 0 && step.stop < rows.size
    start := step.next
  let s ← get
  set { s with statistics := (s.statistics.recordMatrix stats
    (inputBytes := input.inputBytes) (rows := input.reducers.size) (targets := 0)) }
  if let some e := failure then let _ ← matrixOutcome (α := Unit) (.error e)
  if stopped then return (none, subs)
  let mut output := #[]
  let mut pivot := 0
  spend limits kinds.size
  for r in [:kinds.size] do
    let kind := kinds[r]!
    if kind != Native.Signature.installedKind && kind != Native.Signature.reducedKind then continue
    let row : SparseRow := ⟨pivotColumns[pivot]!, pivotValues[pivot]!⟩
    pivot := pivot + 1
    let some lead := matrix.columns[(Packed.read .u32 row.columns 0).toNat]? |
      throw (.matrix .dimensions)
    let p ← if keep r lead then
      pure (some (← decode context limits matrix.columns row 1 r).polynomial)
      else pure none
    output := output.push (r, lead, p)
  return (some output, subs)

end SymbolicMatrix

/-- Linear polynomial remainder by symbolic closure and triangular elimination.
Requires canonical polynomials from the current workspace and an index built
from exactly the supplied unchecked divisors. No field equations are added. -/
def Polynomial.remainderWith (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (p : Polynomial) : Computation Polynomial := do
  if p.size == 0 then return p
  let table := (← get).table
  spend limits p.size
  let sugar := (Array.range p.size).foldl (fun d i => max d (table.degree (p.monomial i))) 0
  let matrix ← SymbolicMatrix.prepareWith context limits index basis #[⟨p, sugar⟩]
  let output ← matrix.eliminate context limits false
  return (output[0]?.map BasisElement.polynomial).getD {}

/-- Remainder with respect to unchecked internal divisors. All packed
polynomials and identifiers must belong to the supplied workspace/context.
This helper supplies no certified-basis or ideal-membership claim. -/
def Polynomial.remainder (context : Context) (limits : Limits) (basis : Array BasisElement)
    (p : Polynomial) : Computation Polynomial := do
  Polynomial.remainderWith context limits (← ReducerIndex.build context limits basis) basis p

end Hex.Groebner
