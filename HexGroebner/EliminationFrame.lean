/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.EliminationKernel
public import HexGroebner.EliminationKernel

public section

/-! Resumable delayed prime-field frames.

A delayed frame is split into bounded native calls. `Frame.start` admits the
matrix without reading its entries. Each `Frame.resume` continues row
validation, the workspace charges and then elimination from the saved
cursors, until its charged work since the call began reaches the requested
slice, pausing only at a row boundary. `Frame.result` returns the completed
result. Between calls the state is ordinary Lean data: the validation count,
the slot map, the installed pivots in installation order, the remainders, the
reducer rank and the exact charged counters. A pause therefore loses nothing, and the next call
continues from exactly that state.

The Lean bodies below are the portable reference for every intermediate state.
`Frame.result` is defined by the whole-frame provider `attemptPortable`, so the
completed frame's meaning is the reference result. -/

/- The elimination carrier may import only other carrier-owned modules.
Do not introduce an executable-library import here; see PLAN/Conventions.md. -/

namespace Hex.Groebner.Elimination

open Matrix

/-- The immutable identity of a frame. Every resumption uses these inputs.
The 64-bit ABI has five object fields (limits, columns, reducers, targets,
sugars) followed by the UInt64 modulus and the independent byte. -/
structure Frame.Input where
  field : PrimeField
  limits : MatrixLimits
  columns : Nat
  reducers : Array SparseRow
  targets : Array SparseRow
  sugars : Array Nat
  independent : Bool

/-- Constructor indices are mirrored in `ffi/matrix_eliminate.c`. -/
inductive Frame.Status where
  | running | complete | declined
  deriving BEq, DecidableEq, Inhabited

/-- Saved elimination state at a row boundary. `checked` counts the input
rows validated so far (reducers first, then targets), and is the row count
plus one once every row is validated and the workspace is charged; only then
does elimination start. `row` is the next input
row to eliminate. Pivots are in installation order; `slots` holds pivot index
+ 1 per column, as in the reference eliminator. A declined frame retains no
state. The ABI has seven object fields in declaration order followed by the
status byte. -/
structure Frame.Progress where
  row : Nat := 0
  slots : ByteArray := {}
  pivots : Array Pivot := #[]
  remainders : Array RemainderRow := #[]
  rank : Nat := 0
  stats : MatrixStats := {}
  checked : Nat := 0
  status : Frame.Status := .declined

/-- A resumable delayed frame: its inputs and the state after its completed
rows. Only `Frame.start` and `Frame.resume` construct frames, so every frame
is a state the reference computation reaches. -/
structure Frame where
  private mk ::
  input : Frame.Input
  progress : Frame.Progress

namespace Frame

/-- Frame-local allowances: the delayed work cap and the parent byte allowance
less the frame's private accumulator and pivot descriptors. A charge beyond
them declines the frame, exactly where `attemptPortable` declines. -/
def caps (input : Input) : MatrixLimits :=
  { input.limits with
    work := min input.limits.work (2^34)
    packedBytes := input.limits.packedBytes -
      delayedBytes input.field input.columns input.reducers.size input.targets.size }

/-- Frames with at least 32 nonempty targets pause only after a multiple of
sixteen targets, the native known-pivot job size; other frames pause after any
row. -/
def batched (input : Input) : Bool :=
  32 ≤ input.targets.foldl (fun n row => if row.size == 0 then n else n+1) 0

/-- Work slice requested per native call by `run`, measured in charged work
units. Batched frames reduce their targets in sixteen-row jobs, which costs
less time per unit than the row-by-row delayed scan. -/
def quantum (input : Input) : Nat :=
  if batched input then 2^27 else 2^25

private def declined (input : Input) : Frame := ⟨input,{}⟩

/-- Admission of the whole-frame provider. Validation and the workspace
charges follow in `Frame.resume`, in the reference order. -/
def startPortable (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) : Frame :=
  let input : Input := ⟨field,limits,columns,reducers,targets,sugars,independent⟩
  if !delayedEnabled field limits || !fits field limits columns reducers targets sugars ||
      delayedBytes field columns reducers.size targets.size > limits.packedBytes then
    declined input
  else ⟨input,{ slots := zeros (columns*4),status := .running }⟩

/-- Validation of rows from `checked`, pausing after any row once the work
charged since `start` reaches the slice, then the workspace charges. Returns
the new validation count: the rows validated after a pause, or the row count
plus one once the workspace is charged. -/
private def check (input : Input) (checked start slice : Nat) : Work Nat := do
  let caps := caps input
  let count := input.reducers.size+input.targets.size
  for i in [checked:count] do
    validate input.field caps input.columns i
      (if i < input.reducers.size then input.reducers[i]! else input.targets[i-input.reducers.size]!)
    if i+1 < count && (← get).work-start ≥ slice then return i+1
  let bytes := input.columns*(input.field.width.bytes+4)
  packedBytes caps bytes
  work caps bytes
  return count+1

/-- Optional dense-pivot preparation uses the parent allowance for admission,
as in the reference, and its charges must then fit the frame caps. -/
private def prepare (input : Input) (row : SparseRow) (sugar : Nat) : Work Unit := do
  let caps := caps input
  let stats ← get
  let prepared := preparePivot input.field input.limits input.columns ⟨row.columns,row.coefficients,sugar⟩ stats
  let stats := cacheStats stats prepared.work prepared.packedBytes
  if stats.work > caps.work then throw (.exhausted .work)
  if stats.packedBytes > caps.packedBytes then throw (.exhausted .packedBytes)
  set stats

/-- The mutable state of rows processed within one call. -/
private structure Rows where
  next : Nat
  slots : ByteArray
  pivots : Array Pivot
  remainders : Array RemainderRow
  rank : Nat
  dense : ByteArray

/-- One untraced reference row under the frame caps, with scalar updates. -/
private def row (input : Input) (state : Rows) (index : Nat) : Work Rows := do
  let field := input.field
  let caps := caps input
  let ctx := field.barrett
  let width := field.width
  let columns := input.columns
  work caps 1
  let fromTarget := index ≥ input.reducers.size
  let row := if fromTarget then input.targets[index-input.reducers.size]! else input.reducers[index]!
  let sugar := input.sugars[index]?.getD 0
  let mut state := state
  if row.size == 0 then
    if input.independent && fromTarget then
      state := { state with remainders := state.remainders.push ⟨{},none,sugar⟩ }
    modify fun s => { s with zeroRows := s.zeroRows+1 }
  else
    let first := (Packed.read .u32 row.columns 0).toNat
    if !fromTarget && Packed.read .u32 state.slots first == 0 then
      let inv ← inverse field ctx caps (Packed.read width row.coefficients 0)
      let output ← scaleSparse field ctx caps row inv
      prepare input output sugar
      state := { state with
        slots := Packed.set .u32 state.slots first (state.pivots.size+1).toUInt64
        pivots := state.pivots.push ⟨output,false,none,inv,sugar⟩
        rank := state.rank+1 }
    else
      work caps row.size
      let mut dense := state.dense
      for i in [:row.size] do
        dense := Packed.set width dense (Packed.read .u32 row.columns i).toNat
          (Packed.read width row.coefficients i)
      let mut last := (Packed.read .u32 row.columns (row.size-1)).toNat
      let mut chargedUntil := first
      let mut leading : Option Nat := none
      let mut sugar := sugar
      for column in [first:columns] do
        if column > last then break
        if column ≥ chargedUntil then
          chargedUntil := min (column+64) (last+1)
          work caps (chargedUntil-column)
        let a := Packed.read width dense column
        if a != 0 then
          let slot := (Packed.read .u32 state.slots column).toNat
          if slot != 0 then
            let pivot := state.pivots[slot-1]!
            sugar := max sugar pivot.sugar
            last := max last (Packed.read .u32 pivot.row.columns (pivot.row.size-1)).toNat
            work caps pivot.row.size
            for i in [:pivot.row.size] do
              let j := (Packed.read .u32 pivot.row.columns i).toNat
              let product := ctx.mulMod a (Packed.read width pivot.row.coefficients i)
              let difference := Packed.read width dense j + field.modulus - product
              dense := Packed.set width dense j
                (if difference ≥ field.modulus then difference-field.modulus else difference)
            modify fun s => { s with reductions := s.reductions+1 }
          else if leading.isNone then leading := some column
      if let some column := leading then
        let inv ← if input.independent && fromTarget then pure 1 else
          inverse field ctx caps (Packed.read width dense column)
        work caps (last+1-column)
        let mut output : SparseRow := {}
        for j in [column:last+1] do
          let a := Packed.read width dense j
          if a != 0 then
            charge .outputEntries 1 caps.outputEntries (·.outputEntries)
              fun s n => { s with outputEntries := n }
            packedBytes caps (4+width.bytes)
            if output.columns.size+4 ≥ USize.size ||
                output.coefficients.size+width.bytes ≥ USize.size then throw .dimensions
            let value ← if inv == 1 then pure a else do
              work caps 1
              pure (ctx.mulMod a inv)
            output := {
              columns := Packed.push .u32 output.columns j.toUInt64
              coefficients := Packed.push width output.coefficients value }
            dense := Packed.set width dense j 0
        if input.independent && fromTarget then
          state := { state with dense,remainders := state.remainders.push ⟨output,none,sugar⟩ }
        else
          prepare input output sugar
          state := { state with
            dense
            slots := Packed.set .u32 state.slots column (state.pivots.size+1).toUInt64
            pivots := state.pivots.push ⟨output,fromTarget,none,inv,sugar⟩
            rank := state.rank + if fromTarget then 0 else 1 }
      else
        state := { state with dense }
        if input.independent && fromTarget then
          state := { state with remainders := state.remainders.push ⟨{},none,sugar⟩ }
        modify fun s => { s with zeroRows := s.zeroRows+1 }
  modify fun s => { s with processedRows := s.processedRows+1 }
  return { state with next := index+1 }

/-- Rows from the cursor, followed by the final ordering charge once every row
is complete. At each boundary the call pauses when the work since it began plus
the work since the previous boundary (a prediction of the next segment) reaches
the slice. -/
private def rows (input : Input) (progress : Progress) (start slice : Nat) : Work Rows := do
  let count := input.reducers.size+input.targets.size
  let nr := input.reducers.size
  let batched := batched input
  let mut mark := (← get).work
  let mut state : Rows := ⟨progress.row,progress.slots,progress.pivots,progress.remainders,
    progress.rank,zeros (input.columns*input.field.width.bytes)⟩
  for index in [progress.row:count] do
    state ← row input state index
    let next := state.next
    if next < count && (next ≤ nr || !batched || (next-nr)%16 == 0) then
      let work := (← get).work
      if (work-start)+(work-mark) ≥ slice then break
      mark := work
  if state.next == count && !input.independent then work (caps input) input.columns
  return state

/-- One call: validation from the saved count, then, once every row is
validated, elimination rows within the same slice. -/
private def step (input : Input) (progress : Progress) (slice : Nat) : Work (Nat × Option Rows) := do
  let count := input.reducers.size+input.targets.size
  let start := progress.stats.work
  let checked ← if progress.checked ≤ count then
    check input progress.checked start slice else pure progress.checked
  if checked ≤ count then return (checked,none)
  return (checked,some (← rows input progress start slice))

/-- The portable continuation of a running frame. -/
def advance (input : Input) (progress : Progress) (slice : Nat) : Progress :=
  if progress.status != .running then progress else
    match (step input progress slice).run progress.stats with
    | (.ok (checked,none),stats) => { progress with checked,stats }
    | (.ok (checked,some state),stats) =>
      { row := state.next,slots := state.slots,pivots := state.pivots,
        remainders := state.remainders,rank := state.rank,stats,checked,
        status := if state.next == input.reducers.size+input.targets.size then .complete else .running }
    | (.error _,_) => {}

/-- Start a delayed frame. `PrimeField` is its unboxed UInt64 modulus; the
other arguments are owned and move into the frame's input, and `independent`
is an unboxed Boolean. Native admission is that of `attempt`, which reads
only row sizes and reducer heads; the returned frame is running with nothing
validated and a zeroed slot map, or declined with no state. Only delayed prime-field frames
(`delayedEnabled`) are admitted. -/
@[extern "lean_hex_groebner_frame_start"]
def start (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) : Frame :=
  startPortable field limits columns reducers targets sugars independent

/-- Continue a running frame in one bounded native call. The frame is owned:
an exclusive frame's slot map and pivot and remainder arrays are updated in
place, and shared ones are copied first, so earlier frames stay valid. Inputs
are borrowed immutably and `slice` is a borrowed Nat (large values never pause).

The call first validates rows from the saved validation count, pausing after
any row once the work charged since the call began reaches `slice`. After the
last row it charges the workspace and continues in the same call with
elimination, in the order of `attempt`. Elimination processes rows from the
cursor. A boundary follows a completed row
whose successor is a reducer, the first target, or (for `batched` frames) a
multiple of sixteen targets. At each boundary the call stops when the work
charged since it began plus the work since the previous boundary of the call is
at least `slice`. A call therefore exceeds `slice` by at most the amount its
final segment costs beyond the segment before it, or by its only segment; it
always completes at least one row. Grouped and parallel
known-pivot reduction starts afresh from the saved state in every call, using
every installed pivot as a known pivot, and its helpers are joined before the
call returns. Counters, pivots and remainders at every pause equal the
sequential frame's. Any charge beyond `caps`, or any other frame decline,
returns a declined frame with no state. Completed and declined frames are
returned unchanged. -/
@[extern "lean_hex_groebner_frame_resume"]
def resume (frame : Frame) (slice : @& Nat) : Frame :=
  ⟨frame.input,advance frame.input frame.progress slice⟩

/-- The completed frame's result: `attemptPortable` of its inputs. Native code
assembles it from the saved state: pivots in column order (none for
independent frames), the reducer rank, an empty trace, the remainders and the
exact counters. Running and declined frames return `none`. The frame is
borrowed. -/
@[extern "lean_hex_groebner_frame_result"]
def result (frame : @& Frame) : Option Result :=
  if frame.progress.status == .complete then
    attemptPortable frame.input.field frame.input.limits frame.input.columns
      frame.input.reducers frame.input.targets frame.input.sugars frame.input.independent
  else none

/-- Resume until the frame completes or declines, within `fuel` calls. Each
call is a cancellation point between bounded native slices. -/
def loop : Nat → Frame → Nat → Frame
  | 0,frame,_ => frame
  | fuel+1,frame,slice =>
    if frame.progress.status == .running then loop fuel (frame.resume slice) slice else frame

/-- Run a delayed frame to completion in slices of `quantum` work. Every call
validates or eliminates at least one row, and the call that validates the last
row also eliminates one, so twice the row count plus two calls always suffice.
A frame that is not running is not resumed, so its slice is never computed. -/
def finish (frame : Frame) : Option Result :=
  if frame.progress.status == .running then
    (loop (2*(frame.input.reducers.size+frame.input.targets.size)+2) frame (quantum frame.input)).result
  else frame.result

theorem resume_input (frame : Frame) (slice : Nat) : (frame.resume slice).input = frame.input := by
  simp only [resume]

theorem loop_input (fuel : Nat) (frame : Frame) (slice : Nat) :
    (loop fuel frame slice).input = frame.input := by
  induction fuel generalizing frame with
  | zero => rfl
  | succ fuel ih =>
    simp only [loop]
    split
    · rw [ih, resume_input]
    · rfl

theorem start_input (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    (start field limits columns reducers targets sugars independent).input =
      ⟨field,limits,columns,reducers,targets,sugars,independent⟩ := by
  simp only [start,startPortable]
  split <;> rfl

/-- A frame's result, when present, is the reference result of its inputs. -/
theorem result_spec (frame : Frame) :
    frame.result.getD (reference frame.input.field frame.input.limits frame.input.columns
      frame.input.reducers frame.input.targets frame.input.sugars frame.input.independent) =
    reference frame.input.field frame.input.limits frame.input.columns
      frame.input.reducers frame.input.targets frame.input.sugars frame.input.independent := by
  simp only [result]
  split
  · exact attemptPortable_spec _ _ _ _ _ _ _
  · rfl

/-- A started frame's completion, when present, is the reference result. -/
theorem finish_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    (start field limits columns reducers targets sugars independent).finish.getD
      (reference field limits columns reducers targets sugars independent) =
    reference field limits columns reducers targets sugars independent := by
  have h := result_spec (loop (2*((start field limits columns reducers targets sugars independent).input.reducers.size+
    (start field limits columns reducers targets sugars independent).input.targets.size)+2)
    (start field limits columns reducers targets sugars independent)
    (quantum (start field limits columns reducers targets sugars independent).input))
  simp only [loop_input,start_input] at h
  have h' := result_spec (start field limits columns reducers targets sugars independent)
  simp only [start_input] at h'
  unfold finish
  split
  · simp only [start_input]
    exact h
  · exact h'

/-- info: 'Hex.Groebner.Elimination.Frame.finish_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms finish_spec

end Frame

end Hex.Groebner.Elimination
