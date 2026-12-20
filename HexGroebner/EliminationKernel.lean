/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.MatrixValidation
public import HexGroebner.Native
public import HexGroebner.NativeScan
public import HexGroebner.NativeGather

public section

/-! Deterministic sparse/dense Macaulay elimination. Reducers are processed
before target rows; the column map is fixed throughout. Only sparse pivot
rows are retained, with one reusable packed dense accumulator. -/

/- The elimination carrier may import only other carrier-owned modules.
Do not introduce an executable-library import here; see PLAN/Conventions.md. -/

namespace Hex.Groebner

open Matrix

private def record (limits : MatrixLimits) (enabled : Bool)
    (trace : Array RowOp) (op : RowOp) : Work (Array RowOp × Option Nat) := do
  if !enabled then return (trace, none)
  charge .traceNodes 1 limits.traceNodes (·.traceNodes) fun s n => { s with traceNodes := n }
  packedBytes limits 64
  let index := trace.size
  return (trace.push op, some index)

/-- Flat loop state avoids a nested tuple of mutable values at every column.
Keep it uniquely owned through the loop: sharing it can force dense/trace
copies. Changes to its ownership should be checked with the matrix benchmarks. -/
private structure Scan where
  dense : ByteArray
  last : Nat
  chargedUntil : Nat
  leading : Option Nat
  trace : Array RowOp
  node : Option Nat
  sugar : Nat

@[noinline] private def takeDense (scan : Scan) : ByteArray × Scan :=
  (scan.dense,{ scan with dense := {} })

private def nativeScan (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (slots : ByteArray) (pivots : Array Pivot) (nativePivots : Array Native.Scan.Pivot)
    (first : Nat) (scan : Scan) (provenance : Bool) : Work Scan := do
  let (dense,scan) := takeDense scan
  let mut state : Native.Scan.State := {
    dense, column := first, last := scan.last, chargedUntil := scan.chargedUntil
    sugar := scan.sugar }
  let mut trace := scan.trace
  let mut node := scan.node
  for _ in [:((columns*(columns+2)+4095)/4096+1)] do
    let stats ← get
    let traces := limits.traceNodes-stats.traceNodes
    let traceBytes := if provenance then (limits.packedBytes-stats.packedBytes)/64 else traces
    let result := Native.Scan.transition field.modulus slots nativePivots state 4096
      (limits.work-stats.work) (min traces traceBytes) provenance
    work limits result.work
    modify fun s => { s with reductions := s.reductions+result.reductions }
    for event in result.events do
      let pivot := pivots[event.1]!
      if let (some left,some right) := (node,pivot.derivation) then
        let (nextTrace,nextNode) ← record limits provenance trace
          (.addScaled left right (field.modulus-event.2))
        trace := nextTrace
        node := nextNode
      else throw .rowUpdate
    state := result.state
    if result.status == 1 then
      return { scan with dense := state.dense, last := state.last, chargedUntil := state.chargedUntil, leading := if state.leading == 0 then none else some (state.leading-1), trace, node, sugar := state.sugar }
    if result.status == 2 then throw (.exhausted .work)
    if result.status == 3 then
      if provenance && traceBytes < traces then
        let _ ← record limits provenance trace (.input 0)
        throw .rowUpdate
      throw (.exhausted .traceNodes)
    if result.status != 0 then throw .rowUpdate
  throw .rowUpdate

private def nativeGather (field : PrimeField) (limits : MatrixLimits) (dense : ByteArray)
    (column last : Nat) (factor : UInt64) : Work (SparseRow × ByteArray) := do
  let mut state : Native.Gather.State := ⟨dense,{},{},column⟩
  for _ in [:((last+1-column+4095)/4096+1)] do
    let stats ← get
    let result := Native.Gather.gather field.modulus state (last+1) 4096
      (limits.outputEntries-stats.outputEntries) (limits.packedBytes-stats.packedBytes)
      (limits.work-stats.work) factor
    charge .outputEntries result.entries limits.outputEntries (·.outputEntries)
      fun s n => { s with outputEntries := n }
    packedBytes limits result.bytes
    work limits result.work
    state := result.state
    if result.status == 1 then return (⟨state.columns,state.coefficients⟩,state.dense)
    if result.status == 2 then throw (.exhausted .outputEntries)
    if result.status == 3 then throw (.exhausted .packedBytes)
    if result.status == 4 then throw (.exhausted .work)
    if result.status == 5 then throw .dimensions
    if result.status != 0 then throw .rowUpdate
  throw .rowUpdate

/-- Reduce against sparse pivots in a fixed column map. Each scalar update uses
canonical residues: `a + p - (b*c mod p)` fits below `2*p < 2^32`, and the
Barrett product fits below `p^2 < 2^62`. No floating-point arithmetic is used. -/
private def eliminate (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (provenance : Bool) (sugars : Array Nat)
    (native independent : Bool) : Work (Echelon × Array RemainderRow) := do
  if columns > 4294967295 || reducers.size + targets.size > 4294967295 then
    throw .dimensions
  if columns > limits.columns then throw (.exhausted .columns)
  if reducers.size + targets.size > limits.rows then throw (.exhausted .rows)
  if !sugars.isEmpty && sugars.size != reducers.size + targets.size then throw .dimensions
  validateRows field limits columns reducers targets native
  let width := field.width
  let workspaceBytes := columns * (width.bytes + 4)
  -- Keep all allocation sizes inside both the logical limit and the platform's
  -- addressable range, even on 32-bit hosts. Do not narrow unchecked products.
  if workspaceBytes ≥ USize.size then throw .dimensions
  packedBytes limits workspaceBytes
  work limits workspaceBytes
  let mut dense := if native then zerosWith (columns * width.bytes) else zeros (columns * width.bytes)
  -- A slot stores pivot index + 1. Zero means no pivot, never monomial identity.
  let mut slots := if native then zerosWith (columns * 4) else zeros (columns * 4)
  let mut pivots : Array Pivot := #[]
  let mut nativePivots : Array Native.Scan.Pivot := #[]
  let mut trace : Array RowOp := #[]
  let mut remainders : Array RemainderRow := #[]
  let mut reducerRank := 0
  let ctx := field.barrett
  for input in [:reducers.size + targets.size] do
    work limits 1
    let fromTarget := input ≥ reducers.size
    let row := if fromTarget then targets[input - reducers.size]! else reducers[input]!
    let (nextTrace, node) ← record limits provenance trace (.input input)
    trace := nextTrace
    let mut node := node
    let mut sugar := sugars[input]?.getD 0
    if row.size == 0 then
      if independent && fromTarget then remainders := remainders.push ⟨{}, node, sugar⟩
      modify fun s => { s with zeroRows := s.zeroRows + 1 }
    else
      let first := (Packed.read .u32 row.columns 0).toNat
      if !fromTarget && Packed.read .u32 slots first == 0 then
        let inv ← inverse field ctx limits (Packed.read width row.coefficients 0)
        let output ← scaleSparse field ctx limits row inv
        let (nextTrace, nextNode) ← if inv == 1 then pure (trace, node) else
          match node with
          | some n => record limits provenance trace (.scale n inv)
          | none => pure (trace, none)
        trace := nextTrace
        let stats ← get
        let prepared := Matrix.preparePivot field limits columns ⟨output.columns,output.coefficients,sugar⟩ stats
        modify fun s => Matrix.cacheStats s prepared.work prepared.packedBytes
        slots := Packed.set .u32 slots first (pivots.size + 1).toUInt64
        pivots := pivots.push ⟨output, false, nextNode, inv, sugar⟩
        if native then nativePivots := nativePivots.push ⟨output.columns,output.coefficients,sugar⟩
        reducerRank := reducerRank + 1
      else
        work limits row.size
        for i in [:row.size] do
          let column := (Packed.read .u32 row.columns i).toNat
          dense := Packed.set width dense column (Packed.read width row.coefficients i)
        let mut scan : Scan := ⟨dense, (Packed.read .u32 row.columns (row.size - 1)).toNat,
          first, none, trace, node, sugar⟩
        if native then
          scan ← nativeScan field limits columns slots pivots nativePivots first scan provenance
        else
          for column in [first:columns] do
            if column > scan.last then break
            -- Reserve bounded scan blocks; a pivot can extend the active range.
            if column ≥ scan.chargedUntil then
              scan := { scan with chargedUntil := min (column + 64) (scan.last + 1) }
              work limits (scan.chargedUntil - column)
            let a := Packed.read width scan.dense column
            if a != 0 then
              let slot := (Packed.read .u32 slots column).toNat
              if slot != 0 then
                let pivot := pivots[slot - 1]!
                scan := { scan with
                  sugar := max scan.sugar pivot.sugar
                  last := max scan.last (Packed.read .u32 pivot.row.columns (pivot.row.size - 1)).toNat }
                work limits pivot.row.size
                for i in [:pivot.row.size] do
                  let j := (Packed.read .u32 pivot.row.columns i).toNat
                  let b := Packed.read width pivot.row.coefficients i
                  let product := ctx.mulMod a b
                  let difference := Packed.read width scan.dense j + field.modulus - product
                  let value := if difference ≥ field.modulus then difference - field.modulus else difference
                  scan := { scan with dense := Packed.set width scan.dense j value }
                modify fun s => { s with reductions := s.reductions + 1 }
                if let (some left, some right) := (scan.node, pivot.derivation) then
                  let (nextTrace, nextNode) ← record limits provenance scan.trace
                    (.addScaled left right (field.modulus - a))
                  scan := { scan with trace := nextTrace, node := nextNode }
              else if scan.leading.isNone then
                scan := { scan with leading := some column }
        dense := scan.dense
        trace := scan.trace
        node := scan.node
        sugar := scan.sugar
        let last := scan.last
        let leading := scan.leading
        if let some column := leading then
          let a := Packed.read width dense column
          let inv ← if independent && fromTarget then pure 1 else inverse field ctx limits a
          let (nextTrace, nextNode) ← if inv == 1 then pure (trace, node) else
            match node with
            | some n => record limits provenance trace (.scale n inv)
            | none => pure (trace, none)
          trace := nextTrace
          let mut output : SparseRow := {}
          work limits (last + 1 - column)
          if native then
            let (row,nextDense) ← nativeGather field limits dense column last inv
            output := row
            dense := nextDense
          else
            for j in [column:last + 1] do
              let a := Packed.read width dense j
              if a != 0 then
                charge .outputEntries 1 limits.outputEntries (·.outputEntries)
                  fun s n => { s with outputEntries := n }
                packedBytes limits (4 + width.bytes)
                if output.columns.size + 4 ≥ USize.size ||
                    output.coefficients.size + width.bytes ≥ USize.size then throw .dimensions
                let value ← if inv == 1 then pure a else do
                  work limits 1
                  pure (ctx.mulMod a inv)
                output := {
                  columns := Packed.push .u32 output.columns j.toUInt64
                  coefficients := Packed.push width output.coefficients value }
                dense := Packed.set width dense j 0
          if independent && fromTarget then
            remainders := remainders.push ⟨output, nextNode, sugar⟩
          else
            let stats ← get
            let prepared := Matrix.preparePivot field limits columns ⟨output.columns,output.coefficients,sugar⟩ stats
            modify fun s => Matrix.cacheStats s prepared.work prepared.packedBytes
            slots := Packed.set .u32 slots column (pivots.size + 1).toUInt64
            pivots := pivots.push ⟨output, fromTarget, nextNode, inv, sugar⟩
            if native then nativePivots := nativePivots.push ⟨output.columns,output.coefficients,sugar⟩
            if !fromTarget then reducerRank := reducerRank + 1
        else
          if independent && fromTarget then remainders := remainders.push ⟨{}, node, sugar⟩
          modify fun s => { s with zeroRows := s.zeroRows + 1 }
    modify fun s => { s with processedRows := s.processedRows + 1 }
  if independent then return (⟨#[], reducerRank, trace⟩, remainders)
  let mut ordered := #[]
  work limits columns
  for column in [:columns] do
    let slot := (Packed.read .u32 slots column).toNat
    if slot != 0 then ordered := ordered.push pivots[slot - 1]!
  return (⟨ordered, reducerRank, trace⟩, remainders)

namespace Elimination

/-- Complete matrix outcome used by the optional bulk provider.
Layout mirrored in `HexGroebner/ffi/matrix_eliminate.c`. -/
structure Result where
  result : Except MatrixError (Echelon × Array RemainderRow)
  stats : MatrixStats

/-- Deterministic reference for an untraced whole matrix operation. -/
def reference (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) : Result :=
  let (result, stats) :=
    (eliminate field limits columns reducers targets false sugars true independent).run {}
  ⟨result, stats⟩

/-- Specialized F2 frames are used only when explicitly requested. -/
def binaryEnabled (field : PrimeField) (limits : MatrixLimits) : Bool :=
  limits.binaryPivots && field.modulus == 2

/-- Beyond the packed-frame dimensions, requested F2 frames use sparse pivots. -/
def sparseBinary (field : PrimeField) (limits : MatrixLimits) (columns reducers : Nat) : Bool :=
  binaryEnabled field limits && (columns > 131072 || reducers > 131072)

/-- Exact modular UInt64 accumulation for explicitly requested prime fields. -/
def delayedEnabled (field : PrimeField) (limits : MatrixLimits) : Bool :=
  limits.delayedReduction && field.modulus > 2

/-- Delayed accumulation saves one modular reduction per pivot product, but
normalizes each column of every target's span and cannot skip zero runs like
the immediate scan. F4 candidate matrices therefore use it only when known
reducer rows are long (mean length at least 20) and the reducer block carries
at least six entries per column. Both thresholds sit inside the flat region of
the per-matrix crossover measured on the development systems; shorter or
sparser frames keep immediate reduction. -/
def prefersDelayed (columns : Nat) (reducers : Array SparseRow) : Bool :=
  let entries := reducers.foldl (fun n r => n + r.size) 0
  20 * reducers.size ≤ entries && 6 * columns ≤ entries

/-- Additional accumulator bytes and flat borrowed-pivot metadata. -/
def delayedBytes (field : PrimeField) (columns reducers targets : Nat) : Nat :=
  (8-field.width.bytes)*columns+40*min (reducers+targets) columns

/-- Logical reference work cap, distinct from the physical word-operation cap. -/
def frameQuantum (field : PrimeField) (limits : MatrixLimits) : Nat :=
  if binaryEnabled field limits then 2^38 else if delayedEnabled field limits then 2^40 else 2^20

/-- Large F2 frames project targets through known reducers in column order. -/
def binaryProject (columns reducers targets : Nat) : Bool :=
  columns ≥ 64 && reducers ≥ 4 && targets ≥ 64

/-- Private pivot rows, accumulator, metadata, optional projected targets
and one reusable sixteen-row XOR table,
reserved against the parent peak. -/
def binaryBytes (columns reducers targets : Nat) : Nat :=
  let capacity := min (reducers+targets) columns
  let words := (columns+63)/64
  (capacity+1)*words*8+16*capacity+
    if binaryProject columns reducers targets then targets*(words*8+16)+16*words*8 else 0

/-- Word XORs, packing, validation and scalar scanning have this conservative
shape bound, including metadata packing. A pivot is visited at most once
for each target. Projected frames additionally bound target-buffer initialization,
copies, metadata, table construction, mask selection and known-head visits. -/
def binaryBound (columns reducers targets entries : Nat) : Nat :=
  let rows := reducers+targets
  let words := (columns+63)/64
  rows*(words+8)+3*entries+4*targets*columns+5*columns+
    targets*(rows*words+64)+columns+
    if binaryProject columns reducers targets then targets*(columns+2*words+8)+((reducers+3)/4)*(16*words+512)+8*targets*reducers+5*columns else 0

/-- Count exactly the groups consumed by column-ordered known-pivot tables.
Sparse pivots interrupt a run; gaps and empty rows do not. -/
def binaryGroups (columns : Nat) (reducers : Array SparseRow) : Nat := Id.run do
  let mut slots := Array.replicate columns 0
  for i in [:reducers.size] do
    let row := reducers[i]!
    if row.size != 0 then
      let head := (Packed.read .u32 row.columns 0).toNat
      if head ≥ columns || slots[head]! != 0 then return 0
      slots := slots.set! head (i+1)
  let mut run := 0
  let mut groups := 0
  for head in [:columns] do
    let id := slots[head]!
    if id != 0 then
      let row := reducers[id-1]!
      let last := (Packed.read .u32 row.columns (row.size-1)).toNat
      if row.size > last/64-head/64+1 then
        run := run+1
        if run == 4 then
          groups := groups+1
          run := 0
      else run := 0
  return groups

/-- A four-row table replaces four full-width row updates by at most one.
Preparation and mask selection remain in the conservative bound. -/
def binaryCost (columns : Nat) (reducers targets : Array SparseRow) (entries : Nat) : Nat :=
  let full := binaryBound columns reducers.size targets.size entries
  if binaryProject columns reducers.size targets.size then
    full-3*((columns+63)/64)*targets.size*(binaryGroups columns reducers)
  else full

/-- Select sparse F2 only when packed private payload or a conservative lower
bound proves that the packed frame must decline. Each four-row table consumes
four dense known rows, so their count divided by four bounds all possible table
savings. Header work is bounded by the packed dimension caps and parent work. -/
private def preferSparse (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) : Bool := Id.run do
  let rows := reducers.size + targets.size
  if columns > 131072 || reducers.size > 131072 || targets.size > 4096 ||
      columns > limits.columns || rows > limits.rows ||
      limits.work < 2*rows+5*columns || limits.packedBytes < 5*columns then return false
  let mut entries := 0
  let mut dense := 0
  for fromTarget in [false,true] do
    for row in (if fromTarget then targets else reducers) do
      if row.columns.size % 4 != 0 || row.size > 2^37 || entries+row.size > 2^37 then
        return false
      entries := entries+row.size
      if !fromTarget && row.size != 0 then
        let head := (Packed.read .u32 row.columns 0).toNat
        let last := (Packed.read .u32 row.columns (row.size-1)).toNat
        if head ≥ columns || last ≥ columns || last < head then return false
        if row.size > last/64-head/64+1 then dense := dense+1
  let saved := if binaryProject columns reducers.size targets.size then
      3*((columns+63)/64)*targets.size*(dense/4) else 0
  return binaryBytes columns reducers.size targets.size > limits.packedBytes ||
    binaryBound columns reducers.size targets.size entries-saved > 2^34

/-- Prefer sparse pivots for wide requested F2 frames and definite packed refusals. -/
def selectSparse (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) : Bool :=
  binaryEnabled field limits &&
    (sparseBinary field limits columns reducers.size || preferSparse limits columns reducers targets)

/-- Packed and sparse F2 frames require known reducers with distinct leading
columns. Elsewhere a reducer whose leading column repeats an earlier reducer's
is reduced by the preceding pivots, as signature-ordered elimination requires.
Its pivot can then occupy a later reducer's head, so every nonempty reducer
from the first repeated head onward counts with the targets in the work bound.
The conservative work bound uses `65 * rows` for row visits and inversion products, `2 * entries` for
validation, sparse scaling and scattering, and `columns * (width + 4)` for
workspace initialization. For each target, `entries` covers known-pivot updates,
`(targets + 3) * columns` covers target-pivot updates, dense scanning, gathering
and normalization, and 64 allows inversion. A pivot is used at most once per
target because scanning advances through its leading column. The final
`columns` covers pivot ordering. These deliberately overlapping bounds cover
the sparse computation. Optional dense preparation adds separately charged work;
`attemptPortable` also checks the final total against the selected frame quantum.
Opt-in F2 frames additionally bound packing, scanning and word updates by `2^34`
visits and reserve their complete temporary payload against the packed-byte allowance.
Opt-in delayed frames over primes below `2^31` use the sparse F2 column and
reducer ceilings, at most `2^20` targets and a `2^48` conservative admission
bound; successful reference work is at most `2^40`. Each accumulator cell receives at most one product per column, so it
stays below `(p-1)+columns*(p-1)^2 < 2^52` for primes below `2^16`.
Wider primes keep each cell below `p^2`; every sum is below `2*p^2 < 2^63`,
and one correction preserves the residue modulo `p`. Private UInt64 accumulation and
forty-byte pivot descriptors are reserved against the parent payload; admission
checks that reservation, as the native frame does before any charged work. -/
private def fitsWith (sparse : Bool) (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) : Bool := Id.run do
  let rows := reducers.size + targets.size
  if USize.size != 2^64 then return false
  if sparse && !binaryEnabled field limits then return false
  let binary := binaryEnabled field limits && !sparse
  let delayed := delayedEnabled field limits
  let wide := binary || delayed || sparse
  if columns > (if sparse || delayed then 2^20 else if wide then 131072 else 4096) ||
      reducers.size > (if sparse || delayed then 2^20 else if wide then 131072 else 1024) ||
      targets.size > (if sparse || delayed then 2^20 else if wide then 4096 else 64) ||
      columns > limits.columns || rows > limits.rows ||
      (!sugars.isEmpty && sugars.size != rows) then return false
  if !(sugars.all (· < USize.size / 2)) then return false
  let workspace := columns * (field.width.bytes + 4)
  if limits.work < 2 * rows + workspace || limits.packedBytes < workspace then return false
  if (sparse || delayed) && delayedBytes field columns reducers.size targets.size > limits.packedBytes then
    return false
  if binary && binaryBytes columns reducers.size targets.size > limits.packedBytes then return false
  let mut entries := 0
  for group in [reducers, targets] do
    for row in group do
      if row.columns.size % 4 != 0 ||
          row.coefficients.size != row.size * field.width.bytes then return false
      entries := entries + row.size
  let mut seen := Array.replicate columns false
  let mut repeated := false
  let mut reducible := 0
  for row in reducers do
    if row.size != 0 then
      let column := (Packed.read .u32 row.columns 0).toNat
      if column ≥ columns then return false
      if seen[column]! then
        -- F2 frames and frames wider than the native head bitmap keep distinct heads.
        if binary || sparse || columns > 131072 then return false
        repeated := true
      if repeated then reducible := reducible + 1
      seen := seen.set! column true
  let reduced := targets.size + reducible
  let bound := rows * 65 + 2 * entries + columns * (field.width.bytes + 4) +
    reduced * (entries + (reduced + 3) * columns + 64) + columns
  if bound > (if sparse || delayed then 2^48 else frameQuantum field limits) then return false
  if binary && binaryCost columns reducers targets entries > 2^34 then return false
  return true

/-- Native admission for the selected packed, sparse F2 or delayed prime frame,
including the sparse F2 retry after a packed refusal. -/
def fits (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) : Bool :=
  let sparse := selectSparse field limits columns reducers targets
  fitsWith sparse field limits columns reducers targets sugars ||
    (binaryEnabled field limits && !sparse && fitsWith true field limits columns reducers targets sugars)

/-- Sparse F2 admission, also used to compare the backend on smaller matrices. -/
def fitsSparse (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) : Bool :=
  fitsWith true field limits columns reducers targets sugars

/-- A successful bulk attempt has the complete reference result; unsupported
inputs and reference failures retain the ordinary matrix boundary. -/
private def attemptWith (sparse : Bool) (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    Option Result :=
  if !(fitsWith sparse field limits columns reducers targets sugars) then none else
    let result := reference field limits columns reducers targets sugars independent
    if result.result.isOk && result.stats.work ≤ (if sparse then 2^40 else frameQuantum field limits) &&
        (!binaryEnabled field limits || result.stats.packedBytes+
          (if sparse then delayedBytes field columns reducers.size targets.size
            else binaryBytes columns reducers.size targets.size) ≤ limits.packedBytes) &&
        (!delayedEnabled field limits || result.stats.packedBytes+
          delayedBytes field columns reducers.size targets.size ≤ limits.packedBytes) then some result else none

/-- A complete successful attempt has the deterministic reference result.
A declined packed F2 frame is retried once as a sparse F2 frame: the packed
selection uses a lower bound on table savings, so it can admit a frame whose
exact word cost then exceeds the packed cap. -/
def attemptPortable (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    Option Result :=
  let sparse := selectSparse field limits columns reducers targets
  match attemptWith sparse field limits columns reducers targets sugars independent with
  | some result => some result
  | none =>
    if binaryEnabled field limits && !sparse then
      attemptWith true field limits columns reducers targets sugars independent
    else none

/-- Portable sparse F2 backend, including exact payload and charged-work caps. -/
def attemptSparsePortable (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    Option Result :=
  attemptWith true field limits columns reducers targets sugars independent

/-- Packed F2 admission retained separately for backend conformance. -/
def attemptPackedPortable (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    Option Result :=
  if binaryEnabled field limits then
    attemptWith false field limits columns reducers targets sugars independent else none

/-- On the 64-bit ABI, `PrimeField` is passed as its `UInt64` modulus; limits,
column count, row arrays and sugars are borrowed Lean objects, and `independent`
is an unboxed Boolean. `Result` holds an `Except` matrix/remainder pair and eight
`Nat` counters. Native code returns `some` only for a complete successful
reference result, including exact rows, aliases, sugars and counters. It admits
ordinary frames with at most 4096 columns, 1024 known reducers, 64 targets and
`2^20` charged work. Opt-in F2 frames admit at most 131072 columns, 131072 reducers
and 4096 targets, with a `2^38` logical-work bound and a separate `2^34` bound
on packing/scalar/word visits. Requested F2 frames above either packed dimension,
with a definite packed payload/word-bound refusal, or declined by the packed frame, use sparse borrowed pivot descriptors and UInt64 parity accumulators: at most
`2^20` columns/reducers and targets, a `2^48` shape bound and `2^40` charged
work. Their additional payload is `7*columns + 40*min(rows,columns)`. Duplicate
heads decline at installation without allocating a larger bitmap. Delayed frames over every prime `3 ≤ p < 2^31`
use the same column and reducer ceilings, at most `2^20` targets, a `2^48`
conservative bound and a `2^40` charged work cap. Requested M31 dense-pivot preparation retains the reference charges
only within its existing 65536-column limit. Their private pivot/accumulator bytes must fit
the packed-byte allowance in addition to the complete reference payload. Known leading
columns are distinct in F2 frames and in frames above 131072 columns; elsewhere a repeated leading column is reduced
as a target is, and every nonempty reducer from the first repetition onward counts
as one in the shape bound. Large limits saturate above all
possible accepted totals; non-machine-size sugars use checked Lean arithmetic.

`limits.threads` above one lets delayed prime-field and sparse F2 frames with at
least eight targets reduce targets by the known reducers on helper threads, then
finish them in input order on the calling thread (`HexGroebner/ffi/matrix_parallel.h`).
The option, rows and every counter equal the sequential frame's; a parallel
failure restarts that target sequentially. With `T = min(threads, targets)`, the
parallel payload of `(8*T+4+12*min(4*T,targets))*columns` bytes is additionally
reserved against the packed-byte allowance, and frames where it does not fit run
sequentially, so the portable body ignores the thread count. Helper reductions
lease their work from the allowance remaining when they start, so speculative
work never exceeds it even when the frame declines. Helpers never allocate or
reference-count Lean objects.

Packed F2 frames with at least 32 nonempty targets, and sparse F2 frames with
at least four, reduce up to 512 consecutive
targets at a time by the known pivots as one bit-sliced matrix, one machine word
per 64 targets in every column (`HexGroebner/ffi/matrix_group.h`), then finish
them in input order. Rows and every counter equal the sequential frame's; the
job payload is reserved against the packed-byte allowance, and any grouped
failure restarts that target sequentially, so the portable body ignores grouping.

The matrix owns its dense workspace; all inputs remain immutable, including
shared reducer/target arrays. Unsupported shapes return `none` without changing
inputs, and a reference-equivalent continuation runs after the native frame. A declined
attempt's physical work is unreported; the continuation retains the reference counters. Ordinary-frame
speculation is bounded by the remaining logical allowance and `2^20`; opt-in
F2 packing and word visits have their separate shape bound. Sparse F2 frames
can discard at most the smaller of remaining parent work and `2^40` charged
units before falling back; their private payload is released on every decline.
Delayed frames
have a `2^40` logical-work cap. Scan and gather leave the private accumulator
zero for reuse. Their UInt64 accumulator and flat pivot metadata can
also cause a late byte refusal, followed by the reference-equivalent continuation. Without dense
preparation, private F2 payload or delayed frames, the shape bound makes a charged decline imply
reference failure. F2 payload admission can decline a successful reference. With dense preparation, a successful reference may
exceed the frame quantum and continue outside the frame. Such a declined
prefix costs less than that frame's reference work; this can occur on multiple
matrices, so the overhead bound is per frame rather than per computation. -/
@[extern "lean_hex_groebner_eliminate_matrix"]
def attempt (field : PrimeField) (limits : @& MatrixLimits) (columns : @& Nat)
    (reducers targets : @& Array SparseRow) (sugars : @& Array Nat) (independent : Bool) :
    Option Result := attemptPortable field limits columns reducers targets sugars independent

/-- The transparent provider returns its reference result or declines. -/
theorem attemptPortable_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    (attemptPortable field limits columns reducers targets sugars independent).getD
      (reference field limits columns reducers targets sugars independent) =
      reference field limits columns reducers targets sugars independent := by
  have choose (test : Bool) (value : Result) :
      (if test then some value else none).getD value = value := by
    cases test <;> rfl
  have frame (sparse : Bool) :
      (attemptWith sparse field limits columns reducers targets sugars independent).getD
        (reference field limits columns reducers targets sugars independent) =
        reference field limits columns reducers targets sugars independent := by
    unfold attemptWith
    split
    · rfl
    · exact choose _ _
  unfold attemptPortable
  dsimp only
  split
  · next result h => rw [← h]; exact frame _
  · split
    · exact frame true
    · rfl

end Elimination

end Hex.Groebner
