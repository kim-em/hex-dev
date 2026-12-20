/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.ColumnMap
import HexGroebner.NativeRows

namespace Hex.Groebner.ColumnMapConformance

private def copy (bytes : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity bytes.size
  for i in [:bytes.size] do out := out.push bytes[i]!
  return out

private def buffer (n : Nat) (value : Nat → UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4*n)
  for i in [:n] do out := Packed.push .u32 out (value i)
  return out

/-- Exact native/model agreement across full chunks, malformed geometry,
absent entries, large scalar arguments, and every borrowed/output alias. -/
def remapChecks (seed : Nat) : Bool := Id.run do
  for n in [0,7,5001] do
    let positions := buffer n (fun i => (i + 1 + seed%17).toUInt64)
    let support := buffer n (fun i => i.toUInt64)
    for start in [0,3,n,n+1,2^80] do
      for count in [0,1,7,4095,4096,4097,2^80] do
        for initialOutput in [ByteArray.empty,positions,support] do
          let expected := Native.Columns.remapPortable (copy positions) (copy support)
            start count (copy initialOutput)
          let actual := Native.Columns.remap positions support start count initialOutput
          if actual != expected then return false
    if n > 0 then
      for broken in [positions.push 1,Packed.set .u32 positions (n-1) 0] do
        let expected := Native.Columns.remapPortable (copy broken) (copy support) 0 (min n 4096) {}
        if Native.Columns.remap broken support 0 (min n 4096) {} != expected then return false
      let support := Packed.set .u32 support 0 n.toUInt64
      if (Native.Columns.remap positions support 0 1 {}).isSome then return false
  let permuted := buffer 13 (fun i => ((i*7+3)%13+1).toUInt64)
  let repeated := buffer 31 (fun i => (i%13).toUInt64)
  for initialOutput in [ByteArray.empty,permuted,repeated] do
    let expected := Native.Columns.remapPortable (copy permuted) (copy repeated) 0 31 (copy initialOutput)
    if Native.Columns.remap permuted repeated 0 31 initialOutput != expected then return false
  let positions := buffer 3 (fun i => (i+1).toUInt64)
  let support := (buffer 3 (fun i => i.toUInt64)).push 77
  if Native.Columns.remap positions support 0 3 {} !=
      Native.Columns.remapPortable positions support 0 3 {} then return false
  return true

/-- Compare all layouts with a separate hash-map oracle, retain exact full-run
charges under smaller limits and test both sides of packed allocation bounds. -/
def checks (seed : Nat) : Bool := Id.run do
  let table := ({ arity := 1 } : MonomialTable).internOwned #[0] 1000 10000 10000
  for initialTable in [({ arity := 0 } : MonomialTable),table.table] do
    for columns in [#[],#[0],#[0,1,2],#[4,1,4,0],#[7],#[8],#[4294967295],
        #[100,300,500,100],(Array.range 300).map (fun i => i*997),
        #[2^80],(Array.range 257).map fun i => (i * 17 + seed) % 257] do
      let mut expected : Std.HashMap Nat Nat := {}
      for i in [:columns.size] do expected := expected.insert columns[i]! i
      let workspace : Workspace := { table := initialTable }
      let (.ok expectedMap,full) := (ColumnMap.build { work := 10000000,packedBytes := 10000000 } columns).run workspace
        | return false
      for work in [0,1,2,3,10,100,1000,10000,full.statistics.work-1,full.statistics.work,full.statistics.work+1] do
        for bytes in [initialTable.bytes,full.statistics.allocatedBytes+initialTable.bytes-1,
            full.statistics.allocatedBytes+initialTable.bytes,100000] do
          if bytes < initialTable.bytes then continue
          let limits : Limits := { route := .f4, work, packedBytes := bytes }
          let (result,state) := (ColumnMap.build limits columns).run workspace
          if state.statistics.work > work || state.statistics.allocatedBytes + state.table.bytes > bytes then
            return false
          let enough := work >= full.statistics.work && bytes >= full.statistics.allocatedBytes+initialTable.bytes
          if result.isOk != enough then return false
          match result with
          | .error (.exhausted .work) => pure ()
          | .error (.exhausted .packedBytes) => pure ()
          | .error _ => return false
          | .ok positions =>
            if state.statistics.work != full.statistics.work ||
                state.statistics.allocatedBytes != full.statistics.allocatedBytes then return false
            for id in [0,1,2,3,4,7,8,257,4294967295,2^80] ++ columns.toList do
              if positions.get? id != expected[id]? || positions.get? id != expectedMap.get? id then return false
  let workspace : Workspace := { table := { arity := 0 } }
  let (.ok (.indexed _ probes),state) := (ColumnMap.build {} #[4294967295]).run workspace | return false
  if probes != 1 || state.statistics.work != 18 || state.statistics.allocatedBytes != 128 then return false
  let (.ok (.packed _),state) := (ColumnMap.build {} #[0,2,1]).run workspace | return false
  if state.statistics.work != 9 || state.statistics.allocatedBytes != 12 then return false
  return true

/-- Bounded index and zero-append providers preserve all aliases and malformed
input behavior, including probe and chunk limits on both sides. -/
def indexChecks (seed : Nat) : Bool := Id.run do
  let workspace : Workspace := { table := { arity := 0 } }
  for columns in [#[8192],#[4294967295],#[100,3000,5000,100],
      (Array.range 5001).map fun i => i*2003+seed%997] do
    let (.ok positions,_) := (ColumnMap.build { work := 100000000,packedBytes := 100000000 } columns).run workspace
      | return false
    let .indexed slots probes := positions | return false
    let mut oracle : Std.HashMap Nat Nat := {}
    for i in [:columns.size] do oracle := oracle.insert columns[i]! i
    for id in columns.toList ++ [0,1,4294967295] do
      if positions.get? id != oracle[id]? then return false
    let expected := buffer columns.size (fun i => (oracle.getD columns[i]! 0).toUInt64)
    let support := buffer columns.size (fun i => columns[i]!.toUInt64)
    if positions.encode support true != some expected || positions.encode support false != some expected then
      return false
    for start in [0,1,columns.size,columns.size+1,2^80] do
      for count in [0,1,4095,4096,4097,2^80] do
        for q in [0,probes,64,65,2^80] do
          for initialOutput in [ByteArray.empty,slots,support] do
            let expected := Native.Columns.remapIndexPortable (copy slots) (copy support) start count q (copy initialOutput)
            if Native.Columns.remapIndex slots support start count q initialOutput != expected then return false
    for broken in [ByteArray.empty,slots.push 0,buffer 6 (fun _ => 0),buffer 32 (fun _ => 0)] do
      if Native.Columns.remapIndex broken support 0 1 64 {} !=
          Native.Columns.remapIndexPortable (copy broken) (copy support) 0 1 64 {} then return false
  for output in [ByteArray.empty,buffer 13 (fun i => (i+seed).toUInt64)] do
    for count in [0,1,4095,4096,4097,2^80] do
      if Native.Columns.zeros output count != Native.Columns.zerosPortable (copy output) count then return false
  return true

/-- Exact collisions reach the 64-probe cap; the next colliding insertion
retains the full charged attempt and builds the lawful hash-map fallback. -/
def collisionChecks : Bool := Id.run do
  let colliders : Array Nat := #[131301,132172,132248,132448,132709,133293,133504,133686,134287,134466,134510,134636,135696,136168,136326,137430,137543,138496,138620,138632,138681,139070,139082,139260,139380,139729,139861,139972,140446,140764,141888,142150,142762,143140,143214,143518,143542,143546,144390,144471,144786,144880,144961,145264,145335,145485,145778,145823,146136,146255,146299,146864,147202,147485,147645,147725,147877,148999,149300,149728,149785,150631,151426,151620,151753]
  let workspace : Workspace := { table := { arity := 0 } }
  for native in [false,true] do
    let limits : Limits := { route := .f4, work := 10000,packedBytes := 10000,nativeRows := native }
    let first := colliders.extract 0 64
    let (.ok (.indexed slots probes),state) := (ColumnMap.build limits first).run workspace | return false
    if probes != 64 || state.statistics.work != 2272 || state.statistics.allocatedBytes != 1024 then
      return false
    let support := buffer 64 (fun i => first[i]!.toUInt64)
    let expected := buffer 64 (fun i => i.toUInt64)
    if Native.Columns.remapIndex slots support 0 64 64 {} != some expected then return false
    if Native.Columns.remapIndex slots (buffer 1 (fun _ => colliders[64]!.toUInt64)) 0 1 64 {} != none then
      return false
    for (ids,n,capacity,attempt,complete) in [(first,64,128,2272,2272),(colliders,65,256,2465,2530)] do
      let payload := capacity*8
      for work in [0,n-1,n,n+capacity-1,n+capacity,n+capacity+1,n+capacity+2,
          attempt-2,attempt-1,attempt,attempt+1,complete-1,complete,complete+1] do
        for bytes in [0,payload-1,payload,payload+1] do
          let (result,state) := (ColumnMap.build { limits with work,packedBytes := bytes } ids).run workspace
          let charged := if work < n then 0 else if work < n+capacity then n else
            if bytes < payload then n+capacity else if work < complete then min work attempt else complete
          let allocated := if work >= n+capacity && bytes >= payload then payload else 0
          if state.statistics.work != charged || state.statistics.allocatedBytes != allocated then return false
          if result.isOk != (work >= complete && bytes >= payload) then return false
    let (.ok (.hashed positions),state) := (ColumnMap.build limits colliders).run workspace | return false
    if state.statistics.work != 2530 || state.statistics.allocatedBytes != 2048 then return false
    for i in [:colliders.size] do
      if positions[colliders[i]!]? != some i then return false
  return true

/-- Native direct positions agree with the reference across growing and
shrinking counts, repeated, out-of-range and non-scalar identifiers. Every
result is retained and re-checked after later calls, so a provider that
reused a buffer still referenced by an earlier result would fail. -/
def directChecks (seed : Nat) : Bool := Id.run do
  let cases : List (Nat × Array Nat) := [(0,#[]),(1,#[0]),(5,#[4,1,4,0]),(4096,#[]),
    (100,(Array.range 100).map fun i => (i*37+seed)%100),
    (1500,(Array.range 50).map fun i => i*29+seed),(10000,#[9999,0,2^80,10000,5000]),
    (3,#[7,2,2,1]),(70000,(Array.range 3000).map fun i => i*23+seed%23),(2,#[1]),
    (70000,#[69999]),(0,#[0,1]),(9,(Array.range 20).map fun i => i%9)]
  -- Dropped results let the provider reuse, clear and grow its buffer.
  for _ in [:3] do
    for (count,columns) in cases do
      if Native.Columns.direct count columns != Native.Columns.directPortable count columns then
        return false
  let mut held : Array (ByteArray × ByteArray) := #[]
  for (count,columns) in cases ++ cases do
    let expected := Native.Columns.directPortable count columns
    let actual := Native.Columns.direct count columns
    if actual != expected then return false
    held := held.push (actual,copy expected)
  for (actual,expected) in held do
    if actual != expected then return false
  return true

private def sameBatch : Option SymbolicMatrix.RowBatch → Option SymbolicMatrix.RowBatch → Bool
  | none, none => true
  | some a, some b =>
    a.rows.map (·.columns) == b.rows.map (·.columns) &&
      a.rows.map (·.coefficients) == b.rows.map (·.coefficients) &&
      a.sugars == b.sugars && a.terms == b.terms && a.bytes == b.bytes &&
      a.entries == b.entries && a.inputBytes == b.inputBytes
  | _, _ => false

/-- Native batch row encoding agrees with its reference on full and partial
chunks, empty and unaligned supports, absent and out-of-range identifiers and
malformed positions, and a failing row after successful ones. -/
def rowChecks (seed : Nat) : Bool := Id.run do
  let mut successes := 0
  let reducer (support : ByteArray) (sugar : Nat) : SymbolicReducer :=
    ⟨0, 0, ⟨support, ByteArray.mk (Array.replicate (2 * (support.size / 4)) (sugar % 251).toUInt8)⟩, sugar⟩
  for n in [0, 1, 7, 4096, 4097, 9000] do
    let positions := buffer n (fun i => ((i * 7 + seed) % n.succ + 1).toUInt64)
    let supports := [buffer 0 (fun _ => 0), buffer (min n 5) (fun i => i.toUInt64),
      buffer n (fun i => (n - 1 - i).toUInt64), (buffer (min n 3) (fun i => i.toUInt64)).push 9]
    let good := supports.toArray.mapIdx fun i s => reducer s (i + seed)
    for positions in [positions, positions.push 0, Packed.set .u32 positions 0 0] do
      for reducers in [good, good.push (reducer (buffer 1 (fun _ => n.toUInt64)) 3),
          good.push (reducer (buffer 1 (fun _ => (2^32 - 1 : Nat).toUInt64)) 4), #[]] do
        let expected := SymbolicMatrix.RowBatch.remapPortable (copy positions) reducers
        if !sameBatch (SymbolicMatrix.RowBatch.remap positions reducers) expected then return false
        if expected.isSome then successes := successes + 1
  return successes ≥ 12

private instance : Inhabited SymbolicReducer := ⟨⟨0, 0, {}, 0⟩⟩

private def sameTake : Except (Array SymbolicReducer) SymbolicMatrix.RowBatch →
    Except (Array SymbolicReducer) SymbolicMatrix.RowBatch → Bool
  | .ok a, .ok b => sameBatch (some a) (some b)
  | .error a, .error b =>
    a.map (·.polynomial.support) == b.map (·.polynomial.support) &&
      a.map (·.polynomial.coefficients) == b.map (·.polynomial.coefficients) &&
      a.map (·.sugar) == b.map (·.sugar)
  | _, _ => false

/-- Fresh reducers for `takeChecks`: support `k` has `k*37 % 61 + 1` entries,
and the last one is absent from the positions when `broken`. Distinct `copy`
values give distinct objects (in the unused basis field), so no call is shared. -/
@[noinline] private def takeReducers (seed n : Nat) (broken : Bool) (copy : Nat) :
    Array SymbolicReducer := Id.run do
  let mut out := #[]
  for k in [:8] do
    let size := (k * 37 + seed) % 61 + 1
    let support := buffer size fun i =>
      (if broken && k == 7 && i == size - 1 then n + seed else (i * 13 + k + seed) % n).toUInt64
    out := out.push ⟨10 * k + copy, 0, ⟨support, ByteArray.mk (Array.replicate (2 * size) (k + 1).toUInt8)⟩, k + seed⟩
  return out

/-- One `takeChecks` case. `share` keeps one more reference: 0 none; 1 to
reducer 2's polynomial; 2 to reducer 3's support, from another polynomial; 3 to
reducer 4; 4 repeats reducer 5 at position 6; 5 to the whole array. The result
must equal the reference, every kept support must be unchanged, and exactly
the rows whose supports no other object reaches must reuse them as columns. -/
private unsafe def takeCase (seed n : Nat) (positions : ByteArray) (merged broken addressed : Bool)
    (work workLimit used byteLimit share : Nat) : Bool := Id.run do
  let reference := takeReducers seed n broken 0
  let reference := if share == 4 then reference.set! 6 reference[5]! else reference
  let expected := SymbolicMatrix.RowBatch.takePortable (copy positions) reference work workLimit
    used byteLimit
  let original := takeReducers seed n broken 1
  let fresh := takeReducers seed n broken 2
  -- Objects kept beside the input: a reducer, polynomial or array.
  let mut kept : Array SymbolicReducer := #[]
  let mut keptAt : Array Nat := #[]
  let mut shared : Array Nat := #[]
  let mut input := fresh
  if share == 1 then
    let r := input[2]!
    input := input.set! 2 ⟨9, r.multiplier, r.polynomial, r.sugar⟩
    kept := #[⟨10, 0, r.polynomial, 0⟩]
    keptAt := #[2]; shared := #[2]
  else if share == 2 then
    let r := input[3]!
    input := input.set! 3 ⟨r.basis, 1, ⟨r.polynomial.support, r.polynomial.coefficients⟩, r.sugar⟩
    kept := #[⟨0, 0, ⟨r.polynomial.support, {}⟩, 0⟩]; keptAt := #[3]; shared := #[3]
  else if share == 3 then
    kept := #[input[4]!]; keptAt := #[4]; shared := #[4]
  else if share == 4 then
    input := input.set! 6 input[5]!; shared := #[5, 6]
  else if share == 5 then
    kept := input; keptAt := (List.range 8).toArray
    shared := keptAt
  -- Injectivity is checked only once the positions are at most 64 per reducer
  -- plus 64 per identifier read; rows before that are copied.
  let mut read := 0
  for i in [:input.size] do
    read := read + input[i]!.polynomial.support.size / 4
    if positions.size / 4 > 64 * (input.size + read) && !shared.contains i then
      shared := shared.push i
  -- Non-scalar charges take the portable definition, which copies every row.
  if merged || [work, workLimit, used, byteLimit].any (· ≥ 2^63) then
    shared := (List.range 8).toArray
  let addresses := input.map fun r => ptrAddrUnsafe r.polynomial.support
  let actual := SymbolicMatrix.RowBatch.take positions input work workLimit used byteLimit
  if !sameTake actual expected then return false
  for i in [:kept.size] do
    if kept[i]!.polynomial.support != original[keptAt[i]!]!.polynomial.support then return false
  if !addressed then return true
  match actual with
  | .ok b =>
    for i in [:b.rows.size] do
      if (ptrAddrUnsafe b.rows[i]!.columns == addresses[i]!) == shared.contains i then return false
  | .error r =>
    for i in [:r.size] do
      if ptrAddrUnsafe r[i]!.polynomial.support != addresses[i]! then return false
  return true

private unsafe def takeChecksImpl (seed : Nat) (addressed : Bool) : Bool := Id.run do
  let n := 200 + seed % 7
  let n := if n % 7 == 0 then n + 1 else n
  let injective := buffer n (fun i => ((i * 7 + seed) % n + 1).toUInt64)
  -- Two identifiers share a column: no support may be overwritten.
  let repeated := Packed.set .u32 injective 1 (Packed.read .u32 injective 0)
  -- Zero-padded positions: wider than 64 per reducer, so the check waits.
  let wide := buffer (64 * 8 + 300) (fun i => if i < n then ((i * 7 + seed) % n + 1).toUInt64 else 0)
  let huge := 2^70 + seed
  for (merged, positions) in [(false, injective), (true, repeated), (false, wide)] do
    for broken in [false, true] do
      for (work, workLimit, used, byteLimit) in [(seed, huge, seed, huge), (0, 2^40 + seed, 0, 2^40),
          (1, 10, 0, 2^40 + seed), (0, 2^40 + seed, 7, 9)] do
        for share in [0, 1, 2, 3, 4, 5] do
          if !takeCase seed n positions merged broken addressed work workLimit used byteLimit share then
            return false
  return true

/-- Owned batch row encoding agrees with its reference and leaves every
support reachable from elsewhere unchanged, for supports kept through a
polynomial, a support, a reducer, a repeated reducer or the whole array, an
absent identifier after overwritten rows, charges that do not fit, and
non-scalar charges. With `addressed`, exactly the unshared supports must
become columns; compiled code only, as the interpreter holds extra references. -/
@[implemented_by takeChecksImpl] def takeChecks (seed : Nat) (addressed : Bool) : Bool :=
  seed == seed || addressed

#guard checks 0
#guard remapChecks 0
#guard indexChecks 0
#guard collisionChecks
#guard rowChecks 0
#guard directChecks 0
#guard directChecks 7
#guard rowChecks 5
#guard takeChecks 0 false
#guard takeChecks 3 false

end Hex.Groebner.ColumnMapConformance
