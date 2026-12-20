/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner
import HexGroebner.F4Fixtures

/-!
Oracle: none (core); the portable references of `Native.Signature` and an
independent row-by-row reduction are the references.
Mode: always.
Covered operations: the native signature-F4 frames — banded ordered
elimination, syzygy tests and insertions, pair installation, batched syzygy
screening of pending signatures, reducer
lookup and the divisibility scan of the handover gate — against their portable references; ordered elimination against
row-by-row reduction; complete signature runs with native and portable frames.
Covered properties: equal results, counters and work; bounded calls resumed
from their own outputs equal one call; each row's remainder and kind equal
those of reducing the rows one after the other.
Covered edge cases: empty rows, nonmonic rows, every row mode, free and taken
leading columns, duplicates, zero work and multiply-add bounds, all three
residue widths, invalid geometry, noncanonical rows, modes above 2,
inconsistent slots, nonmonic pivots and a leading residue without inverse
(rejected); a band row cancelled by an earlier band row; bands of up to 32
UInt16 rows over odd primes below `2^16` and of 8 otherwise; groups of such bands
across rows installed, skipped and reduced for a leading column an earlier
row of the call takes, in UInt16 and u32 lanes; a band, a last row and
an equal count at the multiply-add bound; syzygy queries with exponents at and
above `2^32` (tested, and rejected only when inserted or pending); ranks of
`2^63` and above (rejected); contexts with no variables or more than
`maxArity`.
-/

namespace Hex.Groebner.SignatureNativeConformance
open Native Native.Signature

private def next (state : Nat) : Nat := (state*6364136223846793005+1442695040888963407) % 2^64
private def pick (state bound : Nat) : Nat := (state / 65536) % bound

private def u32s (xs : Array Nat) : ByteArray := xs.foldl push32 {}
private def values (w : Nat) (xs : Array Nat) : ByteArray := xs.foldl (pushValue w) {}

/-- A random canonical row over `columns` columns, with nonzero residues. -/
private def randomRow (p columns density : Nat) (seed : Nat) : ByteArray × ByteArray × Nat := Id.run do
  let w := width p
  let mut s := seed
  let mut cs := #[]
  let mut vs := #[]
  for c in [:columns] do
    s := next s
    if pick s 100 < density then
      s := next s
      cs := cs.push c
      vs := vs.push (1 + pick s (p - 1))
  return (u32s cs, values w vs, s)

private def same (a b : Step) : Bool :=
  a.kinds.data == b.kinds.data && a.columns.map (·.data) == b.columns.map (·.data) &&
    a.values.map (·.data) == b.values.map (·.data) && a.next == b.next && a.work == b.work &&
    a.reductions == b.reductions && a.subs == b.subs && a.stop == b.stop && a.status == b.status

/-- Row-by-row ordered elimination: the semantics of `stepPortable` without bands. -/
private def sequential (p columns : Nat) (rows values : Array ByteArray) (modes : ByteArray) :
    ByteArray × Array (Array (Nat × Nat)) := Id.run do
  let w := width p
  let mut pivots : Array (Array (Nat × Nat)) := #[]
  let mut slot : Array Nat := Array.replicate columns 0
  let mut kinds : ByteArray := {}
  for r in [:rows.size] do
    let n := rows[r]!.size / 4
    let entries := (Array.range n).map fun i => (read rows[r]! 4 (4*i), read values[r]! w (w*i))
    if n == 0 then
      kinds := kinds.push zeroKind
      continue
    let head := entries[0]!.1
    if modes[r]! != selectedMode && slot[head]! == 0 then
      let inv := inverse p entries[0]!.2
      pivots := pivots.push (entries.map fun (c, v) => (c, v * inv % p))
      slot := slot.set! head pivots.size
      kinds := kinds.push installedKind
      continue
    if modes[r]! == duplicateMode then
      kinds := kinds.push skippedKind
      continue
    let mut dense := Array.replicate columns 0
    for (c, v) in entries do dense := dense.set! c v
    let mut out := #[]
    for c in [:columns] do
      let a := dense[c]!
      if a == 0 then continue
      if slot[c]! == 0 then
        out := out.push (c, a)
        continue
      for (j, b) in pivots[slot[c]! - 1]! do
        dense := dense.set! j ((dense[j]! + p - a * b % p) % p)
    if out.isEmpty then
      kinds := kinds.push zeroKind
      continue
    let inv := inverse p out[0]!.2
    pivots := pivots.push (out.map fun (c, v) => (c, v * inv % p))
    slot := slot.set! out[0]!.1 pivots.size
    kinds := kinds.push reducedKind
  return (kinds, pivots)

/-- Run calls of `budget` and multiply-add bound `cap` from the start, feeding
each call its predecessors' pivots. -/
private def chunked (native : Bool) (p columns : Nat) (rows values : Array ByteArray) (modes : ByteArray)
    (budget cap : Nat) : Option Step := Id.run do
  let mut pc : Array ByteArray := #[]
  let mut pv : Array ByteArray := #[]
  let mut slots := ByteArray.mk (Array.replicate (4 * columns) 0)
  let mut total : Step := { status := 1 }
  let mut start := 0
  for _ in [:rows.size + 1] do
    if start ≥ rows.size then break
    let s := if native then step p.toUInt64 columns rows values modes start pc pv slots budget cap
      else stepPortable p.toUInt64 columns rows values modes start pc pv slots budget cap
    if s.status != 1 || s.next ≤ start then return none
    for i in [:s.columns.size] do
      slots := write slots 4 (4 * read s.columns[i]! 4 0) (pc.size + i + 1)
    pc := pc ++ s.columns
    pv := pv ++ s.values
    total := { total with kinds := total.kinds ++ s.kinds, columns := total.columns ++ s.columns,
                          values := total.values ++ s.values, work := total.work + s.work,
                          reductions := total.reductions + s.reductions, subs := total.subs + s.subs }
    start := s.next
  return some { total with next := rows.size }

/-- Random matrices: native and portable agree on single and chunked calls,
and the rows and kinds equal row-by-row reduction. -/
private def elimination : Bool := Id.run do
  let mut seed := 12345
  for p in [7, 251, 257, 32003, 65537, 2147483647] do
    for trial in [:6] do
      let columns := 8 + trial * 7
      let nrows := 6 + trial * 9
      let mut rows := #[]
      let mut vals := #[]
      let mut modeList := #[]
      for _ in [:nrows] do
        let (cs, vs, s) := randomRow p columns (if trial % 2 == 0 then 30 else 70) seed
        seed := next s
        rows := rows.push cs
        vals := vals.push vs
        modeList := modeList.push (pick seed 3).toUInt8
      let modes := ByteArray.mk modeList
      let empty := ByteArray.mk (Array.replicate (4 * columns) 0)
      let a := step p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40) (2^40)
      let b := stepPortable p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40) (2^40)
      if !same a b || a.status != 1 || a.next != nrows then return false
      let (kinds, pivots) := sequential p columns rows vals modes
      if kinds.data != a.kinds.data then return false
      let w := width p
      let decoded := (Array.range a.columns.size).map fun i =>
        (Array.range (a.columns[i]!.size / 4)).map fun j =>
          (read a.columns[i]! 4 (4*j), read a.values[i]! w (w*j))
      if decoded != pivots then return false
      for (budget, cap) in [(0, 2^40), (1, 2^40), (40, 2^40), (500, 2^40), (2^40, 0), (2^40, 30),
          (500, 200)] do
        let some x := chunked true p columns rows vals modes budget cap | return false
        let some y := chunked false p columns rows vals modes budget cap | return false
        if !same x y || x.kinds.data != a.kinds.data ||
            x.columns.map (·.data) != a.columns.map (·.data) then return false
  return true

#guard elimination

/-- Mostly selected rows over few columns, so bands reach `bandRows p`: 32
rows in UInt16 lanes over the odd primes below `2^16`, 16 in u32 lanes
otherwise. Native and portable agree on single and chunked calls, and the rows
and kinds equal row-by-row reduction. -/
private def wideBands : Bool := Id.run do
  let mut seed := 271828
  for p in [3, 7, 32003, 65521, 65537, 1000003, 2147483647] do
    for trial in [:3] do
      let columns := 30 + trial * 10
      let nrows := 70
      let mut rows := #[]
      let mut vals := #[]
      let mut modeList := #[]
      for _ in [:nrows] do
        let (cs, vs, s) := randomRow p columns (40 + 20 * trial) seed
        seed := next s
        rows := rows.push cs
        vals := vals.push vs
        modeList := modeList.push (if pick seed 10 < 8 then 1 else (pick (next seed) 3)).toUInt8
        seed := next seed
      let modes := ByteArray.mk modeList
      let empty := ByteArray.mk (Array.replicate (4 * columns) 0)
      let a := step p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40) (2^40)
      let b := stepPortable p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40) (2^40)
      if !same a b || a.status != 1 || a.next != nrows then return false
      let (kinds, pivots) := sequential p columns rows vals modes
      if kinds.data != a.kinds.data then return false
      let w := width p
      let decoded := (Array.range a.columns.size).map fun i =>
        (Array.range (a.columns[i]!.size / 4)).map fun j =>
          (read a.columns[i]! 4 (4*j), read a.values[i]! w (w*j))
      if decoded != pivots then return false
      for (budget, cap) in [(1, 2^40), (300, 2^40), (2^40, 50), (2^40, 2000)] do
        let some x := chunked true p columns rows vals modes budget cap | return false
        let some y := chunked false p columns rows vals modes budget cap | return false
        if !same x y || x.kinds.data != a.kinds.data ||
            x.columns.map (·.data) != a.columns.map (·.data) then return false
  return true

#guard wideBands

/-- A random canonical row with its first entry at `from` and entries after
it at `density` percent of the columns. -/
private def rowFrom (p columns «from» density : Nat) (seed : Nat) : ByteArray × ByteArray × Nat := Id.run do
  let w := width p
  let mut s := seed
  let mut cs := #[«from»]
  s := next s
  let mut vs := #[1 + pick s (p - 1)]
  for c in [«from» + 1:columns] do
    s := next s
    if pick s 100 < density then
      s := next s
      cs := cs.push c
      vs := vs.push (1 + pick s (p - 1))
  return (u32s cs, values w vs, s)

/-- Selected rows interleaved with reducer and duplicate rows of free and
taken leading columns, so that bands of one row and of several rows alternate
with rows installed, skipped and reduced for a leading column taken by an
earlier row of the call, in UInt16 lanes and in u32 lanes. Native and portable
agree on single and chunked calls, and the rows and kinds equal row-by-row
reduction. -/
private def groups : Bool := Id.run do
  let mut seed := 314159
  for p in [3, 7, 9, 251, 32003, 65521, 65535, 256, 65537, 1000003, 2147483646, 2147483647] do
    for trial in [:6] do
      let columns := 40 + trial * 12
      let nrows := 90 + trial * 10
      let mut rows := #[]
      let mut vals := #[]
      let mut modeList := #[]
      for _ in [:nrows] do
        seed := next seed
        let mode := if pick seed 100 < 55 then 1 else if pick seed 100 < 85 then 0 else 2
        seed := next seed
        let start := pick seed columns
        let (cs, vs, s) := rowFrom p columns start (if trial % 3 == 0 then 4 else 15 + 10 * (trial % 3)) seed
        seed := next s
        rows := rows.push cs
        vals := vals.push vs
        modeList := modeList.push mode.toUInt8
      let modes := ByteArray.mk modeList
      let empty := ByteArray.mk (Array.replicate (4 * columns) 0)
      let a := step p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40) (2^40)
      let b := stepPortable p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40) (2^40)
      if !same a b then return false
      let budgets := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987].map (·, 2^40)
      let caps := [0, 1, 4, 16, 40, 100, 250, 400].map (2^40, ·)
      let bounds := budgets ++ caps ++ [(300, 150), (60, 30)]
      -- one bounded call: where it stops (`next`, `stop`) as well, and whether
      -- it reaches a rejection (a leading residue without inverse)
      for (budget, cap) in bounds do
        if !same (step p.toUInt64 columns rows vals modes 0 #[] #[] empty budget cap)
            (stepPortable p.toUInt64 columns rows vals modes 0 #[] #[] empty budget cap) then
          return false
      if a.status != 1 then continue
      if a.next != nrows then return false
      if ![9, 65535, 256, 2147483646].contains p then
        let (kinds, pivots) := sequential p columns rows vals modes
        if kinds.data != a.kinds.data then return false
        let w := width p
        let decoded := (Array.range a.columns.size).map fun i =>
          (Array.range (a.columns[i]!.size / 4)).map fun j =>
            (read a.columns[i]! 4 (4*j), read a.values[i]! w (w*j))
        if decoded != pivots then return false
      for (budget, cap) in bounds do
        let x := chunked true p columns rows vals modes budget cap
        let y := chunked false p columns rows vals modes budget cap
        match x, y with
        | some x, some y =>
          if !same x y || x.kinds.data != a.kinds.data ||
              x.columns.map (·.data) != a.columns.map (·.data) then return false
        | none, none => pure ()
        | _, _ => return false
  -- A row installed inside a group whose leading residue has no inverse (6,
  -- modulo 9 in UInt16 lanes and modulo 256 in u32 lanes) rejects the call:
  -- nine band rows, the row installed, and a band row after it.
  for p in [9, 256] do
    let w := width p
    let rows := (Array.range 9).map (fun i => u32s #[i]) ++ #[u32s #[20], u32s #[10]]
    let vals := (Array.range 9).map (fun _ => values w #[1]) ++ #[values w #[6], values w #[1]]
    let modes := ByteArray.mk ((Array.replicate 9 selectedMode) ++ #[reducerMode, selectedMode])
    let empty := ByteArray.mk (Array.replicate (4 * 24) 0)
    let a := step p.toUInt64 24 rows vals modes 0 #[] #[] empty (2^40) (2^40)
    let b := stepPortable p.toUInt64 24 rows vals modes 0 #[] #[] empty (2^40) (2^40)
    if !same a b || a.status != 0 then return false
  return true

#guard groups

/-- Invalid inputs reject identically. -/
private def rejection : Bool := Id.run do
  let p := 32003
  let w := width p
  let row := u32s #[1, 3]
  let vals := values w #[5, 6]
  let empty := ByteArray.mk (Array.replicate 16 0)
  let monic := values w #[1, 6]
  let cases : List (Array ByteArray × Array ByteArray × ByteArray × Array ByteArray × Array ByteArray × ByteArray) := [
    (#[row], #[vals], ByteArray.mk #[3], #[], #[], empty),
    (#[u32s #[3, 1]], #[vals], ByteArray.mk #[0], #[], #[], empty),
    (#[row], #[values w #[0, 6]], ByteArray.mk #[0], #[], #[], empty),
    (#[u32s #[1, 4]], #[vals], ByteArray.mk #[0], #[], #[], empty),
    (#[row], #[vals], ByteArray.mk #[0], #[row], #[vals], write empty 4 4 1),
    (#[row], #[vals], ByteArray.mk #[0], #[row], #[monic], write empty 4 8 1),
    (#[row], #[vals], ByteArray.mk #[0], #[row], #[monic], write empty 4 0 2),
    (#[row], #[vals], ByteArray.mk #[0, 0], #[], #[], empty)]
  for (rows, vs, modes, pc, pv, slots) in cases do
    let a := step p.toUInt64 4 rows vs modes 0 pc pv slots 100 (2^40)
    let b := stepPortable p.toUInt64 4 rows vs modes 0 pc pv slots 100 (2^40)
    if !same a b || a.status != 0 then return false
  let good := step p.toUInt64 4 #[row] #[vals] (ByteArray.mk #[2]) 0 #[row] #[monic] (write empty 4 4 1) 100 (2^40)
  -- A leading residue without inverse modulo a composite `p` rejects.
  let three := step 9 4 #[u32s #[0]] #[ByteArray.mk #[3]] (ByteArray.mk #[1]) 0 #[] #[] empty 100 (2^40)
  let three' := stepPortable 9 4 #[u32s #[0]] #[ByteArray.mk #[3]] (ByteArray.mk #[1]) 0 #[] #[] empty 100 (2^40)
  -- A band row cancelled by an earlier band row counts one reduction.
  let twice := step 7 1 #[u32s #[0], u32s #[0]] #[ByteArray.mk #[1], ByteArray.mk #[1]]
    (ByteArray.mk #[1, 1]) 0 #[] #[] (ByteArray.mk #[0,0,0,0]) 100 (2^40)
  return good.status == 1 && good.kinds.data == #[skippedKind] && three.status == 0 &&
    same three three' && twice.status == 1 && twice.kinds.data == #[reducedKind, zeroKind] &&
    twice.reductions == 1

#guard rejection

/-- The multiply-add bound: a band, or single row, taking `subs` past `cap`
ends the call with `stop` the row after its first row; at `cap` it does not. -/
private def bound : Bool := Id.run do
  let p := 7
  let pc := #[u32s #[0, 1, 2]]
  let pv := #[ByteArray.mk #[1, 1, 1]]
  let slots := write (ByteArray.mk (Array.replicate 12 0)) 4 0 1
  let row := u32s #[0, 1]
  let vs := ByteArray.mk #[1, 3]
  for native in [true, false] do
    let run (rows : Nat) (cap : Nat) :=
      let rs := Array.replicate rows row
      let ws := Array.replicate rows vs
      let ms := ByteArray.mk (Array.replicate rows selectedMode)
      if native then step p.toUInt64 3 rs ws ms 0 pc pv slots (2^40) cap
      else stepPortable p.toUInt64 3 rs ws ms 0 pc pv slots (2^40) cap
    -- each row applies the three-entry pivot once
    let two := run 2 2
    let one := run 1 2
    let equal := run 2 6
    let three := run 3 2
    if !(two.status == 1 && two.subs == 6 && two.stop == 1 && two.next == 2) then return false
    if !(one.status == 1 && one.subs == 3 && one.stop == 1 && one.next == 1) then return false
    if !(equal.status == 1 && equal.subs == 6 && equal.stop == 0 && equal.next == 2) then return false
    if !(three.status == 1 && three.stop == 1 && three.next == 3) then return false
    -- From row 1: the band of rows 1 and 3, skipping the duplicate row 2 and
    -- ending at the reducer row 4 of free leading column, crosses the bound;
    -- the call ends after it, before rows 4 and 5.
    let rs := #[row, row, row, row, u32s #[2], row]
    let ws := #[vs, vs, vs, vs, ByteArray.mk #[1], vs]
    let ms := ByteArray.mk #[selectedMode, selectedMode, duplicateMode, selectedMode, reducerMode,
      selectedMode]
    let cut := if native then step p.toUInt64 3 rs ws ms 1 pc pv slots (2^40) 2
      else stepPortable p.toUInt64 3 rs ws ms 1 pc pv slots (2^40) 2
    if !(cut.status == 1 && cut.subs == 6 && cut.stop == 2 && cut.next == 4 &&
        cut.kinds.data == #[reducedKind, skippedKind, zeroKind] &&
        cut.columns.map (·.data) == #[(u32s #[1, 2]).data] &&
        cut.values.map (·.data) == #[#[1, 3]]) then return false
  return true

#guard bound

/-- Random packed exponent vector with small entries, as u32 words. -/
private def vector (arity bound seed : Nat) : ByteArray × Nat := Id.run do
  let mut s := seed
  let mut out := {}
  for _ in [:arity] do
    s := next s
    out := push32 out (pick s bound)
  return (out, s)

/-- Random syzygy query (u64 words) with small entries, one in eight with an
entry among `2^32 - 2, …, 2^32 + 1`. -/
private def query (arity bound seed : Nat) : ByteArray × Nat := Id.run do
  let mut s := seed
  let mut out : ByteArray := {}
  s := next s
  let wide := pick s 8 == 0
  s := next s
  let at_ := pick s arity
  for i in [:arity] do
    s := next s
    let x := if wide && i == at_ then 4294967294 + pick s 4 else pick s bound
    out := write (out ++ ByteArray.mk (Array.replicate 8 0)) 8 out.size x
  return (out, s)

private def sameInstall (a b : Install) : Bool :=
  a.sets.map (fun s => (s.exps.data, s.masks.data)) == b.sets.map (fun s => (s.exps.data, s.masks.data)) &&
    a.pendingIndex.data == b.pendingIndex.data && a.pendingExps.data == b.pendingExps.data &&
    a.singular == b.singular && a.coprime == b.coprime && a.syzygy == b.syzygy &&
    a.inserted == b.inserted && a.work == b.work && a.status == b.status

/-- Syzygy tests, insertions and pair installation agree with their references. -/
private def syzygies : Bool := Id.run do
  let mut seed := 99
  for arity in [1, 3, 7, 64, 70] do
    let mut set : Syzygies := {}
    for _ in [:40] do
      let (q, s) := query arity 4 seed
      seed := s
      if isSyzygy arity set q != isSyzygyPortable arity set q then return false
      if isSyzygy arity set q != some (set.find arity q 0) then return false
      match addSyzygy arity set q, addSyzygyPortable arity set q with
      | some (x, ix, wx), some (y, iy, wy) =>
        if x.exps.data != y.exps.data || x.masks.data != y.masks.data || ix != iy || wx != wy then
          return false
        set := x
      | none, none => pure ()
      | _, _ => return false
    if (isSyzygy arity set (ByteArray.mk #[1])).isSome then return false
    let count := 30
    let mut leads := {}
    let mut sigs := {}
    let mut index := {}
    let mut rank := #[]
    for k in [:count] do
      let (l, s) := vector arity 3 seed
      let (g, s) := vector arity 3 s
      seed := next s
      leads := leads ++ l
      sigs := sigs ++ g
      index := push32 index (pick seed 4)
      rank := rank.push (pick (next seed) 6 + k % 2)
    let sets : Array Syzygies := #[set, {}, set, {}]
    for n in [0, 1, 7, count - 1] do
      let a := install arity n leads sigs index rank sets
      let b := installPortable arity n leads sigs index rank sets
      if !sameInstall a b || a.status != 1 then return false
      if !sameInstall a (installCore arity n leads sigs index rank sets) then return false
      -- Screening the pending copies against the sets before and after installation.
      for screened in [sets, a.sets] do
        let r := screen arity screened a.pendingIndex a.pendingExps
        if r != screenPortable arity screened a.pendingIndex a.pendingExps then return false
        let some (found, work) := r | return false
        let mut total := 0
        for k in [:a.pendingIndex.size / 4] do
          let mut q : ByteArray := {}
          for v in [:arity] do
            q := write (q ++ ByteArray.mk (Array.replicate 8 0)) 8 q.size (read a.pendingExps 4 (4*(arity*k+v)))
          let (hit, w) := screened[read a.pendingIndex 4 (4*k)]!.find arity q 0
          let repeat_ := (List.range k).any fun j =>
            found[j]! == 0 && a.pendingIndex.extract (4*j) (4*j+4) == a.pendingIndex.extract (4*k) (4*k+4) &&
              a.pendingExps.extract (4*arity*j) (4*arity*(j+1)) == a.pendingExps.extract (4*arity*k) (4*arity*(k+1))
          if found[k]! != (if hit then 1 else if repeat_ then 2 else 0) then return false
          total := total + w + (if hit then 0 else arity + 1)
        -- Beyond the scans and the hashing, each copy probes at most every
        -- earlier copy, at `arity + 1` each.
        let m := a.pendingIndex.size / 4
        if work < total || work > total + m * m * (arity + 1) then return false
        -- Every copy of a doubled batch repeats or is divided in its second half.
        let pi := a.pendingIndex ++ a.pendingIndex
        let pe := a.pendingExps ++ a.pendingExps
        let r := screen arity screened pi pe
        if r != screenPortable arity screened pi pe then return false
        let some (twice, _) := r | return false
        let m := a.pendingIndex.size / 4
        for k in [:m] do
          if twice[m + k]! != (if found[k]! == 1 then 1 else 2) then return false
      if screenAdmits arity #[set] (2^24 + 1) then return false
      let zeros := ByteArray.mk (Array.replicate (4 * arity) 0)
      if (screen arity #[set] (push32 {} 1) zeros).isSome ||
          (screenPortable arity #[set] (push32 {} 1) zeros).isSome ||
          (screen arity #[set] (push32 {} 0) {}).isSome ||
          (screen arity #[set] (push32 {} 0) zeros) != some (screenCore arity #[set] (push32 {} 0) zeros).get! then
        return false
    let big := (Array.range arity).foldl (fun b _ => push32 b 4294967295) {}
    let zero := (Array.range arity).foldl (fun b _ => push32 b 0) {}
    let one := (Array.range arity).foldl (fun b _ => push32 b 1) {}
    -- A pair signature above `2^32 - 1`: rejected when pending or inserted,
    -- discarded when a syzygy signature divides it.
    let idx := push32 (push32 {} 0) 0
    let two := (Array.range arity).foldl (fun b _ => push32 b 2) {}
    let zero64 := ByteArray.mk (Array.replicate (8 * arity) 0)
    for (l0, l1) in [(zero, one), (one, two)] do
      for sets in [#[({} : Syzygies)], #[(Syzygies.insert arity {} zero64 0).get!.1]] do
        let a := install arity 1 (l0 ++ l1) (big ++ big) idx #[1, 0] sets
        if !sameInstall a (installPortable arity 1 (l0 ++ l1) (big ++ big) idx #[1, 0] sets) then
          return false
    for wideRank in [#[0, 2^63], #[0, 2^64 + 1]] do
      if (install arity 1 (zero ++ one) (zero ++ zero) idx wideRank #[{}]).status != 0 ||
          (installPortable arity 1 (zero ++ one) (zero ++ zero) idx wideRank #[{}]).status != 0 then
        return false
  return true

#guard syzygies

/-- Lead tables agree field by field. -/
private def sameTable : Option Native.Signature.LeadTable → Option Native.Signature.LeadTable → Bool
  | some x, some y => x.ids == y.ids && x.vectors == y.vectors && x.masks == y.masks
  | none, none => true
  | _, _ => false

/-- The lead table and the reducer lookup through it agree with their
references on every arena width. Natively and in the reference, a table of
other leads (a stale table), a table missing a vector or a mask, or one whose
identifiers were altered is rejected, as is a lead past the arena. -/
private def reducers : Bool := Id.run do
  let mut seed := 7
  for (w, bound) in [(1, 4), (2, 300), (4, 70000)] do
    for arity in [1, 4, 65] do
      let mut arena : ByteArray := {}
      for _ in [:50 * arity] do
        seed := next seed
        arena := pushValue w arena (if pick seed 3 == 0 then 0 else pick seed (bound / 2))
      let leads := u32s ((Array.range 20).map (· * 2))
      let queries := u32s (Array.range 50)
      let built := Native.Signature.leadTable w.toUInt8 arity arena leads
      if !sameTable built (leadTablePortable w.toUInt8 arity arena leads) then return false
      let some t := built | return false
      let a := Native.Signature.reducersOn w.toUInt8 arity arena t leads queries
      if a != reducersOnPortable w.toUInt8 arity arena t leads queries || a.isNone then return false
      if (Native.Signature.reducersOn w.toUInt8 arity arena t leads (u32s #[50])).isSome then
        return false
      let other := u32s ((Array.range 20).map (· * 2 + 1))
      let shortV := { t with vectors := t.vectors.extract 0 (t.vectors.size - 4) }
      let shortM := { t with masks := t.masks.extract 0 (t.masks.size - 8) }
      let altered := { t with ids := u32s ((Array.range 20).map fun i => if i == 7 then 15 else i * 2) }
      for (tab, ls) in [(t, other), (shortV, leads), (shortM, leads), (altered, leads)] do
        if (Native.Signature.reducersOn w.toUInt8 arity arena tab ls queries).isSome ||
            (reducersOnPortable w.toUInt8 arity arena tab ls queries).isSome then return false
      if (Native.Signature.leadTable w.toUInt8 arity arena (u32s #[50])).isSome ||
          (leadTablePortable w.toUInt8 arity arena (u32s #[50])).isSome then return false
  return true

#guard reducers

/-- The divisibility scan agrees with its reference on every arena width, with
leads given as packed vectors of arena monomials, and rejects an identifier
outside the arena and a lead buffer shorter than `old` vectors. -/
private def divisibleScan : Bool := Id.run do
  let mut seed := 11
  for (w, bound) in [(1, 4), (2, 300), (4, 70000)] do
    for arity in [1, 3, 64, 65] do
      let mut arena : ByteArray := {}
      for _ in [:60 * arity] do
        seed := next seed
        arena := pushValue w arena (if pick seed 3 == 0 then 0 else pick seed (bound / 2))
      let leads := (Array.range 25).foldl (fun b k => b ++ arenaVector w arity arena (2 * k)) {}
      let queries := u32s (Array.range 60)
      for old in [0, 1, 7, 25] do
        let a := Native.Signature.divisible w.toUInt8 arity old arena leads queries
        if a != divisiblePortable w.toUInt8 arity old arena leads queries || a.isNone then return false
      if (Native.Signature.divisible w.toUInt8 arity 26 arena leads queries).isSome then return false
      if (Native.Signature.divisible w.toUInt8 arity 3 arena leads (u32s #[60])).isSome then return false
  return true

#guard divisibleScan

private def prime32003 : PrimeField := ⟨32003, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime31 : PrimeField := ⟨2147483647, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

/-- Complete signature runs with native and portable frames return the same
basis and counters on every F4 fixture. -/
private def runs : Bool := Id.run do
  for field in [prime32003, prime31] do
    for c in F4Fixtures.cases field do
      let context : Context := ⟨field, c.variables, .grevlex⟩
      let a := computeWith context { route := .signature } c.generators
      let b := computeWith context { route := .signature, nativeRows := false } c.generators
      match a, b with
      | .candidate x s, .candidate y t =>
        if x.polynomials != y.polynomials || s.signature != t.signature ||
            s.matrixReductions != t.matrixReductions || s.matrixZeroRows != t.matrixZeroRows then
          return false
      | _, _ => return false
  return true

#guard runs

private def prime7 : PrimeField := ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

/-- Contexts served by the portable cores: no variables and more than
`maxArity` variables; and a principal syzygy above `2^32 - 1` that an earlier
one divides, discarded before it is represented. Each equals plain F4, with
native and portable frames. -/
private def edges : Bool := Id.run do
  let cases : List (Context × Array RawPolynomial) := [
    (⟨prime7, 0, .grevlex⟩, #[#[⟨#[], 3⟩]]),
    (⟨prime7, 4097, .grevlex⟩, #[#[⟨#[1] ++ Array.replicate 4096 0, 1⟩]]),
    (⟨prime7, 1, .grevlex⟩, #[#[⟨#[1], 1⟩], #[⟨#[2], 1⟩], #[⟨#[4294967294], 1⟩]])]
  for (context, gens) in cases do
    let .candidate plain _ := computeWith context { route := .f4 } gens | return false
    for nativeRows in [true, false] do
      let .candidate x _ := computeWith context { route := .signature, nativeRows } gens | return false
      if x.polynomials != plain.polynomials then return false
  return true

#guard edges

end Hex.Groebner.SignatureNativeConformance
