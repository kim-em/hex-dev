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
elimination, syzygy tests and insertions, pair installation and reducer
lookup — against their portable references; ordered elimination against
row-by-row reduction; complete signature runs with native and portable frames.
Covered properties: equal results, counters and work; bounded calls resumed
from their own outputs equal one call; each row's remainder and kind equal
those of reducing the rows one after the other.
Covered edge cases: empty rows, nonmonic rows, every row mode, free and taken
leading columns, duplicates, zero budgets, all three residue widths, invalid
geometry, noncanonical rows, modes above 2, inconsistent slots, nonmonic
pivots and a leading residue without inverse (rejected); a band row cancelled
by an earlier band row; syzygy queries with exponents at and above `2^32`
(tested, and rejected only when inserted or pending); ranks of `2^63` and
above (rejected); contexts with no variables or more than `maxArity`.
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
    a.reductions == b.reductions && a.status == b.status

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

/-- Run calls of `budget` from the start, feeding each call its predecessors' pivots. -/
private def chunked (native : Bool) (p columns : Nat) (rows values : Array ByteArray) (modes : ByteArray)
    (budget : Nat) : Option Step := Id.run do
  let mut pc : Array ByteArray := #[]
  let mut pv : Array ByteArray := #[]
  let mut slots := ByteArray.mk (Array.replicate (4 * columns) 0)
  let mut total : Step := { status := 1 }
  let mut start := 0
  for _ in [:rows.size + 1] do
    if start ≥ rows.size then break
    let s := if native then step p.toUInt64 columns rows values modes start pc pv slots budget
      else stepPortable p.toUInt64 columns rows values modes start pc pv slots budget
    if s.status != 1 || s.next ≤ start then return none
    for i in [:s.columns.size] do
      slots := write slots 4 (4 * read s.columns[i]! 4 0) (pc.size + i + 1)
    pc := pc ++ s.columns
    pv := pv ++ s.values
    total := { total with kinds := total.kinds ++ s.kinds, columns := total.columns ++ s.columns,
                          values := total.values ++ s.values, work := total.work + s.work,
                          reductions := total.reductions + s.reductions }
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
      let a := step p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40)
      let b := stepPortable p.toUInt64 columns rows vals modes 0 #[] #[] empty (2^40)
      if !same a b || a.status != 1 || a.next != nrows then return false
      let (kinds, pivots) := sequential p columns rows vals modes
      if kinds.data != a.kinds.data then return false
      let w := width p
      let decoded := (Array.range a.columns.size).map fun i =>
        (Array.range (a.columns[i]!.size / 4)).map fun j =>
          (read a.columns[i]! 4 (4*j), read a.values[i]! w (w*j))
      if decoded != pivots then return false
      for budget in [0, 1, 40, 500] do
        let some x := chunked true p columns rows vals modes budget | return false
        let some y := chunked false p columns rows vals modes budget | return false
        if !same x y || x.kinds.data != a.kinds.data ||
            x.columns.map (·.data) != a.columns.map (·.data) then return false
  return true

#guard elimination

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
    let a := step p.toUInt64 4 rows vs modes 0 pc pv slots 100
    let b := stepPortable p.toUInt64 4 rows vs modes 0 pc pv slots 100
    if !same a b || a.status != 0 then return false
  let good := step p.toUInt64 4 #[row] #[vals] (ByteArray.mk #[2]) 0 #[row] #[monic] (write empty 4 4 1) 100
  -- A leading residue without inverse modulo a composite `p` rejects.
  let three := step 9 4 #[u32s #[0]] #[ByteArray.mk #[3]] (ByteArray.mk #[1]) 0 #[] #[] empty 100
  let three' := stepPortable 9 4 #[u32s #[0]] #[ByteArray.mk #[3]] (ByteArray.mk #[1]) 0 #[] #[] empty 100
  -- A band row cancelled by an earlier band row counts one reduction.
  let twice := step 7 1 #[u32s #[0], u32s #[0]] #[ByteArray.mk #[1], ByteArray.mk #[1]]
    (ByteArray.mk #[1, 1]) 0 #[] #[] (ByteArray.mk #[0,0,0,0]) 100
  return good.status == 1 && good.kinds.data == #[skippedKind] && three.status == 0 &&
    same three three' && twice.status == 1 && twice.kinds.data == #[reducedKind, zeroKind] &&
    twice.reductions == 1

#guard rejection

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

/-- Reducer lookup agrees with its reference on every arena width. -/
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
      let a := Native.Signature.reducers w.toUInt8 arity arena leads queries
      if a != reducersPortable w.toUInt8 arity arena leads queries || a.isNone then return false
      if (Native.Signature.reducers w.toUInt8 arity arena leads (u32s #[50])).isSome then return false
  return true

#guard reducers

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
    let .candidate plain _ := computeWith context {} gens | return false
    for nativeRows in [true, false] do
      let .candidate x _ := computeWith context { route := .signature, nativeRows } gens | return false
      if x.polynomials != plain.polynomials then return false
  return true

#guard edges

end Hex.Groebner.SignatureNativeConformance
