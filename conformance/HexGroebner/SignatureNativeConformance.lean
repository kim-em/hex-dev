/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner

/-!
Oracle: none (core). Each native signature scan is compared with its Lean body,
and each scan answer with an independent exponent-vector reference.
Mode: always.
Covered operations: `Native.Signature.syzygyShift`, `find` and `plan` (natively
and through their Lean bodies), and `Signature.State.install`, which applies
`plan` in bulk, against the position-by-position `Signature.State.pair`.
Covered properties: native and Lean answers are equal on every input, including
declined ones; the syzygy and reducer answers count the visits and mask hits of a
first-divisor scan of the shifted exponent vector; `install` leaves the same
labelled state, pending signatures, syzygy signatures, table and statistics as
`pair` at every position in order, and fails with the same error and charged
work under every tested work and pair allowance.
Covered edge cases: zero, one, three, six, 22, 64, 65 and 70 variables (both
divisor-mask layouts), one-, two- and four-byte exponents, empty syzygy sets,
masks shorter than their identifiers, identifiers outside the arena at a mask
hit and before one, more than 4096 variables, ranks of at least `2^63`,
indices without a syzygy set, a start at or past the new element, position
bounds before, at and past it (including a non-scalar one), work budgets
cutting a plan, allowances
crossed inside a bulk segment and at an event.
-/

namespace Hex.Groebner.SignatureNativeConformance
open Native.Signature

/-- A linear congruential step. -/
private def next (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2^64

/-- A table of up to `count` monomials in `arity` variables, exponents below
`bound`, from `seed`. -/
private def mkTable (seed arity count bound : Nat) : MonomialTable := Id.run do
  let mut t : MonomialTable := { arity }
  let mut x := seed
  for _ in [:count] do
    let mut v : Array UInt64 := #[]
    for _ in [:arity] do
      x := next x
      v := v.push ((x / 2^33) % bound).toUInt64
    t := (t.internOwned v 100000 100000000 1000000000).table
  return t

private def exps (t : MonomialTable) (id : Nat) : Array Nat :=
  (Array.range t.arity).map fun i => (t.exponent id i).toNat

/-- `Signature.divmask` of an exponent vector. -/
private def maskOf (v : Array Nat) : UInt64 := Signature.divmask (v.map (·.toUInt64))

private def push32 (b : ByteArray) (x : Nat) : ByteArray := Packed.push .u32 b x.toUInt64
private def push64 (b : ByteArray) (x : UInt64) : ByteArray :=
  Packed.push .u32 (Packed.push .u32 b (x &&& 0xffffffff)) (x >>> 32)

private def encode (visited hits : Nat) (found : Bool) : UInt64 :=
  (hits.toUInt64 <<< 32) ||| (visited.toUInt64 <<< 1) ||| (if found then 1 else 0)

/-- Reference syzygy scan of `c + max(a, b) - a` over valid identifiers. -/
private def syzygyReference (t : MonomialTable) (set : Array (Nat × UInt64)) (a b c : Nat) : UInt64 :=
  Id.run do
  let s := (Array.range t.arity).map fun i =>
    (exps t c)[i]! + max (exps t a)[i]! (exps t b)[i]! - (exps t a)[i]!
  let mask := maskOf s
  let mut hits := 0
  for j in [:set.size] do
    let (id, m) := set[j]!
    if m &&& mask == m then
      hits := hits + 1
      if (Array.range t.arity).all fun i => (exps t id)[i]! ≤ s[i]! then
        return encode (j + 1) hits true
  return encode set.size hits false

/-- Reference reducer lookup over valid identifiers. -/
private def findReference (t : MonomialTable) (set : Array (Nat × UInt64)) (m : Nat) : UInt64 := Id.run do
  let v := exps t m
  let mask := maskOf v
  let mut hits := 0
  for j in [:set.size] do
    let (id, k) := set[j]!
    if k &&& mask == k then
      hits := hits + 1
      if (Array.range t.arity).all fun i => (exps t id)[i]! ≤ v[i]! then
        return encode (j + 1) hits true
  return encode set.size hits false

/-- Syzygy and reducer scans: native equals Lean on every input, and equals the
reference on valid ones. Entries take the true divisor mask of their monomial
or, for every fifth, a random subset of it. -/
def scanChecks (seed : Nat) : Bool := Id.run do
  let mut x := seed + 17
  for arity in [0, 1, 3, 6, 22, 64, 65, 70] do
    for bound in [3, 300, 70000] do
      let t := mkTable (x + arity + bound) arity 60 bound
      let count := t.count
      for trial in [:12] do
        x := next x
        let size := x % 25
        let mut set : Array (Nat × UInt64) := #[]
        for k in [:size] do
          x := next x
          let id := x % count
          let m := maskOf (exps t id)
          set := set.push (id, if k % 5 == 4 then m &&& (next x).toUInt64 else m)
        let ids := set.foldl (fun b (id, _) => push32 b id) {}
        let masks := set.foldl (fun b (_, m) => push64 b m) {}
        for _ in [:8] do
          x := next x
          let a := x % count
          x := next x
          let b := x % count
          x := next x
          let c := if trial % 3 == 0 then a else x % count
          let native := syzygyShiftNative t ids masks a.toUInt64 b.toUInt64 c.toUInt64
          if native != syzygyShift t ids masks a.toUInt64 b.toUInt64 c.toUInt64 then return false
          if native != syzygyReference t set a b c then return false
          let found := findNative t ids masks c.toUInt64
          if found != find t ids masks c.toUInt64 || found != findReference t set c then return false
        -- Declined: an endpoint past the arena, short masks; then an entry past the
        -- arena, which declines only when it is a mask hit before any divisor and
        -- there are variables.
        let bad := (count + 3).toUInt64
        -- With no variables every identifier's empty row lies inside the arena.
        for (u, v, w) in [(bad, 0, 0), (0, bad, 0), (0, 0, bad)] do
          let r := syzygyShiftNative t ids masks u v w
          if r != syzygyShift t ids masks u v w || (arity > 0 && r != declined) then return false
        if findNative t ids masks bad != declined || find t ids masks bad != declined then return false
        if size > 0 then
          let short := masks.extract 0 (masks.size - 1)
          if syzygyShiftNative t ids short 0 0 0 != declined ||
              findNative t ids short 0 != declined then return false
        let ids' := push32 ids (count + 9)
        for m in [0, 0xffffffffffffffff] do
          let masks' := push64 masks m
          for c in [0, count - 1] do
            let r := syzygyShiftNative t ids' masks' c.toUInt64 c.toUInt64 c.toUInt64
            if r != syzygyShift t ids' masks' c.toUInt64 c.toUInt64 c.toUInt64 then return false
            let f := findNative t ids' masks' c.toUInt64
            if f != find t ids' masks' c.toUInt64 then return false
  -- Above 4096 variables both scans decline.
  let wide : MonomialTable := { arity := 4097 }
  let wide := (wide.internOwned (Array.replicate 4097 1) 10 100000000 1000000000).table
  return syzygyShiftNative wide {} {} 0 0 0 == declined && syzygyShift wide {} {} 0 0 0 == declined &&
    findNative wide {} {} 0 == declined && find wide {} {} 0 == declined

#guard scanChecks 0

/-- Pair plans: native equals Lean on random ranks (with repeats and an
occasional rank of `2^63`), leading monomials, indices (some without a set),
Schreyer monomials (some outside the arena), starts and position bounds, and on
short buffers; a plan never charges more than its budget, and with an unbounded
budget one that reaches its position bound stops exactly there. -/
def planChecks (seed : Nat) : Bool := Id.run do
  let mut x := seed + 5
  for arity in [1, 3, 6, 70] do
    let t := mkTable (x + arity) arity 50 3
    let count := t.count
    let mut sets : Array Syzygies := #[]
    for _ in [:4] do
      let mut set : Syzygies := {}
      x := next x
      for _ in [:x % 12] do
        x := next x
        let id := x % count
        set := set.push (maskOf (exps t id)) id
      sets := sets.push set
    for trial in [:40] do
      x := next x
      let n := x % 30
      let mut rank : Array Nat := #[]
      let mut leads : ByteArray := {}
      let mut index : ByteArray := {}
      let mut schreyer : ByteArray := {}
      for k in [:n + 1] do
        x := next x
        rank := rank.push (if trial % 13 == 12 && k == n / 2 then small else (x % 7) * 4294967296)
        x := next x
        leads := push32 leads (if trial % 11 == 10 && k == n / 3 then count + 1 else x % count)
        x := next x
        index := push32 index (x % 5)
        x := next x
        schreyer := push32 schreyer (x % count)
      for start in [0, n / 2, n, n + 2] do
        for bound in [0, start, start + 1, start + n / 3, n, n + 5, 2^64] do
          for budget in [0, arity, 3 * arity + 7, 40 * arity, 2^64] do
            let p := planNative t rank leads index schreyer sets n start bound budget
            if p != plan t rank leads index schreyer sets n start bound budget then return false
            let charge := (p.stop - start) * (arity + 1) + p.visited + arity * p.hits
            if charge > budget then return false
            if p.event == 0 && budget == 2^64 && p.stop != max start (min n bound) then return false
      if planNative t rank (leads.extract 0 (leads.size - 1)) index schreyer sets n 0 n 0 !=
          ⟨0, 3, 0, 0, 0, 0, 0, 0⟩ then return false
      if planNative t (rank.pop) leads index schreyer sets n 0 n 0 != ⟨0, 3, 0, 0, 0, 0, 0, 0⟩ then
        return false
  return true

#guard planChecks 0

private def prime : PrimeField := ⟨32003, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

/-- Cyclic-`n`: the elementary symmetric functions of `n` cyclically adjacent
products, with the product of all variables minus one. -/
private def cyclic (n : Nat) : Array RawPolynomial :=
  (Array.range n).map fun k =>
    let terms := (Array.range n).map fun i =>
      (⟨(Array.range n).map fun v => if (v + n - i) % n ≤ k then 1 else 0, 1⟩ : RawTerm)
    if k + 1 == n then #[terms[0]!, ⟨Array.replicate n 0, 32002⟩] else terms

/-- What `install` and the sequential reference may differ in: everything they write. -/
private def snapshot (state : Signature.State) (w : Workspace) :
    List (Nat × List Signature.Pending) × List (ByteArray × ByteArray) × Statistics × Nat × Nat :=
  (state.pending.toList.map fun (d, b) => (d, b.toList),
   state.syzygies.toList.map fun s => (s.ids, s.masks), w.statistics, w.table.count, w.table.work)

private def same (a b : Except ComputeError Signature.State × Workspace) : Bool :=
  match a, b with
  | (.ok s, v), (.ok t, w) =>
    let (p, q, r, c, k) := snapshot s v
    let (p', q', r', c', k') := snapshot t w
    let flat := fun (p : List (Nat × List Signature.Pending)) =>
      p.map fun (d, l) => (d, l.map fun (g : Signature.Pending) => (g.index, g.a, g.b, g.c))
    flat p == flat p' &&
      q.map (fun (i, m) => (i.toList, m.toList)) == q'.map (fun (i, m) => (i.toList, m.toList)) &&
      r == r' && c == c' && k == k'
  | (.error e, v), (.error f, w) => e == f && v.statistics == w.statistics && v.table.count == w.table.count
  | _, _ => false

/-- On labelled states of cyclic-5 and cyclic-6 after their first rounds,
`install` of the newest element equals installing each position with `pair`,
under every pair allowance around the needed count and work allowances
crossing the run at many points. -/
def installChecks : Bool := Id.run do
  let mut failures := 0
  let mut events := 0
  for n in [5, 6] do
    let context : Context := ⟨prime, n, .grevlex⟩
    let limits : Limits := { route := .signature }
    let start : Workspace := { table := { arity := n } }
    let (.ok checkpoint, w) := (Signature.F4.input context limits (cyclic n)).run start | return false
    let mut checkpoint := checkpoint
    let mut w := w
    for _ in [:4] do
      let (.ok next, w') := (Signature.F4.round context limits checkpoint).run w | return false
      checkpoint := next
      w := w'
      if checkpoint.phase != .rounds then break
      let state := checkpoint.state
      let last := state.basis.size - 1
      let reference := fun (limits : Limits) => do
        let mut s := state
        for i in [:last] do s ← s.pair context limits last i
        return s
      let full := ((reference limits).run w)
      let (.ok _, done) := full | return false
      let needed := done.statistics.work - w.statistics.work
      let pairs := done.statistics.pairs - w.statistics.pairs
      let sig := fun (w : Workspace) => w.statistics.signature
      if (sig done).signatures > (sig w).signatures && (sig done).coprimePairs > (sig w).coprimePairs then
        events := events + 1
      if !same ((state.install context limits last).run w) full then return false
      for p in [0, pairs / 2, pairs - 1, pairs, pairs + 1] do
        let l := { limits with pairs := w.statistics.pairs + p }
        let r := (state.install context l last).run w
        if !same r ((reference l).run w) then return false
        if r.1 matches .error _ then failures := failures + 1
      for k in [:41] do
        let l := { limits with work := w.statistics.work + needed * k / 40 }
        let r := (state.install context l last).run w
        if !same r ((reference l).run w) then return false
        if r.1 matches .error _ then failures := failures + 1
  -- Both outcomes occur, and some runs install both pending and coprime pairs.
  return failures > 0 && events > 0

#guard installChecks

end Hex.Groebner.SignatureNativeConformance
