/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial

@[expose] public section

/-! Bounded native monomial scans of signature-based F4: the syzygy-criterion
divisibility test against one index's syzygy signatures, and the
priority-ordered reducer lookup. Both are batched monomial divisibility tests;
the criteria they serve, and what the caller does with each answer, stay in
Lean (`Signature.State.isSyzygyShift`, `Signature.Reducers.find`).

Each binding is a pure function whose Lean body is its definition. The native
provider in `ffi/signature_scan.c` borrows every argument and retains no
pointer; the two scans allocate nothing and return one `UInt64`, and `plan`
allocates its `Plan`. It reads the `MonomialTable`
fields `arity` (object field 0), `exponents` (1), `metadata` (2), `count` (3)
and its trailing `Width` byte, as `ffi/raw_decode.c` does. The answer packs
the visit counts the caller charges, so no work model lives in C. `declined`
is returned exactly when the body's admission test fails; the caller then runs
its own Lean scan. The carrier `HexGroebnerSignatureNative` links the C file. -/

namespace Hex.Groebner.Native.Signature

/-- The answer of a scan outside its admission bounds. -/
def declined : UInt64 := 0xffffffffffffffff

/-- Bits `i·width + j` for `j < min e width`: variable `i`'s share of a divisor mask. -/
@[inline] def maskBits (width i : Nat) (e : UInt64) : UInt64 :=
  let m := min e.toNat width
  let run : UInt64 := if m ≥ 64 then 0xffffffffffffffff else ((1 : UInt64) <<< m.toUInt64) - 1
  if m == 0 then 0 else run <<< (i * width).toUInt64

/-- Packed exponent `i` of identifier `id`. -/
@[inline] def exponent (table : @& MonomialTable) (id i : Nat) : UInt64 :=
  (Native.read table.exponents table.width.bytes ((id * table.arity + i) * table.width.bytes)).toUInt64

/-- Whether identifier `id`'s exponent row lies inside the arena. -/
@[inline] def fits (table : @& MonomialTable) (id : Nat) : Bool :=
  (id + 1) * table.arity * table.width.bytes ≤ table.exponents.size

/-- Admission shared by both scans: at most 4096 variables, at most `2^31 - 1`
entries, and identifiers below `2^32`. -/
@[inline] def admitted (table : @& MonomialTable) (entries : Nat) : Bool :=
  table.arity ≤ 4096 && entries < 2147483648

/-- Syzygy-criterion scan of the Schreyer monomial `s = c + max(a, b) - a`
(coordinatewise) against one index's syzygy signatures: packed `UInt32`
identifiers `ids` and their `divmask`s as two packed `UInt32` halves in
`masks`. Entries are visited in order; an entry whose mask is a subset of the
mask of `s` is a hit and is tested exactly; the scan stops at the first entry
dividing `s`. With `v` visited entries and `h` hits the answer is
`h·2^32 + v·2 + found`. It is `declined` when `a`, `b` or `c` lies outside the
arena, `masks` is shorter than `2·ids`, there are more than 4096 variables or
`2^31 - 1` entries, or a hit's identifier lies outside the arena. With
`a = b = c` the scanned monomial is `c` itself. -/
def syzygyShift (table : @& MonomialTable) (ids masks : @& ByteArray) (a b c : UInt64) : UInt64 :=
  Id.run do
  let n := table.arity
  let k := ids.size / 4
  let a := a.toNat
  let b := b.toNat
  let c := c.toNat
  if !admitted table k || masks.size / 8 < k || !fits table a || !fits table b || !fits table c then
    return declined
  let shift := fun (i : Nat) =>
    let x := exponent table a i
    exponent table c i + max x (exponent table b i) - x
  let mut mask : UInt64 := 0
  if n > 64 then
    for i in [:n] do
      if shift i != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
  else if n != 0 then
    let width := 64 / n
    for i in [:n] do
      mask := mask ||| maskBits width i (shift i)
  let mut hits := 0
  for j in [:k] do
    let m := (Native.read masks 4 (8*j)).toUInt64 ||| ((Native.read masks 4 (8*j+4)).toUInt64 <<< 32)
    if m &&& mask == m then
      hits := hits + 1
      let id := Native.read ids 4 (4*j)
      if !fits table id then return declined
      let mut divides := true
      for i in [:n] do
        if exponent table id i > shift i then
          divides := false
          break
      if divides then return (hits.toUInt64 <<< 32) ||| ((j + 1).toUInt64 <<< 1) ||| 1
  return (hits.toUInt64 <<< 32) ||| (k.toUInt64 <<< 1)

/-- `MonomialTable.divides` on identifiers whose rows and metadata lie inside
the arenas: the cached degree and support-mask filters, then the exponents. -/
@[inline] def divides (table : @& MonomialTable) (a b : Nat) : Bool := Id.run do
  if a ≥ table.count || b ≥ table.count then return false
  let degree := fun id => Native.read table.metadata 8 (24 * id)
  let mask := fun id => (Native.read table.metadata 8 (24 * id + 8)).toUInt64
  if degree a > degree b || mask a &&& mask b != mask a then return false
  for i in [:table.arity] do
    if exponent table a i > exponent table b i then return false
  return true

/-- The `Signature.divmask` of identifier `id`'s exponent vector. -/
def divmask (table : @& MonomialTable) (id : Nat) : UInt64 := Id.run do
  let n := table.arity
  let mut mask : UInt64 := 0
  if n == 0 then return 0
  if n > 64 then
    for i in [:n] do
      if exponent table id i != 0 then mask := mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
    return mask
  let width := 64 / n
  for i in [:n] do
    mask := mask ||| maskBits width i (exponent table id i)
  return mask

/-- Priority-ordered reducer lookup: the first entry, in order, of the packed
`UInt32` leading monomials `leads` whose `divmask` (packed `UInt64` in
`masks`) is a subset of the `divmask` of `monomial` and whose leading monomial
divides `monomial` (`divides`). With `v` visited entries and `h` mask hits the
answer is `h·2^32 + v·2 + found`; when found, entry `v - 1` is the reducer. It
is `declined` when `monomial` is not below the table's `count`, the arenas are
shorter than `count` rows and metadata records, `masks` is shorter than
`2·leads`, or the bounds of `admitted` fail. -/
def find (table : @& MonomialTable) (leads masks : @& ByteArray) (monomial : UInt64) : UInt64 :=
  Id.run do
  let k := leads.size / 4
  let monomial := monomial.toNat
  if !admitted table k || masks.size / 8 < k || table.count ≥ 4294967296 ||
      monomial ≥ table.count ||
      table.exponents.size < table.count * table.arity * table.width.bytes ||
      table.metadata.size < 24 * table.count then
    return declined
  let mask := divmask table monomial
  let mut hits := 0
  for j in [:k] do
    let m := (Native.read masks 8 (8*j)).toUInt64
    if m &&& mask == m then
      hits := hits + 1
      if divides table (Native.read leads 4 (4*j)) monomial then
        return (hits.toUInt64 <<< 32) ||| ((j + 1).toUInt64 <<< 1) ||| 1
  return (hits.toUInt64 <<< 32) ||| (k.toUInt64 <<< 1)

/-- Decoded scan answer: visited entries, mask hits and whether an entry matched. -/
structure Answer where
  visited : Nat
  hits : Nat
  found : Bool

/-- Decode a scan answer; `none` when declined. -/
@[inline] def decode (r : UInt64) : Option Answer :=
  if r == declined then none
  else some ⟨((r >>> 1) &&& 0x7fffffff).toNat, (r >>> 32).toNat, r &&& 1 == 1⟩

/-- A minimal set of syzygy Schreyer monomials of one index: packed `UInt32`
identifiers with their `divmask`s as two packed `UInt32` halves. -/
structure Syzygies where
  ids : ByteArray := {}
  masks : ByteArray := {}
  deriving Inhabited

namespace Syzygies
@[inline] def size (set : Syzygies) : Nat := set.ids.size / 4
@[inline] def id (set : Syzygies) (i : Nat) : Nat := (Packed.read .u32 set.ids i).toNat
@[inline] def mask (set : Syzygies) (i : Nat) : UInt64 :=
  Packed.read .u32 set.masks (2*i) ||| (Packed.read .u32 set.masks (2*i+1) <<< 32)
def push (set : Syzygies) (mask : UInt64) (id : Nat) : Syzygies :=
  { ids := Packed.push .u32 set.ids id.toUInt64
    masks := Packed.push .u32 (Packed.push .u32 set.masks (mask &&& 0xffffffff)) (mask >>> 32) }
end Syzygies

/-- `Signature.coprime` on identifiers whose rows and metadata records lie
inside the arenas: disjoint cached support masks, or no variable with both
exponents nonzero. -/
@[inline] def coprime (table : @& MonomialTable) (a b : Nat) : Bool := Id.run do
  let mask := fun id => (Native.read table.metadata 8 (24 * id + 8)).toUInt64
  if mask a &&& mask b == 0 then return true
  for i in [:table.arity] do
    if exponent table a i != 0 && exponent table b i != 0 then return false
  return true

/-- The pair plan of `plan`. Positions `start ≤ i < stop` are singular or
syzygy pairs: `singular` and `syzygy` count them, and `visited` and `hits`
sum the syzygy scans of the latter. `event` describes position `stop`: `0`
when `stop` is the new element (no position left), `1` a regular pair with
coprime leading monomials, `2` a regular pair that passes the syzygy criterion
(its scan visited `eventVisited` entries with `eventHits` hits), and `3` a
position the plan does not decide. `event` is also `0` at a `stop` below the new
element when the plan reached its position bound there. -/
structure Plan where
  stop : Nat
  event : Nat
  singular : Nat
  syzygy : Nat
  visited : Nat
  hits : Nat
  eventVisited : Nat
  eventHits : Nat
  deriving BEq, Inhabited, Repr

/-- The bound below which a `Nat` is a scalar on the 64-bit ABI. -/
def small : Nat := 9223372036854775808

/-- Pair plan of `Signature.State.install` for the new element `n`, from
position `start`. Element `k` has ratio rank `rank[k]`, leading monomial the
packed `UInt32` word `k` of `leads`, and signature index and Schreyer monomial
the packed `UInt32` words `k` of `index` and `schreyer`; `syzygies` holds the
syzygy signatures of each index. Position `i` pairs `i` with `n`. Equal ranks
make it singular. Otherwise let `x` be the one of larger rank and `y` the other:
coprime leading monomials end the plan with event `1`; otherwise the Schreyer
monomial `lcm(lm(x), lm(y)) / lm(x) · sc(x)` is scanned with `syzygyShift`
against the syzygy signatures of `x`'s index (none when that index has no
set), and a scan without a divisor ends the plan with event `2`. The plan stops
at the first position needing the caller, so syzygy signatures added there
are seen by the next plan. Positions from `bound` on are not visited, and the
plan also stops (event `0`) before the position that would bring its charge,
`v + 1` per position for `v` variables plus `visited + v · hits`, above
`min budget (2^63 - 1)`; so a caller bounds the lookahead by its allowances. Event `3` marks a position with a
rank of at least `2^63`, an identifier outside the arenas or a declined scan, and
the whole plan is event `3` at `start` off the 64-bit ABI (where ranks and
counters need not be scalars), with more than 4096 variables, `n ≥ 2^31`, or
when `rank`, `leads`, `index` or `schreyer` has no entry `n`. -/
def plan (table : @& MonomialTable) (rank : @& Array Nat) (leads index schreyer : @& ByteArray)
    (syzygies : @& Array Syzygies) (n start bound budget : Nat) : Plan := Id.run do
  let stuck : Plan := ⟨start, 3, 0, 0, 0, 0, 0, 0⟩
  if USize.size != 2^64 || table.arity > 4096 || n ≥ 2147483648 || rank.size ≤ n ||
      leads.size / 4 ≤ n || index.size / 4 ≤ n || schreyer.size / 4 ≤ n then
    return stuck
  let rn := rank[n]!
  let mut singular := 0
  let mut syzygy := 0
  let mut visited := 0
  let mut hits := 0
  let last := min n bound
  let cap := min budget (small - 1)
  let a := table.arity
  for i in [start:last] do
    let ri := rank[i]!
    if ri ≥ small || rn ≥ small then return ⟨i, 3, singular, syzygy, visited, hits, 0, 0⟩
    if ri == rn then
      if (i + 1 - start) * (a + 1) + visited + a * hits > cap then
        return ⟨i, 0, singular, syzygy, visited, hits, 0, 0⟩
      singular := singular + 1
      continue
    let (x, y) := if ri > rn then (i, n) else (n, i)
    let lx := Native.read leads 4 (4*x)
    let ly := Native.read leads 4 (4*y)
    let sx := Native.read schreyer 4 (4*x)
    if !fits table lx || !fits table ly || !fits table sx ||
        table.metadata.size < 24 * (max lx ly + 1) then
      return ⟨i, 3, singular, syzygy, visited, hits, 0, 0⟩
    if coprime table lx ly then return ⟨i, 1, singular, syzygy, visited, hits, 0, 0⟩
    let some set := syzygies[Native.read index 4 (4*x)]?
      | return ⟨i, 2, singular, syzygy, visited, hits, 0, 0⟩
    let some r := decode (syzygyShift table set.ids set.masks lx.toUInt64 ly.toUInt64 sx.toUInt64)
      | return ⟨i, 3, singular, syzygy, visited, hits, 0, 0⟩
    if !r.found then return ⟨i, 2, singular, syzygy, visited, hits, r.visited, r.hits⟩
    if (i + 1 - start) * (a + 1) + (visited + r.visited) + a * (hits + r.hits) > cap then
      return ⟨i, 0, singular, syzygy, visited, hits, 0, 0⟩
    syzygy := syzygy + 1
    visited := visited + r.visited
    hits := hits + r.hits
  return ⟨max start last, 0, singular, syzygy, visited, hits, 0, 0⟩

/-- Native `plan`. -/
@[extern "lean_hex_groebner_signature_plan"]
def planNative (table : @& MonomialTable) (rank : @& Array Nat)
    (leads index schreyer : @& ByteArray) (syzygies : @& Array Syzygies)
    (n start bound budget : @& Nat) : Plan :=
  plan table rank leads index schreyer syzygies n start bound budget

/-- Native `syzygyShift`. -/
@[extern "lean_hex_groebner_signature_syzygy"]
def syzygyShiftNative (table : @& MonomialTable) (ids masks : @& ByteArray) (a b c : UInt64) :
    UInt64 :=
  syzygyShift table ids masks a b c

/-- Native `find`. -/
@[extern "lean_hex_groebner_signature_find"]
def findNative (table : @& MonomialTable) (leads masks : @& ByteArray) (monomial : UInt64) :
    UInt64 :=
  find table leads masks monomial

end Hex.Groebner.Native.Signature
