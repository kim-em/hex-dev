/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial
public meta import HexGroebner.MonomialIndex

public section

namespace Hex.Groebner.HitConformance

private def same (a b : InternResult) : Bool :=
  (match a.result, b.result with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false) &&
    a.table.arity == b.table.arity && a.table.width == b.table.width &&
    a.table.exponents == b.table.exponents && a.table.metadata == b.table.metadata &&
    a.table.count == b.table.count && a.table.workspace == b.table.workspace &&
    a.table.index.slots == b.table.index.slots &&
    a.table.hashBits == b.table.hashBits && a.table.work == b.table.work

private def sameAttempt (a b : MonomialTable.Attempt) : Bool :=
  match a,b with
  | .accepted x,.accepted y => same x y
  | .deferred x,.deferred y => same ⟨.ok 0,x⟩ ⟨.ok 0,y⟩
  | _,_ => false

/-- Compare the fused native path with its full reference, including every
returned byte, aliases, budget prefixes, hash collisions and fallback arities. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for arity in [1,2,5,65,2047,2048,2049,4096] do
    for hashBits in [0,3,64] do
      for count in [13,30,32] do
        let mut table : MonomialTable := { arity, hashBits }
        for id in [:count] do
          let values := (Array.range arity).map fun i => (id + i%3 + seed%7).toUInt64
          let next := table.internOwned values 100 10000000 10000000
          if !next.result.isOk then return false
          table := next.table
        for workspace in [ByteArray.empty, table.exponents, table.metadata, table.index.slots] do
          let input := { table with workspace }
          for (a,b) in [(0,0),(0,count-1),(7,5),(count-1,count-1)] do
            for op in [MonomialTable.Operation.lcm,.product,.quotient] do
              for budget in [0,1,arity,2*arity,2*arity+1,3*arity,10000000,2^90] do
                let x := input.attempt op a b 100 10000000 budget true
                let y := input.attemptPortable op a b 100 10000000 budget true
                if !sameAttempt x y then return false
  -- Exact same-width insertion and lookup at every exponent storage width.
  for large in ([0,256,65536] : List UInt64) do
    let mut table : MonomialTable := { arity := 2, hashBits := seed%4 }
    for id in [:5] do
      let next := table.internOwned #[large+id.toUInt64, (id%2).toUInt64] 100 1000000
      if !next.result.isOk then return false
      table := next.table
    for (a,b) in [(0,1),(2,4),(3,4)] do
      for op in [MonomialTable.Operation.lcm,.product,.quotient] do
        let x := table.attempt op a b 100 1000000 1000000 true
        let y := table.attemptPortable op a b 100 1000000 1000000 true
        if !sameAttempt x y then return false
  return true

/-- Malformed or unusual slot arrays for a nonempty table: a missing array, a
size that is not a multiple of eight, a non-power-of-two capacity, a capacity
below four slots per identifier, an out-of-range identifier in an occupied and
in an empty slot, a corrupted tag, a duplicated identifier after its cluster
and one at the front of its cluster, which delays every later identifier of the
cluster by one probe, and empty slots whose high words carry the tag of an
occupied slot. -/
def slotVariants (table : MonomialTable) : List ByteArray := Id.run do
  let slots := table.index.slots
  let capacity := slots.size / 8
  let entry := fun pos => Packed.read .u32 slots (2*pos)
  let some used := (List.range capacity).find? (entry · != 0) | return []
  let some empty := (List.range capacity).find? (entry · == 0) | return []
  let some next := ((List.range capacity).map (fun k => (used+1+k) % capacity)).find? (entry · == 0)
    | return []
  let tag := Packed.read .u32 slots (2*used+1)
  let tight := Nat.nextPowerOfTwo (4*table.count) / 2
  let tagged := (List.range capacity).foldl (fun bytes pos =>
    if entry pos == 0 then Packed.set .u32 bytes (2*pos+1) tag else bytes) slots
  return [{}, slots.push 0, MonomialIndex.zeros slots 8,
    MonomialIndex.refill table.hashAt (MonomialIndex.zeros {} (8*tight)) 0 table.count,
    Packed.set .u32 slots (2*used) (table.count+1).toUInt64,
    Packed.set .u32 slots (2*used) 4294967295,
    Packed.set .u32 slots (2*empty) (table.count+1).toUInt64,
    Packed.set .u32 slots (2*used+1) (tag ^^^ 1),
    Packed.set .u32 (Packed.set .u32 slots (2*next) (entry used)) (2*next+1) tag,
    MonomialIndex.refill table.hashAt
      (MonomialIndex.put (MonomialIndex.zeros {} (8*capacity)) (table.hashAt 0) 0) 0 table.count,
    tagged]

/-- Malformed geometry, machine-size boundaries and arbitrary Nat metadata
must defer the identical table, with no partially prepared workspace. -/
def malformedChecks (seed : Nat) : Bool := Id.run do
  let original : MonomialTable := { arity := 2 }
  let x := original.internOwned #[1,(seed%7).toUInt64] 100 1000000
  if !x.result.isOk then return false
  let table := x.table
  let malformed := #[table,{ table with arity := 2^90 },{ table with count := 2^90 },
    { table with hashBits := 2^90 },{ table with work := 2^90 },
    { table with exponents := table.exponents.push 0 },
    { table with metadata := table.metadata.push 0 },
    { table with workspace := table.exponents }] ++
    (slotVariants table).map fun slots => { table with index.slots := slots }
  for input in malformed do
    for native in [false,true] do
      for (a,b) in [(0,0),(0,1),(2^90,0),(0,2^90)] do
        for limit in [0,1,1000000,USize.size/2-1,USize.size/2,2^90] do
          let x := input.attempt .lcm a b limit limit limit native
          let y := input.attemptPortable .lcm a b limit limit limit native
          if !sameAttempt x y then return false
  -- Exact collisions: every identifier shares one tag and one home slot, so
  -- every lookup probes the whole cluster through each malformed slot.
  let mut collided : MonomialTable := { arity := 2, hashBits := 0 }
  for id in [:6] do
    let next := collided.internOwned #[id.toUInt64,(seed%7).toUInt64] 100 1000000
    if !next.result.isOk then return false
    collided := next.table
  let mut queries := ByteArray.empty
  for value in ([0,5,6,9] : List UInt64) do
    queries := Packed.push .u32 (Packed.push .u32 queries value) (seed%7).toUInt64
  for slots in collided.index.slots :: slotVariants collided do
    let input := { collided with index.slots := slots }
    for native in [false,true] do
      for op in [MonomialTable.Operation.lcm,.product] do
        for (a,b) in [(0,1),(1,0),(5,5),(0,5)] do
          for limit in [20,1000000,2^90] do
            let x := input.attempt op a b 100 limit limit native
            let y := input.attemptPortable op a b 100 limit limit native
            if !sameAttempt x y then return false
    for k in [0,1,2,3] do
      for limit in [input.work+3,input.work+9,1000000] do
        if !same (input.internPacked queries 2 k 100 1000000 limit)
            (input.internPackedPortable queries 2 k 100 1000000 limit) then return false
  return true

#guard malformedChecks 0

#guard runtimeChecks 0

/-- Six non-consecutive one-variable values `s` whose product with `x` has its
home in the last of 64 slots, so their probes wrap around the end of the slot
array. -/
def wrapValues : Array Nat := Id.run do
  let index : MonomialIndex := ⟨MonomialIndex.zeros {} (8*64)⟩
  let mut found := #[]
  for s in [2:100000] do
    if found.size == 6 then break
    if !found.contains (s-1) && index.home ((s+1).toUInt64 * Native.Monomial.hashWeight 0) == 63 then
      found := found.push s
  return found

/-- The table `[x, x^s₁, …, x^s₆, x^(s₁+1), x^(s₂+1), x^(s₃+1)]` of `wrapValues`:
64 slots, three products present in the wrapping cluster and three missing,
which fit without growing the index. -/
def wrapTable : Option MonomialTable := Id.run do
  let values := wrapValues
  if values.size != 6 then return none
  let mut table : MonomialTable := { arity := 1 }
  for v in #[1] ++ values ++ values[:3].toArray.map (· + 1) do
    let next := table.internOwned #[v.toUInt64] 100 1000000
    if !next.result.isOk then return none
    table := next.table
  if table.index.capacity != 64 ||
      (List.range 3).any fun i => table.index.home (table.hashAt (7+i)) != 63 then return none
  return some table

/-- Lookups and insertions whose probes wrap from the last slot to the first. -/
def wrapChecks : Bool := Id.run do
  let some table := wrapTable | return false
  for id in [1:7] do
    for op in [MonomialTable.Operation.product,.lcm] do
      for limit in [table.work+2,table.work+5,1000000] do
        let x := table.attempt op id 0 100 1000000 limit true
        let y := table.attemptPortable op id 0 100 1000000 limit true
        if !sameAttempt x y then return false
    let .accepted ⟨.ok found,_⟩ := table.attempt .product id 0 100 1000000 1000000 true | return false
    if found != (if id ≤ 3 then id + 6 else table.count) then return false
  let queries := wrapValues.foldl (fun bytes v => Packed.push .u32 bytes (v+1).toUInt64) {}
  for k in [:6] do
    for limit in [table.work+2,1000000] do
      if !same (table.internPacked queries 1 k 100 1000000 limit)
          (table.internPackedPortable queries 1 k 100 1000000 limit) then return false
  return true

#guard wrapChecks

-- The native zero-filled slot allocation equals the pure one.
#guard [0,8,128].all fun n => MonomialIndex.zeroBytes n == MonomialIndex.zeros {} n

/-- Build independently allocated equal tables with workspace aliases to each
packed buffer, each the size of the coordinate-array workspace: the slot array
at 16 and at 32 slots. Inputs differing by seven have equal values without
sharing. -/
@[noinline] private def ownedTable (seed mode : Nat) : Option MonomialTable := Id.run do
  let arity := if mode == 2 then 5 else if mode == 3 then 25 else if mode == 4 then 57 else 1
  let count := if mode == 2 || mode == 3 then 2 else if mode == 4 then 7 else 32
  let mut table : MonomialTable := { arity, hashBits := 0 }
  for id in [:count] do
    let next := table.internOwned (Array.replicate arity (id+1+seed%7).toUInt64) 100 1000000
    if !next.result.isOk then return none
    table := next.table
  let capacity := if mode == 3 then 16 else if mode == 4 then 32 else 256
  let mut index : MonomialIndex := ⟨MonomialIndex.zeros (ByteArray.emptyWithCapacity (8*capacity)) (8*capacity)⟩
  for id in [:count] do index := index.insert id (table.hashAt id) table.hashAt
  if index.capacity != capacity then return none
  let mut exponents := ByteArray.emptyWithCapacity 128
  for byte in table.exponents.data do exponents := exponents.push byte
  let workspace := match mode with
    | 1 => exponents
    | 2 => table.metadata
    | 3 | 4 => index.slots
    | _ => ByteArray.empty
  return some { table with index, exponents, workspace }

/-- Consume independent equal tables so native mutation is compared directly
with the reference, including aliases to all three packed buffers and
insertion bounds.
The compiled harness requires an accepted unique-table aliased insertion. -/
def ownedChecks (seed : Nat) : Bool := Id.run do
  for mode in [0,1,2,3,4] do
    for operation in [MonomialTable.Operation.lcm,.product] do
      let some input := ownedTable (seed+7) mode | return false
      let bytes := input.bytes
      let initial := input.work
      let last := input.count-1
      let countLimit := input.count
      let .accepted expected := input.attemptPortable operation last last 100 1000000 1000000 true
        | return false
      if !expected.result.isOk then return false
      let outputBytes := expected.table.bytes
      let totalWork := expected.table.work
      for count in [countLimit-1,countLimit,countLimit+1,100,2^90] do
        for limit in [0,bytes-1,bytes,outputBytes-1,outputBytes,1000000,2^90] do
          let some reference := ownedTable (seed+7) mode | return false
          let expected := reference.attemptPortable operation last last count limit 1000000 true
          let some actual := ownedTable seed mode | return false
          let actual := actual.attempt operation last last count limit 1000000 true
          if !sameAttempt actual expected then return false
      for work in [0,initial-1,initial,initial+1,totalWork-1,totalWork,totalWork+1,2^90] do
        let some reference := ownedTable (seed+7) mode | return false
        let expected := reference.attemptPortable operation last last 100 1000000 work true
        let some actual := ownedTable seed mode | return false
        let actual := actual.attempt operation last last 100 1000000 work true
        if !sameAttempt actual expected then return false
  return true

#guard ownedChecks 0

/-- Packed `u32` vectors: every stored monomial (hits), new vectors in range,
vectors that widen the arena, and one of each repeated. -/
private def packedQueries (table : MonomialTable) (seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for id in [:table.count] do
    for i in [:table.arity] do out := Packed.push .u32 out (table.exponent id i)
  for (j, large) in ([(0, 0), (1, 1), (2, 255), (3, 256), (4, 65535), (5, 65536),
      (6, 4294967295)] : List (Nat × UInt64)) do
    for i in [:table.arity] do
      out := Packed.push .u32 out (large + ((i + j + seed) % 3).toUInt64)
  return out

/-- The native packed intern agrees with `internOwned` of the decoded vector:
hits, appends, widening, index growth, every count, byte and work allowance
around its boundaries, zero and full hash widths, a mismatched arity, oversized
workspaces and shared tables. -/
def packedChecks (seed : Nat) : Bool := Id.run do
  for arity in [1,2,5,14,65] do
    for hashBits in [0,3,64] do
      for large in ([0,256,65536] : List UInt64) do
        for count in [1,7,8,13,16] do
          let mut table : MonomialTable := { arity, hashBits }
          for id in [:count] do
            let values := (Array.range arity).map fun i =>
              large + (id + i % 3 + seed % 7).toUInt64
            let next := table.internOwned values 100 10000000 10000000
            if !next.result.isOk then return false
            table := next.table
          let exps := packedQueries table seed
          let copies := exps.size / (4 * arity)
          for workspace in [table.workspace, ByteArray.mk (Array.replicate (arity * 4 + 40) 0)] do
            let input := { table with workspace }
            let bytes := input.bytes
            let work := input.work
            for k in [0, input.count - 1, input.count, copies - 4, copies - 2, copies - 1] do
              for (wanted, countLimit, byteLimit, workLimit) in
                  [(arity, 100, 10000000, 10000000),
                   (arity, input.count, 10000000, 10000000), (arity, input.count + 1, 10000000, 10000000),
                   (arity, 100, bytes - 1, 10000000), (arity, 100, bytes, 10000000),
                   (arity, 100, bytes + arity * 4 + 64, 10000000),
                   (arity, 100, 10000000, work + arity - 1), (arity, 100, 10000000, work + arity),
                   (arity, 100, 10000000, work + 2 * arity + 1),
                   (arity, 100, 10000000, work + 3 * arity + 2), (arity, 100, 2^90, 2^90)] do
                let x := input.internPacked exps wanted k countLimit byteLimit workLimit
                let y := input.internPackedPortable exps wanted k countLimit byteLimit workLimit
                if !same x y then return false
            -- A mismatched arity, reading only the first copy's coordinates.
            if !same (input.internPacked exps (arity - 1) 1 100 10000000 10000000)
                (input.internPackedPortable exps (arity - 1) 1 100 10000000 10000000) then
              return false
  return true

#guard packedChecks 0
#guard packedChecks 5

end Hex.Groebner.HitConformance
