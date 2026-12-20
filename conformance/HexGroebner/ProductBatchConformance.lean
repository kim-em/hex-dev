/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.HitConformance
public meta import HexGroebner.HitConformance

public section

namespace Hex.Groebner.ProductBatchConformance

private def same (a b : ProductResult) : Bool :=
  (match a.result,b.result with
    | .ok x,.ok y => x.data == y.data
    | .error x,.error y => x == y
    | _,_ => false) &&
    a.table.arity == b.table.arity && a.table.width == b.table.width &&
    a.table.exponents == b.table.exponents && a.table.metadata == b.table.metadata &&
    a.table.count == b.table.count && a.table.workspace == b.table.workspace &&
    a.table.index.slots == b.table.index.slots &&
    a.table.hashBits == b.table.hashBits && a.table.work == b.table.work

private def check (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) (native : Bool) : Bool :=
  let actual := table.productsAttempt support monomial start count maxCount maxBytes maxWork native
  let expected := table.productsAttemptPortable support monomial start count maxCount maxBytes maxWork native
  let admission := match actual,expected with
    | .accepted x,.accepted y => same x y
    | .deferred x,.deferred y => same ⟨.ok {},x⟩ ⟨.ok {},y⟩
    | _,_ => false
  admission && same (table.productsWith support monomial start count maxCount maxBytes maxWork native)
    (table.productsReference support monomial start count maxCount maxBytes maxWork native)

/-- Compare complete slice results and failure states, including forced collisions,
width growth, malformed indices, arbitrary Nat limits and partial slices. -/
def checks (seed : Nat) : Bool := Id.run do
  for arity in [0,1,3,65] do
    for bits in [0,3,64] do
      for large in ([0,255,65535,4294967295] : List UInt64) do
        let mut table : MonomialTable := { arity,hashBits := bits }
        for i in [:8] do
          let values := (Array.range arity).map fun j =>
            if j == 0 then large else ((i+j+seed)%7).toUInt64
          let next := table.internOwned values 1000 10000000 10000000
          let .ok _ := next.result | return false
          table := next.table
        let support := (Array.range 9).foldl (fun bytes i => Packed.push .u32 bytes i.toUInt64) {}
        for monomial in [0,table.count-1,table.count,2^90] do
          for start in [0,1,7,9,2^90] do
            for count in [0,1,4,64,2^90] do
              for limit in [0,1,100,10000000,2^90] do
                for native in [false,true] do
                  if !check table support monomial start count limit limit limit native then return false
  return true

/-- Complete successful batches of up to 66 identifiers. Shared workspace
aliases, insertions and every relevant allowance prefix retain all scalar bytes
and counters. The larger arities run in compiled checks. `termChecks` and
`capacityChecks` straddle the batch bounds themselves. -/
def boundaryChecks (seed : Nat) (full := true) : Bool := Id.run do
  for arity in (if full then [1,2,21,22,65,1365,1366,2047] else [1,21,22]) do
    for bits in [0,3,64] do
      for step in ([1,257,65537] : List Nat) do
        let mut table : MonomialTable := { arity,hashBits := bits }
        for id in [:128] do
          let next := table.internOwned (Array.replicate arity (id*step).toUInt64)
            1000 10000000 1000000000
          let .ok _ := next.result | return false
          table := next.table
        let support := (Array.range 66).foldl (fun bytes i =>
          Packed.push .u32 bytes ((i+seed%3)%66).toUInt64) {}
        for workspace in [table.workspace,table.exponents,table.metadata,
            table.index.slots,support] do
          let input := { table with workspace }
          let snapshots := [input.exponents,input.metadata,input.workspace,
            input.index.slots,support].map fun bytes => bytes.data.toList
          for (start,count,monomial) in [(0,1,0),(0,63,1),(0,64,1),(0,65,1),
              (1,64,1),(65,64,1),(66,64,1),(0,64,127),(0,64,128)] do
            for allowance in [0,1,3*arity,3*arity+1,4095,4096,4097,MonomialTable.productQuantum,100000000] do
              let work := input.work+allowance
              if !check input support monomial start count 1000 10000000 work true then return false
          if snapshots != ([input.exponents,input.metadata,input.workspace,
              input.index.slots,support].map fun bytes => bytes.data.toList) then
            return false
  return true

/-- Malformed packed geometry, arbitrary Nat metadata and independently large
allowances must make the same admission decision and preserve failure prefixes. -/
def malformedChecks (seed : Nat) : Bool := Id.run do
  let mut table : MonomialTable := { arity := 2 }
  for value in ([0,1,2+seed%3] : List Nat) do
    let next := table.internOwned #[value.toUInt64,value.toUInt64] 100 1000000
    let .ok _ := next.result | return false
    table := next.table
  let support := Packed.push .u32 {} 0
  -- Raw metadata need not describe a lawful arena. The native provider must
  -- nevertheless match its total packed reference, including workspace bytes.
  for bits in [0,1,63,64] do
    let metadata := Native.write table.metadata 8 0 18446744073709551615
    let metadata := Native.write metadata 8 8 18446744073709551615
    let metadata := Native.write metadata 8 16 12345678901234567890
    let input := { table with metadata, hashBits := bits }
    for allowance in [0,1,7,4096,1000000] do
      if !check input support 1 0 1 100 1000000 (input.work+allowance) true then return false
      let actual := input.attempt .product 0 1 100 1000000 (input.work+allowance) true
      let expected := input.attemptPortable .product 0 1 100 1000000 (input.work+allowance) true
      match actual,expected with
      | .accepted a,.accepted b =>
        if !same ⟨a.result.map (fun id => Packed.push .u32 {} id.toUInt64),a.table⟩
            ⟨b.result.map (fun id => Packed.push .u32 {} id.toUInt64),b.table⟩ then return false
      | .deferred a,.deferred b => if !same ⟨.ok {},a⟩ ⟨.ok {},b⟩ then return false
      | _,_ => return false
  for input in [table,{ table with arity := 2^90 },{ table with count := 2^90 },
      { table with work := 2^90 },{ table with hashBits := 2^90 },
      { table with exponents := table.exponents.push 0 },
      { table with metadata := table.metadata.push 0 }] ++
      (HitConformance.slotVariants table).map fun slots => { table with index.slots := slots } do
    for bytes in [support,support.push 0] do
      for native in [false,true] do
        for (maxCount,maxBytes,maxWork) in [(0,0,0),(100,1000000,1000000),
            (2^90,1000000,1000000),(100,2^90,1000000),(100,1000000,2^90),
            (2^90,2^90,2^90)] do
          if !check input bytes 0 0 64 maxCount maxBytes maxWork native then return false
  return true

/-- Batches of `productTerms` identifiers are admitted and one more defers. -/
def termChecks : Bool := Id.run do
  let mut table : MonomialTable := { arity := 1 }
  for value in ([0,1,2] : List UInt64) do
    let next := table.internOwned #[value] 100 1000000 1000000
    let .ok _ := next.result | return false
    table := next.table
  let terms := MonomialTable.productTerms
  let support := (Array.range (terms+1)).foldl (fun bytes i => Packed.push .u32 bytes (i%2).toUInt64) {}
  for attempt in [table.productsAttempt support 1 0 terms 100 1000000 1000000000 true,
      table.productsAttemptPortable support 1 0 terms 100 1000000 1000000000 true] do
    let .accepted result := attempt | return false
    if !result.result.isOk || result.table.count != table.count then return false
  for attempt in [table.productsAttempt support 1 0 (terms+1) 100 1000000 1000000000 true,
      table.productsAttemptPortable support 1 0 (terms+1) 100 1000000 1000000000 true] do
    let .deferred returned := attempt | return false
    if !same ⟨.ok {},returned⟩ ⟨.ok {},table⟩ then return false
  return check table support 1 0 terms 100 1000000 1000000000 true &&
    check table support 1 1 terms 100 1000000 1000000000 true &&
    check table support 1 0 (terms+1) 100 1000000 1000000000 true

/-- Repeating the identifier stored at the shared home slot makes every hit
cost exactly `3*arity+1`. Require positive admission at the work cap and deferral above it. -/
def capacityChecks : Bool := Id.run do
  for arity in [22,65,1365,2047] do
    let mut table : MonomialTable := { arity,hashBits := 0 }
    for value in ([0,1] : List UInt64) do
      let next := table.internOwned (Array.replicate arity value) 100 1000000 1000000
      let .ok _ := next.result | return false
      table := next.table
    table := { table with work := 0 }
    let count := MonomialTable.productQuantum/(3*arity+1)
    let support := (Array.range (count+1)).foldl (fun bytes _ => Packed.push .u32 bytes 0) {}
    for attempt in [table.productsAttempt support 0 0 count 100 1000000 100000000 true,
        table.productsAttemptPortable support 0 0 count 100 1000000 100000000 true] do
      let .accepted result := attempt | return false
      if !result.result.isOk || result.table.work != count*(3*arity+1) then return false
    for attempt in [table.productsAttempt support 0 0 (count+1) 100 1000000 100000000 true,
        table.productsAttemptPortable support 0 0 (count+1) 100 1000000 100000000 true] do
      let .deferred returned := attempt | return false
      if !same ⟨.ok {},returned⟩ ⟨.ok {},table⟩ then return false
    if !check table support 0 0 count 100 1000000 100000000 true then return false
  return true

/-- Exactly the final product is missing and insertion would grow the 256-slot
index beyond a quarter of its capacity. A discarded nonempty prefix must
reach ordinary scalar insertion while preserving the complete reference state. -/
def lastMiss (seed : Nat) : Bool := Id.run do
  let mut table : MonomialTable := { arity := 3 }
  let step := 1+seed%7
  for i in [:64] do
    let next := table.internOwned (Array.replicate 3 (i*step).toUInt64) 1000 10000000 1000000000
    let .ok _ := next.result | return false
    table := next.table
  let support := (Array.range 64).foldl (fun bytes i => Packed.push .u32 bytes i.toUInt64) {}
  return check table support 1 0 64 1000 10000000 1000000000 true

@[noinline] private def insertionTable (arity count step bits nonce : Nat) (width := Width.u8) :
    Option MonomialTable := Id.run do
  let mut table : MonomialTable := { arity,hashBits := bits,width,work := nonce%17 }
  for i in [:count] do
    let value := (i*step).toUInt64
    let next := table.internOwned (Array.replicate arity value) 1000 10000000 1000000000
    let .ok _ := next.result | return none
    table := next.table
  return some table

/-- Insertions, virtual hits, shared arenas and every speculative refusal retain
all reference bytes. No partial table is published on rehash, widening or limits. -/
def insertionChecks (seed : Nat) : Bool := Id.run do
  for bits in [0,3,64] do
    for step in [1,257,65537] do
      let some table := insertionTable 3 20 step bits seed | return false
      let support := (Array.range 12).foldl (fun b i => Packed.push .u32 b i.toUInt64) {}
      let expected := table.productsReference support 10 0 12 1000 10000000 1000000000 true
      for attempt in [table.productsAttempt support 10 0 12 1000 10000000 1000000000 true,
          table.productsAttemptPortable support 10 0 12 1000 10000000 1000000000 true] do
        let .accepted result := attempt | return false
        if result.table.count != 22 || !same result expected then return false
      if !check table support 10 0 12 (2^90) 10000000 1000000000 true then return false
      let .deferred original := table.productsAttempt support 10 0 12 (2^90) 10000000 1000000000 true
        | return false
      if !same ⟨.ok {},original⟩ ⟨.ok {},table⟩ then return false
      let repeated := (Array.range 16).foldl (fun b _ => Packed.push .u32 b 19) {}
      let .accepted result := table.productsAttempt repeated 1 0 16 1000 10000000 1000000000 true
        | return false
      if result.table.count != 21 ||
          !same result (table.productsReference repeated 1 0 16 1000 10000000 1000000000 true) then return false
      let firstPart := table.productsReference support 10 0 11 1000 10000000 1000000000 true
      for (countLimit,byteLimit,workLimit) in [(21,10000000,1000000000),
          (1000,firstPart.table.bytes,1000000000),(1000,10000000,firstPart.table.work)] do
        let .deferred original := table.productsAttempt support 10 0 12 countLimit byteLimit workLimit true
          | return false
        if !same ⟨.ok {},original⟩ ⟨.ok {},table⟩ ||
            !check table support 10 0 12 countLimit byteLimit workLimit true then return false
  -- Exact collisions: all five rows share tag zero and occupy slots 0 to 4 from
  -- their common home slot 0. Malformed identifiers in the first two slots of
  -- the cluster, and in the empty slot after it, may become virtual ids after
  -- the first insertion.
  let some base := insertionTable 1 5 1 0 seed | return false
  let support := Packed.push .u32 (Packed.push .u32 {} 4) 3
  for first in [0,1,5,6,7,100] do
    for second in [0,1,5,6,7,100] do
      for after in [0,6,7] do
        let input := { base with index.slots := Packed.set .u32 (Packed.set .u32
          (Packed.set .u32 base.index.slots 0 first.toUInt64) 2 second.toUInt64) 10 after.toUInt64 }
        if !check input support 1 0 2 1000 10000000 1000000000 true then return false
  -- Full hashes: an initially invalid future id in any slot, under its own tag
  -- or the tag of the batch's new product, becomes readable after an earlier
  -- insertion; other values must still defer atomically.
  let some base := insertionTable 1 5 1 64 seed | return false
  let fresh := MonomialIndex.tag (5 * Native.Monomial.hashWeight 0)
  for slot in [:base.index.capacity] do
    for id in [6,7,100] do
      for tag in [none, some fresh] do
        let slots := Packed.set .u32 base.index.slots (2*slot) id.toUInt64
        let slots := match tag with | some t => Packed.set .u32 slots (2*slot+1) t | none => slots
        if !check { base with index.slots := slots } support 1 0 2 1000 10000000 1000000000 true then
          return false
  -- Planned insertions occupy slots that later terms probe through: under
  -- exact collisions the products 5 and 6 are inserted at slots 5 and 6, and
  -- the probe for 6 and the repeated lookups pass the virtual slot 5.
  let some base := insertionTable 1 5 1 0 seed | return false
  let support := [3,4,3,4,2,4].foldl (fun b i => Packed.push .u32 b i.toUInt64) {}
  let .accepted ⟨.ok ids,result⟩ := base.productsAttempt support 2 0 6 1000 10000000 1000000000 true
    | return false
  if ids.data != #[5,0,0,0,6,0,0,0,5,0,0,0,6,0,0,0,4,0,0,0,6,0,0,0] || result.count != 7 ||
      Packed.read .u32 result.index.slots 10 != 6 || Packed.read .u32 result.index.slots 12 != 7 then
    return false
  if !check base support 2 0 6 1000 10000000 1000000000 true then return false
  -- Present and missing products whose probes wrap from the last slot to the
  -- first, with the missing ones planned in the wrapped part of the cluster.
  let some wrap := HitConformance.wrapTable | return false
  let support := [4,1,5,2,6,3,4,6].foldl (fun b i => Packed.push .u32 b i.toUInt64) {}
  match wrap.productsAttempt support 0 0 8 1000 10000000 1000000000 true with
  | .accepted ⟨.ok ids,result⟩ =>
    if result.count != 13 || (List.range 8).map (Packed.read .u32 ids ·) != [10,7,11,8,12,9,10,12] then
      return false
  | _ => return false
  for limit in [wrap.work+10,wrap.work+30,1000000000] do
    if !check wrap support 0 0 8 1000 10000000 limit true then return false
  -- The first missing product fits; the second needs a rehash.
  let some rehash := insertionTable 1 7 1 64 seed | return false
  let support := Packed.push .u32 (Packed.push .u32 {} 5) 6
  let .deferred original := rehash.productsAttempt support 2 0 2 1000 10000000 1000000000 true
    | return false
  if !same ⟨.ok {},original⟩ ⟨.ok {},rehash⟩ || !check rehash support 2 0 2 1000 10000000 1000000000 true then return false
  -- One insertion precedes a width change in each narrow representation.
  for middle in [128,32768] do
    let mut table : MonomialTable := { arity := 1 }
    for value in [0,1,middle-1,middle,2*middle-1] do
      let next := table.internOwned #[value.toUInt64] 1000 10000000 1000000000
      let .ok _ := next.result | return false
      table := next.table
    let support := Packed.push .u32 (Packed.push .u32 {} 1) 3
    let .deferred original := table.productsAttempt support 3 0 2 1000 10000000 1000000000 true
      | return false
    if !same ⟨.ok {},original⟩ ⟨.ok {},table⟩ || !check table support 3 0 2 1000 10000000 1000000000 true then return false
  -- A virtual insertion precedes quantum exhaustion on a long collision cluster:
  -- the products of 400 rows in one cluster visit about 400²/2 colliding rows.
  let some crowded := insertionTable 65 400 1 0 seed | return false
  let support := ((#[399,398] : Array Nat) ++ Array.range 398).foldl (fun b i => Packed.push .u32 b i.toUInt64) {}
  let .deferred original := crowded.productsAttempt support 1 0 400 1000 10000000 1000000000 true
    | return false
  if !same ⟨.ok {},original⟩ ⟨.ok {},crowded⟩ || !check crowded support 1 0 400 1000 10000000 1000000000 true then return false
  let .accepted ⟨.ok _,_⟩ := crowded.productsAttempt support 1 0 150 1000 10000000 1000000000 true
    | return false
  if !check crowded support 1 0 150 1000 10000000 1000000000 true then return false
  -- The support aliases the exponent arena; newly inserted ids are not inputs.
  let some aliased := insertionTable 1 20 1 64 seed .u32 | return false
  if !check aliased aliased.exponents 1 0 20 1000 10000000 1000000000 true then return false
  let future := Packed.push .u32 (Packed.push .u32 {} 19) 20
  if !check aliased future 1 0 2 1000 10000000 1000000000 true then return false
  return true

/-- Narrow (u8/u16) arenas with full hashes compare packed product rows directly.
Mixed coordinates over several row lengths cover stored hits, repeated virtual
insertions and a slice whose later product exceeds the width after earlier hits
and insertions; the reduced-hash route keeps the coordinate-array comparison.
A table interned with zero hash bits and then read with full hashes has every
row in one probe cluster under one full hash, so every packed comparison is a full-hash
collision that must still compare the rows exactly. Two lawful rows with
equal full hashes check the same branch at both widths.
The odd multiplier keeps all 40 rows distinct and the intended width for every seed. -/
def narrowChecks (seed : Nat) : Bool := Id.run do
  let step := 2*(seed % 500)+103
  for arity in [2,7,8,9,17] do
    for (top,bits) in [((200 : Nat),64),(200,3),(200,0),(60000,64),(60000,3),(60000,0)] do
      let mut table : MonomialTable := { arity,hashBits := bits }
      for i in [:40] do
        let values := (Array.range arity).map fun j =>
          (if j % 3 == 0 then (i*(j+1)*step) % top else if j == 1 then i else (i+j) % 4).toUInt64
        let next := table.internOwned values 1000 10000000 1000000000
        let .ok _ := next.result | return false
        table := next.table
      if table.count != 40 || table.width != (if top == 200 then .u8 else .u16) then return false
      if bits == 0 then table := { table with hashBits := 64 }
      let mut ids := #[]
      for i in [:40] do ids := ids.push (i*7 % 40)
      ids := ids ++ #[3,3,5,5,39]
      let support := ids.foldl (fun b i => Packed.push .u32 b i.toUInt64) {}
      for monomial in [0,1,2,20,39] do
        for (start,count) in [(0,1),(0,8),(3,17),(0,40),(40,5),(30,15)] do
          if !check table support monomial start count 1000 10000000 1000000000 true then return false
  -- `a` and `b` share their full 64-bit hash, and `a` precedes `b` in the probe.
  let a : Array UInt64 := #[48,46,0,0,0,0,0,0,16]
  let b : Array UInt64 := #[0,0,36,73,5,18,37,28,0]
  for rows in [[Array.replicate 9 0,a,b],[Array.replicate 9 0,#[300,0,0,0,0,0,0,0,0],a,b]] do
    let mut table : MonomialTable := { arity := 9 }
    for values in rows do
      let next := table.internOwned values 1000 10000000 1000000000
      let .ok _ := next.result | return false
      table := next.table
    let found := rows.length-2
    if table.hashAt found != table.hashAt (found+1) then return false
    let support := Packed.push .u32 (Packed.push .u32 {} found.toUInt64) (found+1).toUInt64
    let expected := Packed.push .u32 (Packed.push .u32 {} found.toUInt64) (found+1).toUInt64
    match table.productsAttempt support 0 0 2 1000 10000000 1000000000 true with
    | .accepted ⟨.ok ids,result⟩ =>
      if ids.data != expected.data || result.count != table.count then return false
    | _ => return false
    if !check table support 0 0 2 1000 10000000 1000000000 true then return false
  return true

#guard narrowChecks 0
#guard narrowChecks 3

#guard insertionChecks 0

#guard termChecks
#guard capacityChecks
#guard lastMiss 0

#guard checks 0
#guard malformedChecks 0
#guard boundaryChecks 0 false

/-- info: 'Hex.Groebner.MonomialTable.productsWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MonomialTable.productsWith_spec

end Hex.Groebner.ProductBatchConformance
