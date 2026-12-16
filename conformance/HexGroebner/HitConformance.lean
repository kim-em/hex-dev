/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.Monomial

namespace Hex.Groebner.HitConformance

private def same (a b : InternResult) : Bool :=
  (match a.result, b.result with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false) &&
    a.table.arity == b.table.arity && a.table.width == b.table.width &&
    a.table.exponents == b.table.exponents && a.table.metadata == b.table.metadata &&
    a.table.count == b.table.count && a.table.workspace == b.table.workspace &&
    a.table.index.heads == b.table.index.heads && a.table.index.links == b.table.index.links &&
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
        for workspace in [ByteArray.empty, table.exponents, table.metadata, table.index.heads] do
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
    { table with index.links := table.index.links.push 0 },
    { table with index.heads := table.index.heads.push 0 },
    { table with index.heads := {} },{ table with workspace := table.exponents }]
  for input in malformed do
    for native in [false,true] do
      for (a,b) in [(0,0),(0,1),(2^90,0),(0,2^90)] do
        for limit in [0,1,1000000,USize.size/2-1,USize.size/2,2^90] do
          let x := input.attempt .lcm a b limit limit limit native
          let y := input.attemptPortable .lcm a b limit limit limit native
          if !sameAttempt x y then return false
  return true

#guard malformedChecks 0

#guard runtimeChecks 0

/-- Build independently allocated equal tables with workspace aliases to each
packed buffer. Inputs differing by seven have equal values without sharing. -/
@[noinline] private def ownedTable (seed mode : Nat) : Option MonomialTable := Id.run do
  let arity := if mode == 2 then 5 else if mode == 3 then 9 else 1
  let count := if mode == 2 || mode == 3 then 2 else if mode == 4 then 8 else 32
  let mut table : MonomialTable := { arity, hashBits := 0 }
  for id in [:count] do
    let next := table.internOwned (Array.replicate arity (id+1+seed%7).toUInt64) 100 1000000
    if !next.result.isOk then return none
    table := next.table
  let capacity := if mode == 3 then 16 else 128
  let mut heads := ByteArray.emptyWithCapacity (4*capacity)
  for _ in [:4*capacity] do heads := heads.push 0
  let mut index : MonomialIndex := { heads }
  for id in [:count] do index := index.insert id (table.hashAt id) table.hashAt
  let mut exponents := ByteArray.emptyWithCapacity 128
  for byte in table.exponents.data do exponents := exponents.push byte
  let workspace := match mode with
    | 1 => exponents
    | 2 => table.metadata
    | 3 => index.heads
    | 4 => index.links
    | _ => ByteArray.empty
  return some { table with index, exponents, workspace }

/-- Consume independent equal tables so native mutation is compared directly
with the reference, including aliases to all four packed buffers and insertion bounds.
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
