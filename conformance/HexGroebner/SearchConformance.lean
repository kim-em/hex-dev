/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.MonomialIndex
import HexGroebner.Native

namespace Hex.Groebner.SearchConformance

/-- Append one eight-byte bucket: entry (identifier plus one) and fingerprint. -/
private def bucketWord (bytes : ByteArray) (entry print : UInt64) : ByteArray :=
  Packed.push .u32 (Packed.push .u32 bytes entry) print

/-- Runtime native/portable comparison over all widths, fingerprint collisions,
virtual identifiers, work cutoffs, empty/invalid cursors and arbitrary-precision
allowances. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for width in [Width.u8, .u16, .u32] do
    for arity in [1,2,3,7,65] do
      let count := 12
      let capacity := 32
      let mut exponents : ByteArray := {}
      let mut buckets : ByteArray := {}
      let mut candidate : ByteArray := {}
      for id in [:count] do
        for coordinate in [:arity] do
          exponents := Packed.push width exponents (id+coordinate+seed%7).toUInt64
        buckets := bucketWord buckets (id+1).toUInt64 (id%3).toUInt64
      -- One virtual identifier behind the stored cluster, then empty buckets.
      buckets := bucketWord buckets 14 1
      for _ in [count+1:capacity] do buckets := bucketWord buckets 0 0
      for coordinate in [:arity] do
        candidate := Packed.push .u32 candidate (7+coordinate+seed%7).toUInt64
      for _ in [:28] do candidate := candidate.push 0
      for hash in ([0,1,2,19,4294967297] : List UInt64) do
        for cursor in [0,1,7,11,12,13,31,32,4294967295,18446744073709551615] do
          for quantum in [0,1,2,4096/arity,4097] do
            for allowance in [0,1,arity,arity+1,100000,2^90] do
              let a := Native.Monomial.search width.bytes.toUInt8 arity.toUInt64
                count.toUInt64 hash cursor.toUInt64 quantum.toUInt64 exponents buckets candidate allowance
              let b := Native.Monomial.searchPortable width.bytes.toUInt8 arity.toUInt64
                count.toUInt64 hash cursor.toUInt64 quantum.toUInt64 exponents buckets candidate allowance
              if a != b then return false
      -- A stored cluster that wraps around the top of the bucket array.
      let mut wrapped : ByteArray := {}
      for b in [:capacity] do
        let k := (b + capacity - 28) % capacity
        wrapped := if k < count then bucketWord wrapped (k+1).toUInt64 (k%3).toUInt64
          else bucketWord wrapped 0 0
      for cursor in [26,28,30,31,0,5] do
        for hash in ([1,2] : List UInt64) do
          for quantum in [1,3,2048/arity+1] do
            for allowance in [0,arity+2,100000] do
              let a := Native.Monomial.search width.bytes.toUInt8 arity.toUInt64
                count.toUInt64 hash cursor.toUInt64 quantum.toUInt64 exponents wrapped candidate allowance
              let b := Native.Monomial.searchPortable width.bytes.toUInt8 arity.toUInt64
                count.toUInt64 hash cursor.toUInt64 quantum.toUInt64 exponents wrapped candidate allowance
              if a != b then return false
      let found := Native.Monomial.search width.bytes.toUInt8 arity.toUInt64
        count.toUInt64 1 28 (4096/arity).toUInt64 exponents wrapped candidate 100000
      if found.status != 1 || found.id != 7 then return false
      -- Malformed geometry must be rejected identically before any reads.
      let truncated := ByteArray.mk (buckets.data.extract 0 16)
      let unpow := ByteArray.mk (buckets.data.extract 0 192)
      for (es,bs,cs) in [(exponents.push 0,buckets,candidate),
          (exponents,buckets.push 0,candidate), (exponents,truncated,candidate),
          (exponents,unpow,candidate),
          (exponents,buckets,candidate.push 0), (buckets,buckets,buckets)] do
        let a := Native.Monomial.search width.bytes.toUInt8 arity.toUInt64 count.toUInt64 0
          0 1 es bs cs 1000
        let b := Native.Monomial.searchPortable width.bytes.toUInt8 arity.toUInt64 count.toUInt64 0
          0 1 es bs cs 1000
        if a != b || a.status != 4 then return false
  return true

/-- Resume a fully colliding probe cluster beyond one native coordinate quantum. -/
def longChecks (seed : Nat) : Bool := Id.run do
  let count := 5000
  let capacity := 16384
  let mut exponents : ByteArray := {}
  let mut buckets : ByteArray := {}
  for id in [:count] do
    exponents := Packed.push .u8 (Packed.push .u8 exponents (id%251).toUInt64)
      (id/251).toUInt64
    buckets := bucketWord buckets (id+1).toUInt64 0
  for _ in [count:capacity] do buckets := bucketWord buckets 0 0
  let mut candidate := Packed.push .u32 (Packed.push .u32 {} (4999%251).toUInt64)
    (4999/251).toUInt64
  for _ in [:28] do candidate := candidate.push 0
  let quantum := 1 + seed%2048
  let mut cursor := 0
  let mut work := 0
  for _ in [:count+1] do
    let a := Native.Monomial.search 1 2 count.toUInt64 0 cursor.toUInt64 quantum.toUInt64
      exponents buckets candidate 100000
    let b := Native.Monomial.searchPortable 1 2 count.toUInt64 0 cursor.toUInt64 quantum.toUInt64
      exponents buckets candidate 100000
    if a != b then return false
    work := work + a.work
    if a.status == 1 then return a.id == 4999 && work == 15000
    if a.status != 0 || a.link ≤ cursor then return false
    cursor := a.link
  return false

#guard runtimeChecks 0
#guard longChecks 2047

end Hex.Groebner.SearchConformance
