/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.MonomialIndex
public import HexGroebner.Native

public section

namespace Hex.Groebner.SearchConformance

/-- An empty slot array of the given capacity. -/
private def empty (capacity : Nat) : ByteArray :=
  MonomialIndex.zeros (ByteArray.emptyWithCapacity (8*capacity)) (8*capacity)

/-- Store an identifier plus one and a tag at a slot. -/
private def store (slots : ByteArray) (pos id tag : Nat) : ByteArray :=
  Packed.set .u32 (Packed.set .u32 slots (2*pos) (id+1).toUInt64) (2*pos+1) tag.toUInt64

/-- Runtime native/portable comparison over all widths, exact tag collisions,
a probe cluster that wraps around the end of the slot array, work cutoffs,
empty/invalid geometry and arbitrary-precision allowances. The slot variants
add an empty slot whose high word carries a tag, an out-of-range identifier
and a capacity that is not a power of two. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for width in [Width.u8, .u16, .u32] do
    for arity in [1,2,3,7,65] do
      let count := 12
      let mut exponents : ByteArray := {}
      let mut slots := empty 16
      let mut candidate : ByteArray := {}
      for id in [:count] do
        for coordinate in [:arity] do
          exponents := Packed.push width exponents (id+coordinate+seed%7).toUInt64
        slots := store slots ((10+id)%16) id (id%3)
      for coordinate in [:arity] do
        candidate := Packed.push .u32 candidate (7+coordinate+seed%7).toUInt64
      for _ in [:28] do candidate := candidate.push 0
      for variant in [slots, Packed.set .u32 slots (2*6+1) 1, store slots 3 count 1,
          MonomialIndex.zeros slots 8] do
        for tag in [0,1,19,4294967296] do
          for pos in [0,6,10,15,16,18446744073709551615] do
            for quantum in [0,1,2,4096/arity,4097] do
              for allowance in [0,1,arity,arity+1,100000,2^90] do
                let a := Native.Monomial.search width.bytes.toUInt8 arity.toUInt64
                  count.toUInt64 tag.toUInt64 pos.toUInt64 quantum.toUInt64 exponents variant candidate allowance
                let b := Native.Monomial.searchPortable width.bytes.toUInt8 arity.toUInt64
                  count.toUInt64 tag.toUInt64 pos.toUInt64 quantum.toUInt64 exponents variant candidate allowance
                if a != b then return false
      -- The probe from slot 10 wraps to slot 0 and reaches identifier 7 there.
      let found := Native.Monomial.search width.bytes.toUInt8 arity.toUInt64 count.toUInt64 1 10 12
        exponents slots candidate 100000
      if found.status != 1 || found.id != 7 || found.pos != 2 || found.work != 8+3*arity then
        return false
      for (es,ss,cs) in [(exponents.push 0,slots,candidate), (exponents,slots.push 0,candidate),
          (exponents,slots,candidate.push 0), (exponents,{},candidate), (slots,slots,slots)] do
        let a := Native.Monomial.search width.bytes.toUInt8 arity.toUInt64 count.toUInt64 0
          0 1 es ss cs 1000
        let b := Native.Monomial.searchPortable width.bytes.toUInt8 arity.toUInt64 count.toUInt64 0
          0 1 es ss cs 1000
        if a != b || a.status != 4 then return false
  return true

/-- Resume a probe through 5000 identifiers sharing one tag, beyond one native
coordinate quantum, wrapping around the end of the slot array. -/
def longChecks (seed : Nat) : Bool := Id.run do
  let mut exponents : ByteArray := {}
  let mut slots := empty 8192
  for id in [:5000] do
    exponents := Packed.push .u8 (Packed.push .u8 exponents (id%251).toUInt64)
      (id/251).toUInt64
    slots := store slots ((6000+4999-id)%8192) id 0
  let mut candidate := Packed.push .u32 (Packed.push .u32 {} 0) 0
  for _ in [:28] do candidate := candidate.push 0
  let quantum := 1 + seed%2048
  let mut pos := 6000
  let mut work := 0
  for _ in [:5001] do
    let a := Native.Monomial.search 1 2 5000 0 pos.toUInt64 quantum.toUInt64
      exponents slots candidate 100000
    let b := Native.Monomial.searchPortable 1 2 5000 0 pos.toUInt64 quantum.toUInt64
      exponents slots candidate 100000
    if a != b then return false
    work := work + a.work
    if a.status == 1 then return a.id == 0 && work == 15000
    if a.status != 0 || a.pos != (pos+quantum)%8192 then return false
    pos := a.pos
  return false

#guard runtimeChecks 0
#guard longChecks 2047

end Hex.Groebner.SearchConformance
