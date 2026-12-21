/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.PackedWord

public section

namespace Hex.Groebner

/-- Open-addressed hash index with linear probing over a power-of-two array of
eight-byte slots. A slot's low little-endian `u32` word is a stable identifier
plus one, zero for an empty slot; its high word is the tag of the identifier's
hash, the upper half of the mixed hash. Tags and hashes are filters, never an
equality witness. At most a quarter of the slots are occupied (`shape`), and an
insertion doubles the array before more than an eighth would be. -/
structure MonomialIndex where
  slots : ByteArray := {}

namespace MonomialIndex

@[inline] def capacity (index : @& MonomialIndex) : Nat := index.slots.size / 8

@[inline] def bytes (index : @& MonomialIndex) : Nat := index.slots.size

/-- The inexpensive structural invariant; slot contents are checked when probed. -/
def shape (index : @& MonomialIndex) (count : Nat) : Bool :=
  index.slots.size % 8 == 0 &&
    (if count == 0 then index.capacity == 0 else
      index.capacity ≥ count * 4 && index.capacity &&& (index.capacity - 1) == 0)

private def mix (hash : UInt64) : UInt64 :=
  let h := (hash ^^^ (hash >>> 30)) * 0xbf58476d1ce4e5b9
  let h := (h ^^^ (h >>> 27)) * 0x94d049bb133111eb
  h ^^^ (h >>> 31)

@[inline] private def slot (hash : UInt64) (capacity : Nat) : Nat :=
  (mix hash &&& (capacity - 1).toUInt64).toNat

/-- The tag stored beside an identifier: the upper half of its mixed hash. -/
@[inline] def tag (hash : UInt64) : UInt64 := mix hash >>> 32

/-- The slot at which probing for a hash starts. -/
@[inline] def home (index : @& MonomialIndex) (hash : UInt64) : Nat := slot hash index.capacity

/-- The identifier plus one stored at a slot, zero if it is empty or out of range. -/
@[inline] def entry (index : @& MonomialIndex) (pos : Nat) : Nat :=
  if pos < index.capacity then (Packed.read .u32 index.slots (2 * pos)).toNat else 0

/-- The tag stored at a slot. -/
@[inline] def tagAt (index : @& MonomialIndex) (pos : Nat) : UInt64 :=
  Packed.read .u32 index.slots (2 * pos + 1)

/-- The next slot of a probe sequence. -/
@[inline] def succ (index : @& MonomialIndex) (pos : Nat) : Nat := (pos + 1) % index.capacity

/-- The first empty slot at or after `pos`, within `fuel` slots. -/
def vacant (slots : @& ByteArray) (capacity pos : Nat) : Nat → Nat
  | 0 => pos
  | fuel + 1 =>
    if Packed.read .u32 slots (2 * pos) == 0 then pos
    else vacant slots capacity ((pos + 1) % capacity) fuel

/-- Store an identifier in the first empty slot of its hash's probe sequence. -/
def put (slots : ByteArray) (hash : UInt64) (id : Nat) : ByteArray :=
  let capacity := slots.size / 8
  let pos := vacant slots capacity (slot hash capacity) capacity
  Packed.set .u32 (Packed.set .u32 slots (2 * pos) (id + 1).toUInt64) (2 * pos + 1) (tag hash)

/-- Append `count` zero bytes. -/
def zeros (bytes : ByteArray) : Nat → ByteArray
  | 0 => bytes
  | count + 1 => zeros (bytes.push 0) count

/-- `count` zero bytes. The native allocation zero-fills the array at once. -/
@[extern "lean_hex_groebner_zero_bytes"]
def zeroBytes (count : @& Nat) : ByteArray := zeros (ByteArray.emptyWithCapacity count) count

/-- Store identifiers `id, id + 1, …` (`count` of them), in increasing order. -/
@[specialize] def refill (hashAt : Nat → UInt64) (slots : ByteArray) (id : Nat) : Nat → ByteArray
  | 0 => slots
  | count + 1 => refill hashAt (put slots (hashAt id) id) (id + 1) count

/-- Capacity required after one insertion. -/
def grownCapacity (index : @& MonomialIndex) (count : Nat) : Nat :=
  if (count + 1) * 8 > index.capacity then max 16 (index.capacity * 2) else index.capacity

/-- Peak index payload, including the old index while rebuilding. -/
def peak (index : @& MonomialIndex) (count : Nat) : Nat :=
  let capacity := index.grownCapacity count
  8 * capacity + if capacity != index.capacity then index.bytes else 0

/-- Charge initialization, rehashing and insertion before mutation. -/
def work (index : @& MonomialIndex) (count : Nat) : Nat :=
  let capacity := index.grownCapacity count
  (if capacity != index.capacity then capacity + count * 3 else 0) + 2

/-- Insert a new stable identifier. The metadata hash accessor refers to the
old arena; rebuilding stores identifiers in increasing order, deterministically. -/
@[specialize] def insert (index : MonomialIndex) (count : Nat) (hash : UInt64)
    (hashAt : Nat → UInt64) : MonomialIndex :=
  let capacity := index.grownCapacity count
  let slots := if capacity != index.capacity then
      refill hashAt (zeroBytes (capacity * 8)) 0 count
    else index.slots
  ⟨put slots hash count⟩

end MonomialIndex
end Hex.Groebner
