/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.PackedWord
public import HexGroebner.Native

public section

namespace Hex.Groebner

/-- Open-addressed packed hash buckets. Each eight-byte bucket stores a stable
identifier plus one (zero marks an empty bucket) and the low 32 bits of the
monomial's semantic hash. A probe starts at the mixed hash slot and advances
linearly; one bucket read supplies both the candidate and its hash fingerprint.
Fingerprints are filters, never an equality witness. Entries are append-only,
so probing stops at the first empty bucket. The representation is the bare
byte buffer, so native code receives the buckets without a wrapper object. -/
abbrev MonomialIndex := ByteArray

namespace MonomialIndex

@[inline] def capacity (index : @& MonomialIndex) : Nat := index.size / 8

@[inline] def bytes (index : @& MonomialIndex) : Nat := index.size

/-- The inexpensive structural invariant; identifiers are checked when probed. -/
def shape (index : @& MonomialIndex) (count : Nat) : Bool :=
  index.size % 8 == 0 &&
    (if count == 0 then index.capacity == 0 else
      index.capacity ≥ count * 2 && index.capacity &&& (index.capacity - 1) == 0)

private def mix (hash : UInt64) : UInt64 :=
  let h := (hash ^^^ (hash >>> 30)) * 0xbf58476d1ce4e5b9
  let h := (h ^^^ (h >>> 27)) * 0x94d049bb133111eb
  h ^^^ (h >>> 31)

/-- First probe position of a hash; zero capacity has no position. -/
@[inline] def slot (index : @& MonomialIndex) (hash : UInt64) : Nat :=
  if index.capacity == 0 then 0 else
    (mix hash &&& (index.capacity - 1).toUInt64).toNat

/-- Stored identifier plus one at a bucket; zero marks an empty bucket. -/
@[inline] def entry (index : @& MonomialIndex) (bucket : Nat) : Nat :=
  (Packed.read .u32 index (2 * bucket)).toNat

/-- Stored low-32-bit hash fingerprint at a bucket. -/
@[inline] def fingerprint (index : @& MonomialIndex) (bucket : Nat) : UInt64 :=
  Packed.read .u32 index (2 * bucket + 1)

private def store (buckets : ByteArray) (bucket : Nat) (id : Nat) (hash : UInt64) :
    MonomialIndex :=
  let buckets := Native.write buckets 4 (8 * bucket) (id + 1)
  Native.write buckets 4 (8 * bucket + 4) (hash &&& 0xffffffff).toNat

/-- First empty bucket of a probe sequence, within the given fuel. -/
private def probeFrom (buckets : ByteArray) (bucket : Nat) : Nat → Nat
  | 0 => bucket
  | fuel+1 =>
    if Packed.read .u32 buckets (2 * bucket) == 0 then bucket
    else probeFrom buckets ((bucket + 1) &&& (buckets.size / 8 - 1)) fuel

/-- First empty bucket of the probe sequence of `hash`. The capacity bound is
a defensive stop on fabricated full tables; a shaped table has empty buckets. -/
private def probe (buckets : ByteArray) (hash : UInt64) : Nat :=
  probeFrom buckets (mix hash &&& (buckets.size / 8 - 1).toUInt64).toNat (buckets.size / 8)

/-- Capacity required after one insertion. -/
def grownCapacity (index : @& MonomialIndex) (count : Nat) : Nat :=
  if count + 1 > index.capacity / 2 then max 16 (index.capacity * 2) else index.capacity

/-- Peak index payload, including the old index while rebuilding. -/
def peak (index : @& MonomialIndex) (count : Nat) : Nat :=
  let capacity := index.grownCapacity count
  8 * capacity + if capacity != index.capacity then index.bytes else 0

/-- Charge initialization, rehashing and packed-bucket insertion before mutation. -/
def work (index : @& MonomialIndex) (count : Nat) : Nat :=
  let capacity := index.grownCapacity count
  (if capacity != index.capacity then capacity + count * 3 else 0) + 2

/-- Insert a new stable identifier at the first empty bucket of its probe
sequence. The metadata hash accessor refers to the old arena; rebuilding
reinserts identifiers in increasing order, deterministically. -/
@[specialize] def insert (index : MonomialIndex) (count : Nat) (hash : UInt64)
    (hashAt : Nat → UInt64) : MonomialIndex := Id.run do
  let capacity := index.grownCapacity count
  let mut buckets : ByteArray := index
  if capacity != index.capacity then
    buckets := ByteArray.emptyWithCapacity (capacity * 8)
    for _ in [:capacity * 8] do buckets := buckets.push 0
    for id in [:count] do
      let hash := hashAt id
      buckets := store buckets (probe buckets hash) id hash
  return store buckets (probe buckets hash) count hash

end MonomialIndex
end Hex.Groebner
