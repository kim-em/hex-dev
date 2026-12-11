/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Native
public import Std.Data.HashMap

@[expose] public section

/-! Gebauer–Möller installation plan on transient LCM exponent vectors. The
plan reads only a borrowed exponent arena; LCMs are never interned here. The
caller charges the plan's work and interns only the LCMs of retained pairs. -/

namespace Hex.Groebner.Native.Install

/-- Status 1 is complete, 0 rejects invalid geometry or identifiers, and 3
declines a native frame outside its admission bounds. -/
structure Plan where
  /-- One byte per position: bit 0 a product pair (coprime leading monomials),
  bit 1 an equal-LCM duplicate omitted by GM, bit 2 the new leading monomial
  divides the old one. -/
  flags : ByteArray := {}
  /-- Distinct LCMs in increasing term order, three little-endian u32 words each:
  representative position, number of earlier minimal LCMs tested, and flags
  (bit 0 product representative, bit 1 dominated by an earlier minimal LCM). -/
  groups : ByteArray := {}
  /-- Increasing positions of product pairs, one u32 word each. -/
  products : ByteArray := {}
  /-- Number of positions with flag bit 1. -/
  duplicates : Nat := 0
  /-- First position with flag bit 2, or the position count. -/
  retire : Nat := 0
  status : UInt8 := 1
  deriving Inhabited

/-- One packed exponent; callers check the arena geometry. -/
def exponent (arena : @& ByteArray) (width arity id i : Nat) : Nat :=
  Native.read arena width ((id*arity+i)*width)

/-- Strict term order on exponent vectors: 0 lex, 2 grevlex, any other code grlex. -/
def less (order : UInt8) (x y : Array Nat) : Bool := Id.run do
  if order != 0 then
    let d := x.foldl (·+·) 0
    let e := y.foldl (·+·) 0
    if d != e then return d < e
  let n := x.size
  for k in [:n] do
    let i := if order == 2 then n-1-k else k
    if x[i]! != y[i]! then return if order == 2 then y[i]! < x[i]! else x[i]! < y[i]!
  return false

/-- Componentwise divisibility of exponent vectors of equal length. -/
def divides (x y : Array Nat) : Bool := Id.run do
  for i in [:x.size] do
    if x[i]! > y[i]! then return false
  return true

/-- Append one little-endian u32 word. -/
def push32 (bytes : ByteArray) (value : Nat) : ByteArray :=
  bytes.push (UInt8.ofNat value) |>.push (UInt8.ofNat (value/256))
    |>.push (UInt8.ofNat (value/65536)) |>.push (UInt8.ofNat (value/16777216))

/-- Unbounded reference plan under the strict term order `less` on exponent
vectors. For each position `p`, the pair is `(leads[p], new)`. Equal LCMs keep their first product pair, otherwise their
first pair; every other member is a counted duplicate unless both it and the
current representative are product pairs. Distinct LCMs are visited in
increasing order; each is tested against the earlier minimal LCMs in insertion
order and is dominated by the first that divides it. Product LCMs remain
filters. Identifier choice and hash tables do not affect the plan. -/
def planWith (less : Array Nat → Array Nat → Bool) (width arity count new : Nat)
    (arena : @& ByteArray) (leads : @& Array Nat) : Plan := Id.run do
  let n := leads.size
  if (width != 1 && width != 2 && width != 4) || arena.size != count*arity*width ||
      new ≥ count || leads.any (· ≥ count) then return { status := 0 }
  let row := fun id => (Array.range arity).map fun i => exponent arena width arity id i
  let b := row new
  let mut flags := ByteArray.emptyWithCapacity n
  let mut products := ByteArray.empty
  let mut slots : Std.HashMap (Array Nat) Nat := {}
  let mut vectors : Array (Array Nat) := #[]
  let mut reps : Array Nat := #[]
  let mut repProduct : Array Bool := #[]
  let mut duplicates := 0
  let mut retire := n
  for p in [:n] do
    let a := row leads[p]!
    let lcm := (Array.range arity).map fun i => max a[i]! b[i]!
    let product := (Array.range arity).all fun i => a[i]! == 0 || b[i]! == 0
    let divided := lcm == a
    if divided && retire == n then retire := p
    if product then products := push32 products p
    let mut flag := (if product then 1 else 0) + (if divided then 4 else 0)
    match slots[lcm]? with
    | none =>
      slots := slots.insert lcm reps.size
      vectors := vectors.push lcm
      reps := reps.push p
      repProduct := repProduct.push product
    | some g =>
      let old := repProduct[g]!
      if !product || !old then
        duplicates := duplicates + 1
        flag := flag + 2
      if product && !old then
        reps := reps.set! g p
        repProduct := repProduct.set! g true
    flags := flags.push flag.toUInt8
  -- Stable merge sort, within the caller's `m * (log2 m + 1)` comparison reservation.
  let sorted := (List.range reps.size).mergeSort fun g h => !less vectors[h]! vectors[g]!
  let mut minimal : Array Nat := #[]
  let mut groups := ByteArray.empty
  for g in sorted do
    let v := vectors[g]!
    let tested := (minimal.findIdx? fun h => divides vectors[h]! v).getD minimal.size
    let dominated := tested < minimal.size
    if !dominated then minimal := minimal.push g
    groups := push32 (push32 (push32 groups reps[g]!) tested)
      ((if repProduct[g]! then 1 else 0) + (if dominated then 2 else 0))
  return { flags, groups, products, duplicates, retire }

/-- Reference plan for an order code of `less`; the native frame's definition. -/
def planReference (order : UInt8) (width arity count new : Nat) (arena : @& ByteArray)
    (leads : @& Array Nat) : Plan :=
  planWith (less order) width arity count new arena leads

/-- Native admission bounds: 16384 positions and 2^22 position-exponents. -/
def admitted (width arity count positions : Nat) : Bool :=
  (width == 1 || width == 2 || width == 4) && 0 < arity && arity ≤ 4096 &&
    count ≤ 4294967295 && positions ≤ 16384 && positions*arity ≤ 4194304

/-- Portable model of the bounded native frame. -/
def scanPortable (order width : UInt8) (arity count new : UInt64) (arena : @& ByteArray)
    (leads : @& Array Nat) : Plan :=
  if admitted width.toNat arity.toNat count.toNat leads.size then
    planReference order width.toNat arity.toNat count.toNat new.toNat arena leads
  else { status := 3 }

/-- Bounded native plan in `ffi/pair_install.h`. `arena` holds exactly
`count*arity` little-endian exponents of `width` bytes; `leads` are borrowed
identifiers. The frame allocates private LCM vectors, a grouping table and its
outputs (below 32 MiB at the admission bound), mutates no Lean object and
retains no pointer. It equals `scanPortable`; private allocation failure panics
out of memory, as Lean allocation does. Words are serialized little-endian. -/
@[extern "lean_hex_groebner_install_scan"]
def scan (order width : UInt8) (arity count new : UInt64) (arena : @& ByteArray)
    (leads : @& Array Nat) : Plan :=
  scanPortable order width arity count new arena leads

/-- Native frame when enabled and admitted, otherwise the reference plan. -/
def plan (native : Bool) (order : UInt8) (width arity count new : Nat) (arena : @& ByteArray)
    (leads : @& Array Nat) : Plan :=
  let attempt := if native && admitted width arity count leads.size && new < count then
      scan order width.toUInt8 arity.toUInt64 count.toUInt64 new.toUInt64 arena leads
    else { status := 3 }
  if attempt.status == 3 then planReference order width arity count new arena leads else attempt

end Hex.Groebner.Native.Install
