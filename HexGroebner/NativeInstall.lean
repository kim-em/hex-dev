/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Native
public import HexGroebner.Packed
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
  divides the old one, bit 3 the old leading monomial divides the new one. -/
  flags : ByteArray := {}
  /-- Distinct LCMs of the non-product pairs in increasing term order, three
  little-endian u32 words each: representative position, number of earlier
  minimal LCMs tested, and flags (bit 1 dominated by an earlier minimal LCM). -/
  groups : ByteArray := {}
  /-- The product pairs as one row of a `PairSet`: bit `ids[p] % 8` of byte
  `ids[p] / 8` for every product position `p`, no longer than its last set bit. -/
  row : ByteArray := {}
  /-- The total degree of each LCM of `groups`, in the same order, as two
  little-endian u32 words each (low, then high). -/
  degrees : ByteArray := {}
  /-- Number of product positions. -/
  products : Nat := 0
  /-- Number of positions with flag bit 1. -/
  duplicates : Nat := 0
  /-- First position with flag bit 2, or the position count. -/
  retire : Nat := 0
  /-- First position with flag bit 3, or the position count. -/
  redundant : Nat := 0
  status : UInt8 := 1
  deriving Inhabited

/-- One packed exponent; callers check the arena geometry. -/
def exponent (arena : @& ByteArray) (width arity id i : Nat) : Nat :=
  Native.read arena width ((id*arity+i)*width)

/-- The cached support mask of an identifier: the second little-endian u64 word
of its 24-byte monomial-table metadata record. -/
def mask (metadata : @& ByteArray) (id : Nat) : Nat :=
  Native.read metadata 8 (24*id+8)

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

/-- Byte `j` of a row; bytes past its end are zero. -/
@[inline] def byte (row : ByteArray) (j : Nat) : UInt8 :=
  if h : j < row.size then row[j] else 0

/-- Bit `i` of a row: bit `i % 8` of byte `i / 8`. -/
@[inline] def bit (row : ByteArray) (i : Nat) : Bool :=
  (byte row (i / 8)).toNat.testBit (i % 8)

/-- `row` zero-extended to at least `bytes` bytes. -/
def widen (row : ByteArray) (bytes : Nat) : ByteArray :=
  if row.size < bytes then widen (row.push 0) bytes else row
termination_by bytes - row.size
decreasing_by simp only [ByteArray.size_push]; omega

/-- Set bit `i` of a row. -/
def mark (row : ByteArray) (i : Nat) : ByteArray :=
  let row := widen row (i / 8 + 1)
  row.set! (i / 8) (UInt8.ofNat ((byte row (i / 8)).toNat ||| 1 <<< (i % 8)))

/-- Exponent row of an arena identifier, as the plan reads it. -/
def row (arena : ByteArray) (width arity id : Nat) : Array Nat :=
  (Array.range arity).map fun i => exponent arena width arity id i

/-- Componentwise maximum of two exponent rows. -/
def lcmVec (arity : Nat) (a b : Array Nat) : Array Nat :=
  (Array.range arity).map fun i => max a[i]! b[i]!

/-- Disjoint supports. -/
def coprime (arity : Nat) (a b : Array Nat) : Bool :=
  (Array.range arity).all fun i => a[i]! == 0 || b[i]! == 0

/-- Valid geometry: an exponent arena of `count*arity` exponents of `width`
bytes, `count` metadata records, the new identifier and every lead in the
table, and one basis index below `2^32` per lead. -/
def valid (width arity count new : Nat) (arena metadata : @& ByteArray)
    (leads ids : @& Array Nat) : Bool :=
  (width == 1 || width == 2 || width == 4) && arena.size == count*arity*width &&
    metadata.size == count*24 && new < count && !leads.any (· ≥ count) &&
    ids.size == leads.size && !ids.any (· ≥ 4294967296)

/-- The position scan's state: flags, the product row and count, the LCM slot
table, the distinct non-product LCMs and their first positions, the duplicate
count, and the first retiring and redundant positions. -/
structure Scan where
  flags : ByteArray
  row : ByteArray := .empty
  products : Nat := 0
  slots : Std.HashMap (Array Nat) Nat := {}
  vectors : Array (Array Nat) := #[]
  reps : Array Nat := #[]
  duplicates : Nat := 0
  retire : Nat
  redundant : Nat

/-- The scan state before the first of `n` positions. -/
def Scan.init (n : Nat) : Scan :=
  { flags := ByteArray.emptyWithCapacity n, retire := n, redundant := n }

/-- One position `p` of `n`, with basis index `id`, pair LCM `lcm` and its
product, retirement (`divided`) and redundancy (`divides`) tests. A product
pair sets bit `id` of the product row; any other pair joins the group of its
LCM, or is a counted duplicate of an earlier one. -/
def scanStep (n p id : Nat) (lcm : Array Nat) (product divided divides : Bool) (s : Scan) : Scan :=
  let retire := if divided && s.retire == n then p else s.retire
  let redundant := if divides && s.redundant == n then p else s.redundant
  let flag : Nat := (if product then 1 else 0) + (if divided then 4 else 0) + if divides then 8 else 0
  if product then
    { s with flags := s.flags.push flag.toUInt8, row := mark s.row id, products := s.products + 1,
             retire, redundant }
  else match s.slots[lcm]? with
    | none =>
      { s with flags := s.flags.push flag.toUInt8, slots := s.slots.insert lcm s.reps.size,
               vectors := s.vectors.push lcm, reps := s.reps.push p, retire, redundant }
    | some _ =>
      { s with flags := s.flags.push (flag + 2).toUInt8, duplicates := s.duplicates + 1,
               retire, redundant }

/-- One distinct LCM of the group pass: state is the minimal list and the groups. -/
def groupStep (vectors : Array (Array Nat)) (reps : Array Nat) (g : Nat)
    (s : Array Nat × ByteArray) : Array Nat × ByteArray :=
  let tested := (s.1.findIdx? fun h => divides vectors[h]! vectors[g]!).getD s.1.size
  let dominated := tested < s.1.size
  (if dominated then s.1 else s.1.push g,
    push32 (push32 (push32 s.2 reps[g]!) tested) (if dominated then 2 else 0))

/-- Unbounded reference plan under the strict term order `less` on exponent
vectors. For each position `p`, the pair is `(ids[p], new)` with leading
monomials `leads[p]` and `new`. A product pair has disjoint support masks or
coprime exponent vectors; it is recorded in `row` and forms no LCM group, so it
neither enters the plan's groups nor filters other LCMs. When the support masks
are disjoint, each divisibility flag is tested only if the dividing monomial's
mask is zero. Equal LCMs keep their first pair; every other member is a counted
duplicate. Distinct LCMs are visited in increasing order; each is tested
against the earlier minimal LCMs in insertion order and is dominated by the
first that divides it. Identifier choice and hash tables do not affect the
plan. -/
def planWith (less : Array Nat → Array Nat → Bool) (width arity count new : Nat)
    (arena metadata : @& ByteArray) (leads ids : @& Array Nat) : Plan :=
  if !valid width arity count new arena metadata leads ids then { status := 0 } else
  let b := row arena width arity new
  let mb := mask metadata new
  let s := (List.range leads.size).foldl (fun s p =>
    let a := row arena width arity leads[p]!
    let ma := mask metadata leads[p]!
    let lcm := lcmVec arity a b
    let disjoint := ma &&& mb == 0
    scanStep leads.size p ids[p]! lcm (disjoint || coprime arity a b) ((!disjoint || mb == 0) && lcm == a)
      ((!disjoint || ma == 0) && lcm == b) s) (Scan.init leads.size)
  -- Stable merge sort, within the caller's `m * (log2 m + 1)` comparison reservation.
  let sorted := (List.range s.reps.size).mergeSort fun g h => !less s.vectors[h]! s.vectors[g]!
  let t := sorted.foldl (fun t g => groupStep s.vectors s.reps g t) (#[], ByteArray.empty)
  let degrees := sorted.foldl (fun d g =>
    let e := s.vectors[g]!.foldl (·+·) 0
    push32 (push32 d (e % 4294967296)) (e / 4294967296)) ByteArray.empty
  { flags := s.flags, groups := t.2, row := s.row, degrees, products := s.products,
    duplicates := s.duplicates, retire := s.retire, redundant := s.redundant }

/-- Reference plan for an order code of `less`; the native frame's definition. -/
def planReference (order : UInt8) (width arity count new : Nat) (arena metadata : @& ByteArray)
    (leads ids : @& Array Nat) : Plan :=
  planWith (less order) width arity count new arena metadata leads ids

/-- Native admission bounds: 2^20 positions and 2^26 position-exponents. -/
def admitted (width arity count positions : Nat) : Bool :=
  (width == 1 || width == 2 || width == 4) && 0 < arity && arity ≤ 4096 &&
    count ≤ 4294967295 && positions ≤ 1048576 && positions*arity ≤ 67108864

/-- Portable model of the bounded native frame. -/
def scanPortable (order width : UInt8) (arity count new : UInt64) (arena metadata : @& ByteArray)
    (leads ids : @& Array Nat) : Plan :=
  if admitted width.toNat arity.toNat count.toNat leads.size then
    planReference order width.toNat arity.toNat count.toNat new.toNat arena metadata leads ids
  else { status := 3 }

/-- Bounded native plan in `ffi/pair_install.h`. `arena` holds exactly
`count*arity` little-endian exponents of `width` bytes and `metadata` the
24-byte monomial records; `leads` and `ids` are borrowed identifiers. The frame
allocates private LCM vectors for the non-product pairs, a grouping table and
its outputs, mutates no Lean object and retains no pointer. It equals
`scanPortable`; private allocation failure panics out of memory, as Lean
allocation does. Words are serialized little-endian. -/
@[extern "lean_hex_groebner_install_scan"]
def scan (order width : UInt8) (arity count new : UInt64) (arena metadata : @& ByteArray)
    (leads ids : @& Array Nat) : Plan :=
  scanPortable order width arity count new arena metadata leads ids

/-- Native frame when enabled and admitted, otherwise the reference plan. -/
def plan (native : Bool) (order : UInt8) (width arity count new : Nat) (arena metadata : @& ByteArray)
    (leads ids : @& Array Nat) : Plan :=
  let attempt := if native && admitted width arity count leads.size && new < count then
      scan order width.toUInt8 arity.toUInt64 count.toUInt64 new.toUInt64 arena metadata leads ids
    else { status := 3 }
  if attempt.status == 3 then planReference order width arity count new arena metadata leads ids
  else attempt

/-- The Gebauer–Möller groups of a plan, three u32 words each, summarized: the
dominated groups, the divisor tests charged (a dominated group's dividing test
included) and, in order, the groups that queue a pair. -/
structure Tally where
  dominated : Nat := 0
  tests : Nat := 0
  queued : Array Nat := #[]

/-- One group of `tallyPortable`. -/
@[inline] def tallyStep (groups : ByteArray) (t : Tally) (g : Nat) : Tally :=
  let tested := (Packed.read .u32 groups (3*g+1)).toNat
  if (Packed.read .u32 groups (3*g+2)).toNat / 2 % 2 == 1 then
    { t with dominated := t.dominated + 1, tests := t.tests + (tested + 1) }
  else { t with tests := t.tests + tested, queued := t.queued.push g }

/-- Portable model of `tally`. -/
def tallyPortable (groups : @& ByteArray) : Tally :=
  (List.range (groups.size / 12)).foldl (tallyStep groups) {}

/-- The group tally in `ffi/pair_install.h`; it equals `tallyPortable`. -/
@[extern "lean_hex_groebner_install_tally"]
def tally (groups : @& ByteArray) : Tally := tallyPortable groups

end Hex.Groebner.Native.Install
