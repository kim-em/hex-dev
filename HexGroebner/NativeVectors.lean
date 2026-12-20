/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial
public import HexGroebner.NativeSignature

@[expose] public section

/-! Exponent vectors of products of arena monomials, and the Schreyer sort of
signatures, for signature F4.

Each portable definition is the reference: the proofs about
`Signature.compareRatio`, `Signature.query`, `Signature.pack` and the sorted
rows and selections are about it. The `@[extern]` versions compute the same
function natively (`HexGroebner/ffi/vectors.c`) on a bounded fast range and
pass all of their arguments to the exported portable definition everywhere
else.

Native fast range: a table whose packed exponents have exactly the `count`
rows its geometry implies, scalar arity and count, and identifiers that are
scalar naturals below `count`; `query` and `pack` also take fewer than `2^31`
identifiers, and `ratio` one of the orders `lex`, `grlex` and `grevlex`. The
sorts take one of those orders, at most 4096 variables, exactly 24 metadata
bytes per monomial, fewer than `2^31` signatures and indices below `2^32`. -/

namespace Hex.Groebner.Signature

/-- Exponent vector `Σ plus − Σ minus`; callers guarantee every coordinate is nonnegative. -/
def values (table : MonomialTable) (plus minus : Array Nat) : Array UInt64 := Id.run do
  let mut out := Array.emptyWithCapacity table.arity
  for i in [:table.arity] do
    let mut e : Nat := 0
    for a in plus do e := e + (table.exponent a i).toNat
    for a in minus do e := e - (table.exponent a i).toNat
    out := out.push e.toUInt64
  return out

/-- Compare two exponent vectors of equal length in a term order, as
`TermOrder.compareExponents` does. -/
def compareValues (order : TermOrder) (a b : Array UInt64) : Ordering :=
  let get := fun (v : Array UInt64) i => v[i]!.toNat
  match order with
  | .lex => BaseOrder.lex.compareOn (get a) (get b) 0 a.size
  | .grlex => BaseOrder.grlex.compareOn (get a) (get b) 0 a.size
  | .grevlex => BaseOrder.grevlex.compareOn (get a) (get b) 0 a.size
  | .block blocks rest _ => TermOrder.compareBlocksOn blocks rest a.size (get a) (get b)

/-- A signature `t·eᵢ`, identified by its index `i` and Schreyer monomial `t·lm(fᵢ)`. -/
structure Sig where
  index : Nat
  schreyer : Nat
  deriving BEq, Inhabited

/-- The Schreyer order on signatures. -/
@[inline] def compareSig (table : MonomialTable) (order : TermOrder) (a b : Sig) : Ordering :=
  (table.compare order a.schreyer b.schreyer).then (Ord.compare a.index b.index)

end Hex.Groebner.Signature

namespace Hex.Groebner.Native.Vectors
open Hex.Groebner.Signature

/-- Order comparison of the products `x·y` and `z·w` of arena monomials. -/
@[export lean_hex_groebner_ratio_portable]
def ratioPortable (table : MonomialTable) (order : TermOrder) (x y z w : Nat) : Ordering :=
  compareValues order (values table #[x, y] #[]) (values table #[z, w] #[])

/-- Native `ratioPortable`. Borrows the table and the order and allocates nothing. -/
@[extern "lean_hex_groebner_ratio"]
def ratio (table : @& MonomialTable) (order : @& TermOrder) (x y z w : Nat) : Ordering :=
  ratioPortable table order x y z w

/-- Coordinate `i` of the product of the arena monomials `ids`. -/
def sum (table : MonomialTable) (ids : Array Nat) (i : Nat) : Nat :=
  ids.foldl (fun e a => e + (table.exponent a i).toNat) 0

/-- Append coordinates `i, …, i + n - 1` of the product of `ids` to `out` as
`u32` words, or `none` when one of them exceeds `2^32 - 1`. -/
def packFrom (table : MonomialTable) (ids : Array Nat) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, out => some out
  | n + 1, i, out =>
    if sum table ids i > 4294967295 then none
    else packFrom table ids n (i + 1) (Native.Signature.push32 out (sum table ids i))

/-- Packed `u32` exponent vector of the product of `ids`, or `none` when a
coordinate exceeds `2^32 - 1`. -/
@[export lean_hex_groebner_pack_portable]
def packPortable (table : MonomialTable) (ids : Array Nat) : Option ByteArray :=
  packFrom table ids table.arity 0 (ByteArray.emptyWithCapacity (4 * table.arity))

/-- Native `packPortable`. Borrows every argument and allocates only the result. -/
@[extern "lean_hex_groebner_pack"]
def pack (table : @& MonomialTable) (ids : @& Array Nat) : Option ByteArray :=
  packPortable table ids

/-- Append coordinates `i, …, i + n - 1` of the product of `ids` to `out` as
`u64` words, or `none` when one of them reaches `2^64`. -/
def queryFrom (table : MonomialTable) (ids : Array Nat) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, out => some out
  | n + 1, i, out =>
    if sum table ids i ≥ 2^64 then none
    else queryFrom table ids n (i + 1)
      (Native.write (out ++ ByteArray.mk (Array.replicate 8 0)) 8 out.size (sum table ids i))

/-- The `u64` exponent vector of the product of `ids`, or `none` when a
coordinate reaches `2^64`. -/
@[export lean_hex_groebner_query_portable]
def queryPortable (table : MonomialTable) (ids : Array Nat) : Option ByteArray :=
  queryFrom table ids table.arity 0 (ByteArray.emptyWithCapacity (8 * table.arity))

/-- Native `queryPortable`. Borrows every argument and allocates only the result. -/
@[extern "lean_hex_groebner_query"]
def query (table : @& MonomialTable) (ids : @& Array Nat) : Option ByteArray :=
  queryPortable table ids

/-- Signatures in increasing Schreyer order, ties in input order: the
reference for `sortSigs`. -/
@[export lean_hex_groebner_sort_sigs_portable]
def sortSigsPortable (table : MonomialTable) (order : TermOrder) (sigs : Array Sig) : Array Sig :=
  (sigs.toList.mergeSort fun a b => compareSig table order a b != .gt).toArray

/-- Native `sortSigsPortable`. Borrows every argument and allocates only the result. -/
@[extern "lean_hex_groebner_sort_sigs"]
def sortSigs (table : @& MonomialTable) (order : @& TermOrder) (sigs : @& Array Sig) : Array Sig :=
  sortSigsPortable table order sigs

/-- Positions of `sigs` in increasing Schreyer order, ties in input order: the
reference for `sortPositions`. -/
@[export lean_hex_groebner_sort_positions_portable]
def sortPositionsPortable (table : MonomialTable) (order : TermOrder) (sigs : Array Sig) :
    Array Nat :=
  ((Array.range sigs.size).toList.mergeSort fun a b =>
    compareSig table order sigs[a]! sigs[b]! != .gt).toArray

/-- Native `sortPositionsPortable`. Borrows every argument and allocates only the result. -/
@[extern "lean_hex_groebner_sort_positions"]
def sortPositions (table : @& MonomialTable) (order : @& TermOrder) (sigs : @& Array Sig) :
    Array Nat :=
  sortPositionsPortable table order sigs

end Hex.Groebner.Native.Vectors
