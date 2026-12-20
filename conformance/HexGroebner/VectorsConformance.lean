/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeVectors

public section

namespace Hex.Groebner.VectorsConformance
open Native.Vectors

/-- Interned tables at every exponent width, with repeated monomials. -/
private def table (arity count seed : Nat) (large : UInt64) : Option MonomialTable := Id.run do
  let mut table : MonomialTable := { arity }
  for id in [:count] do
    let values := (Array.range arity).map fun i =>
      if (id + i + seed) % 5 == 0 then 0 else large + ((id * 7 + i * 3 + seed) % 4).toUInt64
    let next := table.internOwned values 100 10000000 10000000
    if !next.result.isOk then return none
    table := next.table
  return some table

private def orders : List TermOrder :=
  [.lex, .grlex, .grevlex, .block [(.grevlex, 1)] .grevlex, .block [(.lex, 2)] .grlex]

/-- Compare the native kernels with their portable references at every width,
including products whose coordinates exceed `2^32 - 1`, block orders and
empty identifier arrays. Identifiers stay below `count`, whose portable reads
would otherwise panic; the C self-test covers the others. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for arity in [0,1,3,9] do
    for large in ([0,300,70000,4294967292] : List UInt64) do
      for count in [1,6,17] do
        let some t := table arity count seed large | return false
        let n := t.count
        for k in [0:12] do
          let x := (k * 5 + seed) % n
          let y := (k * 3 + 1) % n
          let z := if k % 4 == 0 then y else (k * 7 + seed + 2) % n
          let w := if k % 4 == 0 then x else (k + 3) % n
          for order in orders do
            if ratio t order x y z w != ratioPortable t order x y z w then return false
          let ids := (Array.range (k % 5)).map fun j => (j * 11 + k + seed) % n
          if pack t ids != packPortable t ids then return false
          if query t ids != queryPortable t ids then return false
  return true

/-- Geometry outside the native fast range reaches the portable reference. -/
def malformedChecks (seed : Nat) : Bool := Id.run do
  let some t := table 3 9 seed 0 | return false
  let ids := #[0,1,2,3,4,5,6,7,8,2,1].map (· % t.count)
  let inputs := #[t,{ t with count := 2^90 },{ t with arity := 2 },{ t with arity := 1 },
    { t with count := t.count - 1 },{ t with exponents := t.exponents.push 0 }]
  for input in inputs do
    for order in orders do
      if ratio input order 1 2 3 0 != ratioPortable input order 1 2 3 0 then return false
    if pack input ids != packPortable input ids then return false
    if query input ids != queryPortable input ids then return false
  return true

/-- Signatures over the identifiers of `t`, with few indices so that equal
signatures and equal Schreyer monomials recur. -/
private def sigs (t : MonomialTable) (size seed : Nat) : Array Signature.Sig :=
  (Array.range size).map fun j =>
    ⟨if (j + seed) % 7 == 0 then 4294967295 else (j * 5 + seed) % 3, (j * 13 + seed * 3) % t.count⟩

/-- The native signature sorts agree with their portable references at every
width and order, on empty and repeated inputs, and on inputs outside the fast
range: indices from `2^32`, block orders and malformed metadata. -/
def sortChecks (seed : Nat) : Bool := Id.run do
  for arity in [0,1,3,9] do
    for large in ([0,300,70000,4294967292] : List UInt64) do
      for count in [1,6,17] do
        let some t := table arity count seed large | return false
        for size in [0,1,2,5,40] do
          let ss := sigs t size seed
          let wide := ss.push ⟨4294967296, 0⟩
          -- A longer metadata buffer leaves the fast range; every portable read stays in bounds.
          let longer := { t with metadata := t.metadata ++ ByteArray.mk (Array.replicate 24 0) }
          for order in orders do
            for (input, xs) in [(t, ss), (t, wide), (longer, ss)] do
              if sortSigs input order xs != sortSigsPortable input order xs then return false
              if sortPositions input order xs != sortPositionsPortable input order xs then
                return false
  return true

#guard runtimeChecks 0
#guard runtimeChecks 17
#guard malformedChecks 0
#guard malformedChecks 5
#guard sortChecks 0
#guard sortChecks 11

end Hex.Groebner.VectorsConformance
