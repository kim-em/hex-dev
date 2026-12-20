/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeRewrite
public import HexGroebner.NativeSignature

public section

namespace Hex.Groebner.RewriteConformance
open Native.Rewrite

/-- Interned tables at every exponent width, with repeated monomials. -/
private def table (arity count seed : Nat) (large : UInt64) : Option MonomialTable := Id.run do
  let mut table : MonomialTable := { arity }
  for id in [:count] do
    let values := (Array.range arity).map fun i =>
      if (id + i + seed) % 3 == 0 then 0 else large + ((id * 7 + i * 3 + seed) % 3).toUInt64
    let next := table.internOwned values 100 10000000 10000000
    if !next.result.isOk then return none
    table := next.table
  return some table

private def orders : List TermOrder :=
  [.lex, .grlex, .grevlex, .block [(.grevlex, 1)] .grevlex, .block [(.lex, 2)] .grlex]

/-- Labels, ranks with ties and members for a table of `n` monomials. -/
private def labels (n seed : Nat) : ByteArray × Array Nat × Array Nat :=
  let size := 9
  let schreyer := (List.range size).foldl
    (fun b k => Native.Signature.push32 b ((k * 5 + seed) % n)) {}
  let rank := (Array.range size).map fun k => if k % 3 == 0 then 4 else (k * 7 + seed) % 3
  let members := (Array.range (size + 2)).map fun j => (j * 4 + seed) % size
  (schreyer, rank, members)

/-- Compare the native scan with its portable reference at every width and
order, on every target, with rank ties and repeated members. Members keep a
rank and a label, whose portable reads would otherwise panic; the C self-test
covers the others. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for arity in [0,1,3,9] do
    for large in ([0,300,70000] : List UInt64) do
      for count in [1,6,17] do
        let some t := table arity count seed large | return false
        let (schreyer, rank, members) := labels t.count seed
        for target in [:t.count] do
          for order in orders do
            for m in [members, members.extract 0 3, #[]] do
              if scan t order m schreyer rank target != scanPortable t order m schreyer rank target then
                return false
  return true

/-- Geometry outside the native fast range reaches the portable reference. -/
def malformedChecks (seed : Nat) : Bool := Id.run do
  let some t := table 3 9 seed 0 | return false
  let (schreyer, rank, members) := labels t.count seed
  let inputs := #[t,{ t with count := 2^90 },{ t with arity := 2 },{ t with arity := 1 },
    { t with count := t.count - 1 },{ t with exponents := t.exponents.push 0 },
    { t with metadata := t.metadata.push 0 }]
  for input in inputs do
    for order in orders do
      for target in [0, t.count - 1, t.count, 2^70] do
        -- A raised count admits targets past the real rows, whose portable reads panic.
        if target ≥ t.count && input.count > t.count then continue
        if scan input order members schreyer rank target !=
            scanPortable input order members schreyer rank target then return false
  return true

#guard runtimeChecks 0
#guard runtimeChecks 5
#guard malformedChecks 0
#guard malformedChecks 2

end Hex.Groebner.RewriteConformance
