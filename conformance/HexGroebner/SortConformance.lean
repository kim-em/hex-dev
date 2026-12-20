/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial

public section

/-! Native-versus-portable checks for the stable decreasing identifier sort used for
symbolic columns. The native provider must return exactly `sortAttempt`'s Lean body:
`none` outside `sortAdmits`, otherwise the portable merge sort. Inputs cover the
packed-key route (degree and exponents within 16 bytes) and the comparison route
(wider keys, degrees above `2^32`), every width, duplicate identifiers, block orders,
out-of-range identifiers and malformed arenas. -/

namespace Hex.Groebner.SortConformance

/-- A table of `count` monomials in `arity` variables; `large` forces wide exponents. -/
private def table (arity count seed : Nat) (large : UInt64) : Option MonomialTable := Id.run do
  let mut t : MonomialTable := { arity }
  for i in [:count] do
    let values := (Array.range arity).map fun j =>
      if (i+j+seed)%11 == 0 then large else ((i*7+j*3+seed+i/3)%5).toUInt64
    let next := t.internOwned values 100000 100000000 100000000
    let .ok _ := next.result | return none
    t := next.table
  return some t

private def ids (count size seed : Nat) : Array Nat :=
  (Array.range size).map fun i => if count == 0 then i else (i*37+seed*13+i*i)%count

/-- Identifiers at or above the count make the portable comparison read outside
the arena, so for them only the refusal itself is compared. -/
private def check (t : MonomialTable) (order : TermOrder) (ids : Array Nat) : Bool :=
  if ids.all (· < t.count) then
    let expected := if t.sortAdmits order ids then some (t.sortPortable order ids) else none
    t.sortAttempt order ids == expected && t.sortDescending order ids == t.sortPortable order ids
  else t.sortAttempt order ids == none && !t.sortAdmits order ids

/-- Portable equality of the native sort on admitted and refused inputs. -/
def checks (seed : Nat) (full := true) : Bool := Id.run do
  let orders : List TermOrder := [.lex, .grlex, .grevlex, .block [(.grevlex,1)] .grevlex]
  for arity in (if full then [0,1,2,3,7,11,12,13,17] else [0,1,3,13]) do
    for large in ([3,255,65535,4294967295] : List UInt64) do
      for count in [1,2,40] do
        let some t := table arity count seed large | return false
        for size in (if full then [0,1,2,3,17,64,257] else [0,1,2,17]) do
          let xs := ids t.count size seed
          for order in orders do
            if !check t order xs then return false
            -- An identifier at the count, and a huge one, refuse admission.
            if !check t order (xs.push t.count) then return false
            if !check t order (xs.push (2^70)) then return false
            -- Malformed arenas refuse admission.
            if !check { t with metadata := t.metadata.push 0 } order xs then return false
            if !check { t with exponents := t.exponents.push 0 } order xs then return false
  return true

#guard checks 0 false
#guard checks 5 false

/-- The coordinate-work bound `ids.size * (arity + 1) ≤ 2^27`: at 4096 variables
32760 identifiers are admitted and 32761 refused, natively and in Lean. -/
def boundChecks : Bool := Id.run do
  let some t := table 4096 1 0 3 | return false
  let admitted := Array.replicate 32760 0
  let refused := admitted.push 0
  return t.sortAdmits .grevlex admitted && (t.sortAttempt .grevlex admitted).isSome &&
    !t.sortAdmits .grevlex refused && t.sortAttempt .grevlex refused == none

#guard boundChecks

/-- info: 'Hex.Groebner.MonomialTable.sortDescending_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MonomialTable.sortDescending_eq

end Hex.Groebner.SortConformance
