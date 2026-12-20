/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeLeads

public section

namespace Hex.Groebner.LeadsConformance
open Native.Leads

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

/-- Compare the native scan with its portable reference on every position,
start, charge and exhaustion boundary, including out-of-range and
non-scalar identifiers and arguments. Positions stay inside `leads`, whose
portable read would otherwise panic; the C self-test covers the others. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for arity in [0,1,3,9,70] do
    for large in ([0,300,70000] : List UInt64) do
      for count in [0,1,6,17] do
        let some t := table arity count seed large | return false
        let leads := (Array.range (count + 3)).map fun k =>
          if k == count then 2^70 else if k == count + 1 then count + 4 else (k * 5 + seed) % (count + 1)
        for i in [0,1,count/2,count,count+1,count+2] do
          for j in [0,1,count+3,2^66] do
            for charge in [0,1,arity+1,2^67] do
              for work in [0,5,2^68] do
                for maxWork in [0,1,4,work+charge*3,work+charge*(count+3),work+charge*(count+4),
                    2^62,2^90] do
                  let x := redundant t leads i charge maxWork j work
                  let y := redundantPortable t leads i charge maxWork j work
                  if x != y then return false
  return true

/-- Geometry outside the native fast range reaches the portable reference.
Every geometry keeps portable reads in bounds; a non-scalar arity is omitted,
since its portable exponent loop does not finish. -/
def malformedChecks (seed : Nat) : Bool := Id.run do
  let some t := table 3 9 seed 0 | return false
  -- Interning merges repeated monomials, so identifiers stay below the actual count.
  let leads := #[0,1,2,3,4,5,6,7,8,2,1].map (· % t.count)
  let inputs := #[t,{ t with count := 2^90 },{ t with arity := 2 },{ t with arity := 1 },
    { t with count := t.count - 1 },{ t with exponents := t.exponents.push 0 },
    { t with metadata := t.metadata.push 0 }]
  for input in inputs do
    for i in [0,3,9,10] do
      for maxWork in [0,7,100,2^90] do
        if redundant input leads i 4 maxWork 0 1 != redundantPortable input leads i 4 maxWork 0 1 then
          return false
  return true

/-- The native proper-LCM test agrees with its portable reference on every
identifier tuple of small tables at every width, with variable counts up to and
past the arity and identifiers past the arena whose reads stay inside it (or
make none), including non-scalar ones. -/
def properChecks (seed : Nat) : Bool := Id.run do
  for arity in [1,3,9,70] do
    for large in ([0,300,70000] : List UInt64) do
      let some t := table arity 7 seed large | return false
      let ids := (List.range t.count) ++ [t.count, t.count + 5, 2^70]
      for n in [0,1,arity,arity+1,2*arity,2^66] do
        for lcm in ids do
          for middle in ids do
            for left in [0, t.count / 2, t.count + 1] do
              for right in [1, t.count - 1, 2^70] do
                -- Coordinates past the arena make the portable reads panic.
                let inside := fun id => id * arity + n ≤ t.count * arity
                if n > 0 && !(inside lcm && inside middle && inside left && inside right) then
                  continue
                if proper t n lcm middle left right != properPortable t n lcm middle left right then
                  return false
  return true

#guard runtimeChecks 0
#guard malformedChecks 0
#guard properChecks 0

end Hex.Groebner.LeadsConformance
