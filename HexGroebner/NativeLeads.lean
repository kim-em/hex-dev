/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial

@[expose] public section

/-! Leading-monomial divisor scan of interreduction, and the proper-LCM test
of the chain criterion.

`redundantPortable` is the reference: the proofs about `Computation.minimal`
are about it. The `@[extern]` `redundant` computes the same function natively
(`HexGroebner/ffi/leads.c`) on a bounded fast range and passes all of its
arguments to the exported portable definition everywhere else.

Native fast range: a table whose packed exponents and metadata have exactly the
`count` rows its geometry implies, and scalar naturals for the arity, count,
scanned position, charge, allowance and counter. Leading identifiers that are
not scalar exceed `count`, so they divide nothing. -/

namespace Hex.Groebner.Native.Leads

/-- Scan `leads[j:]` for an earlier or proper divisor of `leads[i]`, charging
`charge` per visit. Returns `none` on exhaustion, with the exact charged prefix. -/
@[export lean_hex_groebner_redundant_portable]
def redundantPortable (table : MonomialTable) (leads : Array Nat) (i charge maxWork : Nat) :
    Nat → Nat → Option Bool × Nat
  | j, work =>
    if j < leads.size then
      let next := work + charge
      if next > maxWork then (none, work) else
      let other := leads[j]!
      let leading := leads[i]!
      if j != i && table.divides other leading && (other != leading || j < i) then (some true, next)
      else redundantPortable table leads i charge maxWork (j + 1) next
    else (some false, work)
termination_by j => leads.size - j

/-- Native `redundantPortable`. Borrows the table and leading identifiers,
mutates nothing and retains no pointer; the exported portable definition takes
its own references to both. -/
@[extern "lean_hex_groebner_redundant"]
def redundant (table : @& MonomialTable) (leads : @& Array Nat) (i charge maxWork j work : Nat) :
    Option Bool × Nat :=
  redundantPortable table leads i charge maxWork j work

/-- The proper-LCM test of the chain criterion for the pair LCM `lcm` of
`left` and `right` through `middle`: whether some coordinate below `variables`
of `lcm` exceeds both `left`'s and `middle`'s, and whether one exceeds both
`right`'s and `middle`'s. -/
@[export lean_hex_groebner_proper_portable]
def properPortable (table : MonomialTable) (variables lcm middle left right : Nat) : Bool × Bool :=
  (List.range variables).foldl (fun b i =>
    let bound := table.exponent lcm i
    let value := table.exponent middle i
    (b.1 || max (table.exponent left i) value < bound,
      b.2 || max (table.exponent right i) value < bound)) (false, false)

/-- Native `properPortable` (`ffi/leads.c`) when every identifier is a scalar
whose `variables` coordinates lie in the packed exponents; the exported portable
definition otherwise. Borrows the table and retains no pointer. -/
@[extern "lean_hex_groebner_proper"]
def proper (table : @& MonomialTable) (variables lcm middle left right : Nat) : Bool × Bool :=
  properPortable table variables lcm middle left right

end Hex.Groebner.Native.Leads
