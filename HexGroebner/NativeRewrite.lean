/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial
public import HexGroebner.Packed

@[expose] public section

/-! The rewriter scan of signature F4's rewrite criterion.

`scanPortable` is the reference: the proofs about `Signature.rewriter` are
about it. The `@[extern]` `scan` computes the same function natively
(`HexGroebner/ffi/rewrite.c`) on a bounded fast range and passes all of its
arguments to the exported portable definition everywhere else.

Native fast range: a table whose packed exponents and metadata have exactly the
`count` rows its geometry implies, scalar arity and count, one of the orders
`lex`, `grlex` and `grevlex`, a scalar target below `count`, and members that
are scalar naturals with a rank and a packed Schreyer identifier below
`count`. -/

namespace Hex.Groebner.Native.Rewrite

/-- One member `k` of the scan: keep the current choice unless the Schreyer
monomial of `k` divides `target` and `k` has a larger rank, or an equal rank
and a larger Schreyer monomial. -/
def step (table : MonomialTable) (order : TermOrder) (schreyer : ByteArray) (rank : Array Nat)
    (target : Nat) (result : Option Nat) (k : Nat) : Option Nat :=
  let sc := (Packed.read .u32 schreyer k).toNat
  if !table.divides sc target then result else
  match result with
  | none => some k
  | some old =>
    if rank[k]! > rank[old]! || (rank[k]! == rank[old]! &&
        table.compare order sc (Packed.read .u32 schreyer old).toNat == .gt) then some k
    else some old

/-- The member of largest rank whose Schreyer monomial divides `target`; among
equal ranks the larger Schreyer monomial, then the earlier member. -/
@[export lean_hex_groebner_rewriter_portable]
def scanPortable (table : MonomialTable) (order : TermOrder) (members : Array Nat)
    (schreyer : ByteArray) (rank : Array Nat) (target : Nat) : Option Nat :=
  members.foldl (step table order schreyer rank target) none

/-- Native `scanPortable`. Borrows every argument but the target and allocates
only the result. -/
@[extern "lean_hex_groebner_rewriter"]
def scan (table : @& MonomialTable) (order : @& TermOrder) (members : @& Array Nat)
    (schreyer : @& ByteArray) (rank : @& Array Nat) (target : Nat) : Option Nat :=
  scanPortable table order members schreyer rank target

end Hex.Groebner.Native.Rewrite
