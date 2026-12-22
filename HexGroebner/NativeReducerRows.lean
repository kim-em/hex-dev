/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Reducer
public import HexGroebner.ReducerCache
public import HexGroebner.NativeVectors
public import HexGroebner.NativeClose

public section

/-! The rows of signature symbolic preprocessing, and the native attempt that
performs admitted iterations of its reducer loop (`Signature.addReducers`). The
attempt lives in a native carrier because its C code calls back into the
exported definitions here and in `HexGroebner.NativeClose`. -/

namespace Hex.Groebner
namespace Signature
open Computation

/-- One matrix row `multiplier·basis[source]` with its signature. -/
structure Row where
  sig : Sig
  polynomial : Polynomial
  /-- A selected signature row, rather than a symbolic reducer row. -/
  selected : Bool
  source : Nat
  multiplier : Nat
  /-- A reducer row repeating the signature of the row before it. -/
  duplicate : Bool := false
  deriving Inhabited

/-- Cache and rows of the reducer loop. -/
abbrev Rows := ReducerCache × Array Row

/-- Values that the native attempt reads as unboxed machine words. -/
@[inline] private def small (n : Nat) : Bool := n < USize.size / 2

/-- Whether the native attempt performs iteration `j` of the reducer loop on
`ws`. It is decided before the iteration changes any state, and admits only
iterations that complete without exhausting an allowance or widening the
exponents: a position without a reducer, or a reducer row whose quotient,
signature and product stay within the arena's width, the monomial limit and
the work and byte allowances, which cover the worst case of both interned
monomials, the cached product and the support bitmap. The order is graded. -/
def admits (context : Context) (limits : Limits) (basis : Array BasisElement)
    (index schreyer : ByteArray) (elements : Array Nat) (largest : Sig) (wave : Array Nat)
    (found : ByteArray) (j : Nat) (ws : Workspace) : Bool := Id.run do
  let table := ws.table
  let work := ws.statistics.work
  let allocated := ws.statistics.allocatedBytes
  if !limits.nativeMonomials || !(context.order == .grevlex || context.order == .grlex) then return false
  if !(small limits.work && small limits.packedBytes && small limits.monomials &&
      small context.variables && small work && small allocated && small largest.index &&
      small largest.schreyer && small j && small table.arity && small table.count &&
      small table.hashBits && small table.work) then return false
  if j ≥ wave.size then return false
  let m := wave[j]!
  if !small m || 4 * j + 4 > found.size then return false
  let k := (Packed.read .u32 found j).toNat
  if k == 0 then return true
  if k - 1 ≥ elements.size then return false
  let d := elements[k - 1]!
  if !small d || d ≥ basis.size || 4 * d + 4 > index.size || 4 * d + 4 > schreyer.size then
    return false
  let g := basis[d]!.polynomial
  let terms := g.support.size / 4
  if terms == 0 || g.support.size % 4 != 0 then return false
  let lead := g.monomial 0
  let sc := (Packed.read .u32 schreyer d).toNat
  let count := table.count
  if count > 4294967295 || table.arity != context.variables || table.arity == 0 || m ≥ count ||
      lead ≥ count || sc ≥ count || largest.schreyer ≥ count then return false
  if !table.divides lead m then return false
  let cap := match table.width with | .u8 => 255 | .u16 => 65535 | .u32 => 4294967295
  if table.degree m + table.degree sc > cap then return false
  if count + terms + 3 ≥ limits.monomials then return false
  if min MonomialTable.productTerms (MonomialTable.productQuantum / (3 * table.arity + 4)) ≤ 1 then
    return false
  let capacity := table.index.capacity
  let per := (count + terms + 4) * (table.arity + 1) + 4096
  let bits := (count + terms + 3 + 7) / 8
  let needWork := (terms + 4) * per + 2 * (context.variables + 1) + 2 + g.support.size +
    g.coefficients.size + terms + bits + 4 * capacity + 28 * (count + terms + 3)
  if work > limits.work || needWork > limits.work - work then return false
  let bytes := table.bytes
  let needBytes := g.support.size + 8 + bits + (terms + 3) * (table.arity * table.width.bytes + 28) +
    table.arity * 4 + 28 + 64 + 24 * capacity + 96 * (count + terms + 3)
  if allocated + bytes > limits.packedBytes || needBytes > limits.packedBytes - allocated - bytes then
    return false
  return true

@[export lean_hex_groebner_product_reference]
private def productReferenceExport (table : MonomialTable) (a b maxCount maxBytes maxWork : Nat) :
    InternResult :=
  table.combineReference .product a b maxCount maxBytes maxWork true

/-- The outcome of a native reducer-row attempt: the position of the first
iteration not performed, and the cache, rows and workspace before it. -/
structure RowsAttempt where
  next : Nat
  rows : Rows
  workspace : Workspace

/-- Admitted iterations of `step` from position `j`, at most `fuel`, stopping at
the first iteration that is not admitted or fails. -/
def attemptPortable (context : Context) (limits : Limits) (basis : Array BasisElement)
    (index schreyer : ByteArray) (elements : Array Nat) (largest : Sig) (wave : Array Nat)
    (found : ByteArray) (step : Nat → Rows → Computation Rows) (fuel j : Nat) (st : Rows)
    (ws : Workspace) : RowsAttempt :=
  go fuel j st ws
where
  go : Nat → Nat → Rows → Workspace → RowsAttempt
  | 0, j, st, ws => ⟨j, st, ws⟩
  | n + 1, j, st, ws =>
    if admits context limits basis index schreyer elements largest wave found j ws then
      match (step j st).run ws with
      | (.ok next, ws') => go n (j + 1) next ws'
      | _ => ⟨j, st, ws⟩
    else ⟨j, st, ws⟩

/-- Native reducer-row iterations (`lean_hex_groebner_reducer_rows`), exactly
`attemptPortable` when `step` is `Signature.reducerStep` at these arguments.
Native conformance checks the C provider. -/
@[extern "lean_hex_groebner_reducer_rows"]
def attempt (context : @& Context) (limits : @& Limits) (basis : @& Array BasisElement)
    (index schreyer : @& ByteArray) (elements : @& Array Nat) (largest : @& Sig)
    (wave : @& Array Nat) (found : @& ByteArray) (step : @& (Nat → Rows → Computation Rows))
    (fuel : @& Nat) (j : Nat) (st : Rows) (ws : Workspace) : RowsAttempt :=
  attemptPortable context limits basis index schreyer elements largest wave found step fuel j st ws

end Signature
end Hex.Groebner
