/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Reducer
public import HexGroebner.ReducerCache
import all HexGroebner.Runtime

public section

/-! One iteration of the F4 symbolic closure loop, and the native attempt that
performs admitted iterations of it. The attempt lives in its own native carrier
because its C code calls back into the exported definitions here. -/

namespace Hex.Groebner
open Computation

namespace SymbolicMatrix

/-- Cache, cursor and reducers of the symbolic closure loop. -/
abbrev Closure := ReducerCache × Nat × Array SymbolicReducer

/-- One iteration of the closure loop: stop at the end of the queue; skip an
initial leading identifier; otherwise queue the support of the reducer of the
monomial at the cursor, if there is one. The cache remembers the reducer for
the monomial with the index stamp, to seed its lookup in later rounds. -/
def step (context : Context) (limits : Limits) (index : ReducerIndex) (basis : Array BasisElement)
    (choices : Std.HashMap Nat Nat) (seeded : Bool) (closed : Std.HashSet Nat) (st : Closure) :
    Computation (ForInStep Closure) := do
  if st.2.1 ≥ (← get).support.queue.size then return .done (st.1, st.2.1, st.2.2)
  let monomial := (← get).support.queue[st.2.1]!
  if seeded && closed.contains monomial then return .yield (st.1, st.2.1 + 1, st.2.2)
  match ← index.choose context limits basis choices monomial (st.1.hint monomial) (st.1.stamp monomial) with
  | some reducer =>
    let g := basis[reducer]!.polynomial
    let multiplier ← combine limits .quotient monomial (g.monomial 0)
    let (p, nextCache) ←
      (st.1.remember monomial (reducer + 1) index.newest).multiply context limits g multiplier
    let sugar := basis[reducer]!.sugar + (← get).table.degree multiplier
    spend limits p.size
    queueSupport limits p.support
    return .yield (nextCache, st.2.1 + 1, st.2.2.push ⟨reducer, multiplier, p, sugar⟩)
  | _ => return .yield (st.1.remember monomial 0 0, st.2.1 + 1, st.2.2)

/-- The closure loop: at most `limits.monomials` iterations of `step`. The
compiled code runs `closeFast`, which performs admitted iterations natively. -/
def close (context : Context) (limits : Limits) (index : ReducerIndex) (basis : Array BasisElement)
    (choices : Std.HashMap Nat Nat) (seeded : Bool) (closed : Std.HashSet Nat) (st : Closure) :
    Computation Closure :=
  forIn [:limits.monomials] st fun _ st => step context limits index basis choices seeded closed st

/-- Values that the native closure reads as unboxed machine words. -/
@[inline] private def small (n : Nat) : Bool := n < USize.size / 2

/-- Whether the native closure performs the next iteration of `step` at `st`.
It is decided before the iteration changes any state, and admits only
iterations that end in `.yield` without exhausting any allowance, widening the
exponents or reaching an unsupported lookup: the monomial order is graded, so
every product exponent is bounded by the degree of the queried monomial, and
the work and byte allowances cover the worst case of the quotient, the cached
product, two index rebuilds and the support bitmap. -/
def admits (context : Context) (limits : Limits) (index : ReducerIndex) (basis : Array BasisElement)
    (choices : Std.HashMap Nat Nat) (seeded : Bool) (closed : Std.HashSet Nat) (st : Closure)
    (ws : Workspace) : Bool := Id.run do
  let table := ws.table
  let cursor := st.2.1
  let work := ws.statistics.work
  let allocated := ws.statistics.allocatedBytes
  if !limits.nativeMonomials || !(context.order == .grevlex || context.order == .grlex) then return false
  if !(small limits.work && small limits.packedBytes && small limits.monomials &&
      small context.variables && small cursor && small work && small allocated &&
      small table.arity && small table.count && small table.hashBits && small table.work) then return false
  if cursor ≥ ws.support.queue.size then return false
  let m := ws.support.queue[cursor]!
  if !small m then return false
  if seeded && closed.contains m then return true
  if table.count > 4294967295 || m ≥ table.count || table.arity != context.variables then return false
  let mut w := work
  let mut reducer : Option Nat := none
  let mut search := true
  if !choices.isEmpty then
    if let some r := choices[m]? then
      if !small (r + 1) then return false
      if work > limits.work || context.variables + 1 > limits.work - work then return false
      w := work + context.variables + 1
      if r < basis.size && basis[r]!.polynomial.size != 0 &&
          table.divides (basis[r]!.polynomial.monomial 0) m then
        reducer := some r
        search := false
  if search then
    let some view := index.packed | return false
    let (key, priority, charge) := index.seed context table m (st.1.hint m)
    if w > limits.work || charge > limits.work - w then return false
    w := w + charge
    let result := Native.Trie.lookupFrom view table.width.bytes.toUInt8 table.count.toUInt64 m.toUInt64
      table.exponents table.metadata (min (limits.work - w) 32768).toUInt64 key priority
      (if key == 0 then 0 else (st.1.stamp m).toUInt64)
    if result.status != 1 then return false
    w := w + result.work
    reducer := result.reducer
  let some r := reducer | return true
  if r ≥ basis.size then return false
  let g := basis[r]!.polynomial
  let terms := g.support.size / 4
  if terms == 0 || g.support.size % 4 != 0 then return false
  let degree := table.degree m
  if (table.width == .u8 && degree > 255) || (table.width == .u16 && degree > 65535) then return false
  if table.count + terms + 1 ≥ limits.monomials then return false
  if min MonomialTable.productTerms (MonomialTable.productQuantum / (3 * table.arity + 4)) ≤ 1 then
    return false
  let capacity := table.index.capacity
  let per := (table.count + terms + 2) * (table.arity + 1) + 4096
  let bits := (table.count + terms + 1 + 7) / 8
  let needWork := (terms + 2) * per + 1 + g.support.size + g.coefficients.size + terms + bits +
    4 * capacity + 28 * (table.count + terms + 1)
  if w > limits.work || needWork > limits.work - w then return false
  let bytes := table.bytes
  let needBytes := g.support.size + 8 + bits + (terms + 1) * (table.arity * table.width.bytes + 28) +
    table.arity * 4 + 28 + 64 + 24 * capacity + 96 * (table.count + terms + 1)
  if allocated + bytes > limits.packedBytes || needBytes > limits.packedBytes - allocated - bytes then
    return false
  return true

@[export lean_hex_groebner_closed_contains]
private def closedContains (closed : Std.HashSet Nat) (m : Nat) : UInt8 :=
  if closed.contains m then 1 else 0

@[export lean_hex_groebner_choices_empty]
private def choicesEmpty (choices : Std.HashMap Nat Nat) : UInt8 :=
  if choices.isEmpty then 1 else 0

@[export lean_hex_groebner_choice_find]
private def choiceFind (choices : Std.HashMap Nat Nat) (m : Nat) : Nat :=
  match choices[m]? with
  | some r => r + 1
  | none => 0

@[export lean_hex_groebner_combine_reference]
private def combineReferenceExport (table : MonomialTable) (a b maxCount maxBytes maxWork : Nat) :
    InternResult :=
  table.combineReference .quotient a b maxCount maxBytes maxWork true

@[export lean_hex_groebner_products_reference]
private def productsReferenceExport (table : MonomialTable) (support : ByteArray)
    (monomial start count maxCount maxBytes maxWork : Nat) : ProductResult :=
  table.productsReference support monomial start count maxCount maxBytes maxWork true

/-- The outcome of a native closure attempt: the number of completed
iterations, and the closure and workspace after them. -/
structure Attempt where
  steps : Nat
  closure : Closure
  workspace : Workspace

/-- Admitted iterations of `step`, at most `fuel`, stopping at the first
iteration that is not admitted or does not yield. -/
def attemptPortable (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (choices : Std.HashMap Nat Nat) (seeded : Bool)
    (closed : Std.HashSet Nat) (fuel : Nat) (st : Closure) (ws : Workspace) : Attempt :=
  go fuel 0 st ws
where
  go : Nat → Nat → Closure → Workspace → Attempt
  | 0, k, st, ws => ⟨k, st, ws⟩
  | n + 1, k, st, ws =>
    if admits context limits index basis choices seeded closed st ws then
      match (step context limits index basis choices seeded closed st).run ws with
      | (.ok (.yield next), ws') => go n (k + 1) next ws'
      | _ => ⟨k, st, ws⟩
    else ⟨k, st, ws⟩

/-- Native closure iterations (`lean_hex_groebner_close_attempt`), exactly
`attemptPortable`. Native conformance checks the C provider. -/
@[extern "lean_hex_groebner_close_attempt"]
def attempt (context : @& Context) (limits : @& Limits) (index : @& ReducerIndex)
    (basis : @& Array BasisElement) (choices : @& Std.HashMap Nat Nat) (seeded : Bool)
    (closed : @& Std.HashSet Nat) (fuel : @& Nat) (st : Closure) (ws : Workspace) : Attempt :=
  attemptPortable context limits index basis choices seeded closed fuel st ws


end SymbolicMatrix

end Hex.Groebner
