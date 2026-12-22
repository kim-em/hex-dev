/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Signature.Pairs
public import HexGroebner.NativeRewrite

public section

/-! Rewriting and signature symbolic preprocessing for one signature-F4 round.

The rows of a round are the selected signature rows, one per selected
signature, and symbolic reducer rows. Every row is a monomial multiple of a
labelled basis element and carries the multiplied signature. Lookups scan the
labelled basis in Lean; native ratio-priority lookups are a later slice. -/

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

/-- Rows sorted by increasing signature, repeats of a signature marked
`duplicate`, and the decreasing monomial columns of their supports. -/
structure Round where
  columns : Array Nat
  rows : Array Row
  cache : ReducerCache

/-- Reducer lookup for one immutable labelled basis: one element per leading
monomial, the one of least ratio, then fewer terms, then the earlier element,
listed in that priority order with their leading monomials as u32 identifiers,
and those leading monomials converted once into the lead table that every
lookup of the round scans (`Native.Signature.reducersOn`). -/
structure Reducers where
  elements : Array Nat
  leads : ByteArray
  table : Native.Signature.LeadTable

namespace Reducers

private def before (state : State) (a b : Nat) : Bool :=
  let ra := state.rank[a]!
  let rb := state.rank[b]!
  ra < rb || (ra == rb && (state.basis[a]!.polynomial.size < state.basis[b]!.polynomial.size ||
    (state.basis[a]!.polynomial.size == state.basis[b]!.polynomial.size && a < b)))

def build (context : Context) (limits : Limits) (state : State) : Computation Reducers := do
  let n := state.basis.size
  spend limits (n * ((n + 1).log2 + 2) + n * (context.variables + 1))
  let mut best : Std.HashMap Nat Nat := {}
  for k in [:n] do
    let lead := state.leadingAt k
    match best[lead]? with
    | none => best := best.insert lead k
    | some old => if before state k old then best := best.insert lead k
  let elements := (best.toArray.map (·.2)).qsort (before state)
  -- The lead table holds at most `2^24` leads (`leadTableCore`): a
  -- representation limit of the labelled phase, as for arena identifiers.
  if elements.size > 16777216 then throw (.representation .index)
  allocate limits (4 * elements.size)
  let leads := elements.foldl (fun b k => Native.Signature.push32 b (state.leadingAt k)) {}
  let monomials := (← get).table
  let w := monomials.width.bytes.toUInt8
  let arity := context.variables
  let built := if limits.nativeRows && 0 < arity && arity ≤ Native.Signature.maxArity then
      Native.Signature.leadTable w arity monomials.exponents leads
    else Native.Signature.leadTableCore w arity monomials.exponents leads
  let some table := built | throw (.matrix .dimensions)
  return ⟨elements, leads, table⟩

/-- For each monomial of `queries` (u32 identifiers), one plus the position in
priority order of the first element whose leading monomial divides it, or `0`,
as packed u32 words. -/
def findPacked (context : Context) (limits : Limits) (reducers : Reducers) (queries : ByteArray) :
    Computation ByteArray := do
  let table := (← get).table
  let w := table.width.bytes.toUInt8
  let arity := context.variables
  let result := if limits.nativeRows && 0 < arity && arity ≤ Native.Signature.maxArity then
      Native.Signature.reducersOn w arity table.exponents reducers.table reducers.leads queries
    else Native.Signature.reducersOnCore w arity table.exponents reducers.table reducers.leads queries
  let some (found, work) := result | throw (.matrix .dimensions)
  spend limits work
  return found

/-- The element that entry `j` of a `findPacked` result names, or `none`. -/
@[inline] def entry (reducers : Reducers) (found : ByteArray) (j : Nat) : Option Nat :=
  let k := (Packed.read .u32 found j).toNat
  if k == 0 then none else some reducers.elements[k - 1]!

/-- For each monomial of `queries` (u32 identifiers), the first element in
priority order whose leading monomial divides it. -/
def findAll (context : Context) (limits : Limits) (reducers : Reducers) (queries : ByteArray) :
    Computation (Array (Option Nat)) := do
  let found ← reducers.findPacked context limits queries
  return (Array.range (queries.size / 4)).map (reducers.entry found)

/-- The first element in priority order whose leading monomial divides `monomial`. -/
def find (context : Context) (limits : Limits) (reducers : Reducers) (monomial : Nat) :
    Computation (Option Nat) := do
  return (← reducers.findAll context limits (Native.Signature.push32 {} monomial))[0]!

end Reducers

/-- Rewrite criterion: the row of signature `s` is `a·g` for the element `(u, g)`
of largest ratio with `sig(u)` dividing `s`; among equal ratios the larger
`sig(u)`, then the earlier element. -/
def rewriter (context : Context) (limits : Limits) (state : State) (s : Sig) : Computation Nat := do
  let table := (← get).table
  let some members := state.members[s.index]? | throw (.matrix .dimensions)
  spend limits (members.size * (context.variables + 1) + 1)
  let some k := Native.Rewrite.scan table context.order members state.labels.schreyer state.rank
      s.schreyer | throw (.matrix .dimensions)
  return k

/-- The interned product `q·sc`, or `none` when an exponent or the degree of the
product exceeds the arena's representation; callers then compare its exponent
values, so a reducer row dropped by its signature never needs a representable
signature. -/
@[inline] private def product? (limits : Limits) (q sc : Nat) : Computation (Option Nat) :=
  tryCatch (some <$> combine limits .product q sc) fun
    | .representation .exponent | .representation .degree => pure none
    | e => throw e

/-- `product?` after a refused native attempt, from the table it returned. -/
private def productRefused (limits : Limits) (q sc : Nat) (table : MonomialTable) :
    Computation (Option Nat) :=
  tryCatch (some <$> combineRefused limits .product q sc table) fun
    | .representation .exponent | .representation .degree => pure none
    | e => throw e

/-- `combine limits .quotient monomial lead`, then `product? limits q schreyer`.
When both native attempts are accepted, the workspace is updated once and
neither result is boxed (`candidate_eq`). -/
@[inline] private def candidate (limits : Limits) (monomial lead schreyer : Nat) :
    Computation (Nat × Option Nat) :=
  if !limits.nativeMonomials then do
    let q ← combine limits .quotient monomial lead
    return (q, ← product? limits q schreyer)
  else
  ExceptT.mk fun state =>
    let statistics := state.statistics
    let bytes := limits.packedBytes - statistics.allocatedBytes
    let first := MonomialTable.hit { state.table with work := statistics.work } .quotient monomial lead
        limits.monomials bytes limits.work true
    if first.code == 0 then
      (do
        let q ← combineRefused limits .quotient monomial lead first.table
        return (q, ← product? limits q schreyer)).run.run
        { state with table := first.table, statistics := { statistics with work := first.table.work } }
    else
      let q := first.code - 1
      match first.next .product schreyer limits.monomials bytes limits.work true with
      | ⟨second, found⟩ =>
        if found == 0 then
          ((q, ·) <$> productRefused limits q schreyer second).run.run
            { state with table := second, statistics := { statistics with work := second.work } }
        else
          (.ok (q, some (found - 1)),
            { state with table := second, statistics := { statistics with work := second.work } })

@[inline] private def multiple (context : Context) (limits : Limits) (state : State) (cache : ReducerCache)
    (source multiplier : Nat) : Computation (Polynomial × ReducerCache) :=
  cache.multiply context limits state.basis[source]!.polynomial multiplier

/-- Build the rows of one round from distinct, increasing selected signatures
that pass the syzygy criterion. Symbolic preprocessing adds, for each support
monomial, at most one reducer row: the multiple of the element of least ratio
whose leading monomial divides it (ties to fewer terms, then the earlier
element). A reducer row whose signature is not below the largest selected
signature is not added. Such a dropped row could only reduce rows of larger
signature, and no selected row has a larger signature, so every selected row
keeps every reduction of smaller signature it admits from the old basis.
Rows are then sorted by signature, with selected rows before reducer rows of the
same signature and reducer rows in closure order. A later row repeating a
signature is a reducer row marked `duplicate`: it still enters the matrix, so a
free leading column is installed as a pivot exactly as for any reducer, but it
yields neither an element nor a syzygy signature. Its pivot, of signature at
most its label, reduces only rows of larger signature. A duplicate whose
leading column already has a pivot is skipped, not reduced: its column is
served, and as SPEC step 4 admits one row per signature, the earlier row of its
signature stands for it.

1-singular rule (SPEC step 3, msolve's `sg_round`). Before preprocessing, a
selected signature `s` with rewriter `(u, g)` and `L = a·lm(g)` is consumed
without a row when no element of strictly smaller ratio than `g` has a leading
monomial dividing `L`: the first element in reducer priority order dividing `L`,
which has the least ratio among the divisors, has a ratio at least `g`'s. The
test reads the basis at the start of the round, as msolve's does; the cover
argument of SPEC step 3 justifies it. `L` is interned for the lookup, as the
leading monomial of the row would be. The largest selected signature, which
bounds the reducer rows, is that of the last row kept. A round whose selected
signatures are all consumed has no rows and builds no matrix.

Each reducer row's signature is interned before the bound test, so a dropped
row's quotient and signature count against the monomial and byte allowances.
A signature whose exponents or degree the arena cannot represent is compared
by its exponent values instead (`product?`). -/
def prepare (context : Context) (limits : Limits) (state : State) (cache : ReducerCache)
    (selected : Array Sig) : Computation Round := do
  let reducers ← Reducers.build context limits state
  let mut cache := cache
  let mut rows : Array Row := #[]
  for s in selected do
    let k ← rewriter context limits state s
    let q ← combine limits .quotient s.schreyer (state.labels.schreyerAt k)
    let lead ← combine limits .product q (state.leadingAt k)
    let some d ← reducers.find context limits lead | throw (.matrix .dimensions)
    if state.rank[d]! ≥ state.rank[k]! then
      modify fun s => { s with statistics.signature.singular :=
        s.statistics.signature.singular + 1 }
      continue
    let (p, next) ← multiple context limits state cache k q
    cache := next
    rows := rows.push ⟨s, p, true, k, q, false⟩
  let some largest := rows.back?.map (·.sig) | return ⟨#[], #[], cache⟩
  resetSupport limits
  for r in rows do
    spend limits r.polynomial.size
    queueSupport limits r.polynomial.support
  -- Monomials are looked up in waves: the reducer of a monomial does not
  -- depend on the order of lookup, and rows are built in queue order.
  let mut cursor := 0
  let mut visited := 0
  for _ in [:limits.monomials + 1] do
    let queue := (← get).support.queue
    if cursor ≥ queue.size || visited ≥ limits.monomials then break
    -- A wave holds at most `2^24` queries, the lookup's frame bound
    -- (`reducersOnCore`).
    let stop := min queue.size (cursor + min 16777216 (limits.monomials - visited))
    let wave := queue.extract cursor stop
    visited := visited + wave.size
    cursor := stop
    let found ← reducers.findPacked context limits (wave.foldl Native.Signature.push32 {})
    for j in [:wave.size] do
      let monomial := wave[j]!
      let some d := reducers.entry found j | continue
      let lead := state.leadingAt d
      -- The reducer's signature `monomial / lead · sig(d)`, interned natively.
      let (q, sc?) ← candidate limits monomial lead (state.labels.schreyerAt d)
      spend limits (2 * (context.variables + 1))
      let table := (← get).table
      let order := match sc? with
        | some sc => compareSig table context.order ⟨state.labels.indexAt d, sc⟩ largest
        | none => compareSigValues table context.order (state.labels.indexAt d)
            (values table #[q, state.labels.schreyerAt d] #[]) largest
      if order != .lt then
        modify fun s => { s with statistics.signature.droppedReducers :=
          s.statistics.signature.droppedReducers + 1 }
        continue
      -- A kept row needs its signature; recomputing raises the product's error.
      let sc ← match sc? with
        | some sc => pure sc
        | none => combine limits .product q (state.labels.schreyerAt d)
      let (p, next) ← multiple context limits state cache d q
      cache := next
      rows := rows.push ⟨⟨state.labels.indexAt d, sc⟩, p, false, d, q, false⟩
      spend limits p.size
      queueSupport limits p.support
  if cursor < (← get).support.queue.size then throw (.exhausted .monomials)
  let columns ← sortSupport context limits
  spend limits (rows.size * (rows.size.log2 + 1) * (context.variables + 1))
  let table := (← get).table
  let order := Native.Vectors.sortPositions table context.order (rows.map (·.sig))
  let mut sorted : Array Row := #[]
  for i in order do
    let r := rows[i]!
    if let some prev := sorted.back? then
      -- The arena interns each monomial once, so equal signatures are equal
      -- identifiers and need no exponent comparison.
      if prev.sig.index == r.sig.index && prev.sig.schreyer == r.sig.schreyer then
        modify fun s => { s with statistics.signature.duplicates :=
          s.statistics.signature.duplicates + 1 }
        sorted := sorted.push { r with duplicate := true }
        continue
    sorted := sorted.push r
  return ⟨columns, sorted, cache⟩

end Signature
end Hex.Groebner
