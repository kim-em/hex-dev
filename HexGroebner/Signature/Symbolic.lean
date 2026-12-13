/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Signature.Pairs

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
  /-- A selected row whose leading monomial no element of smaller ratio than its
  rewriter divides; see `F4.classify` for the 1-singular rule. -/
  singular : Bool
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
listed in that priority order with their leading monomials as u32 identifiers
(`Native.Signature.reducers`). -/
structure Reducers where
  elements : Array Nat
  leads : ByteArray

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
  allocate limits (4 * elements.size)
  let leads := elements.foldl (fun b k => Native.Signature.push32 b (state.leadingAt k)) {}
  return ⟨elements, leads⟩

/-- For each monomial of `queries` (u32 identifiers), the first element in
priority order whose leading monomial divides it. -/
def findAll (context : Context) (limits : Limits) (reducers : Reducers) (queries : ByteArray) :
    Computation (Array (Option Nat)) := do
  let table := (← get).table
  let w := table.width.bytes.toUInt8
  let arity := context.variables
  let result := if limits.nativeRows && 0 < arity && arity ≤ Native.Signature.maxArity then
      Native.Signature.reducers w arity table.exponents reducers.leads queries
    else Native.Signature.reducersCore w arity table.exponents reducers.leads queries
  let some (found, work) := result | throw (.matrix .dimensions)
  spend limits work
  return (Array.range (queries.size / 4)).map fun j =>
    let k := (Packed.read .u32 found j).toNat
    if k == 0 then none else some reducers.elements[k - 1]!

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
  let mut result : Option Nat := none
  for k in members do
    let sc := state.labels.schreyerAt k
    if !table.divides sc s.schreyer then continue
    match result with
    | none => result := some k
    | some old =>
      let ro := state.rank[old]!
      let rk := state.rank[k]!
      if rk > ro || (rk == ro && table.compare context.order sc (state.labels.schreyerAt old) == .gt) then
        result := some k
  let some k := result | throw (.matrix .dimensions)
  return k

/-- The interned product `q·sc`, or `none` when an exponent or the degree of the
product exceeds the arena's representation; callers then compare its exponent
values, so a reducer row dropped by its signature never needs a representable
signature. -/
private def product? (limits : Limits) (q sc : Nat) : Computation (Option Nat) :=
  tryCatch (some <$> combine limits .product q sc) fun
    | .representation .exponent | .representation .degree => pure none
    | e => throw e

private def multiple (context : Context) (limits : Limits) (state : State) (cache : ReducerCache)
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

Inert rounds. When every selected row meets condition (i) of the 1-singular
rule (see `F4.classify`), their leading monomials are distinct, and the reducer
row of each selected leading monomial `L` has the signature of the selected row
at `L` or one not below the largest selected signature, the round has no rows:
its signatures are consumed by the 1-singular rule. The matrix would leave every
row's leading monomial in place. A reducer row of `L`, a multiple of the
element `d` of least ratio dividing `L`, has signature `L·ratio(d)`, at least
the selected signature `L·ratio(g)` at `L` by (i); it is dropped, or is a
duplicate skipped behind the selected row, so no reducer row installs a pivot
at a selected leading monomial. The other reducer rows have distinct leading
monomials, so each is installed unreduced, and no row of smaller signature has
a pivot at a selected row's leading monomial `L`, so condition (ii) holds. The
round would yield no element and no syzygy signature; skipping it changes only
counters and the reducer cache.

Each reducer row's signature is interned before the bound test, so a dropped
row's quotient and signature count against the monomial and byte allowances.
A signature whose exponents or degree the arena cannot represent is compared
by its exponent values instead (`product?`). -/
def prepare (context : Context) (limits : Limits) (state : State) (cache : ReducerCache)
    (selected : Array Sig) : Computation Round := do
  let reducers ← Reducers.build context limits state
  let mut cache := cache
  let mut rows : Array Row := #[]
  -- While every selected row is singular: the signature of the reducer row of
  -- each selected leading monomial, and the leading monomials seen.
  let mut inert := true
  let mut leadSigs : Array Sig := #[]
  let mut leads : Std.HashSet Nat := {}
  for s in selected do
    let k ← rewriter context limits state s
    let q ← combine limits .quotient s.schreyer (state.labels.schreyerAt k)
    let (p, next) ← multiple context limits state cache k q
    cache := next
    let lead := p.monomial 0
    let some d ← reducers.find context limits lead | throw (.matrix .dimensions)
    let singular := state.rank[d]! ≥ state.rank[k]!
    rows := rows.push ⟨s, p, true, singular, k, q, false⟩
    if inert then
      if !singular || leads.contains lead then
        inert := false
      else
        spend limits (2 * (context.variables + 1))
        let t ← combine limits .quotient lead (state.leadingAt d)
        match ← product? limits t (state.labels.schreyerAt d) with
        | some sc =>
          leadSigs := leadSigs.push ⟨state.labels.indexAt d, sc⟩
          leads := leads.insert lead
        | none => inert := false
  let some largest := rows.back?.map (·.sig) | return ⟨#[], #[], cache⟩
  -- Inert round: no row, see `prepare`.
  if inert then
    let table := (← get).table
    spend limits (2 * rows.size * (context.variables + 1))
    if (rows.zip leadSigs).all fun (r, t) =>
        compareSig table context.order t largest != .lt ||
          compareSig table context.order t r.sig == .eq then
      return ⟨#[], #[], cache⟩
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
    let stop := min queue.size (cursor + (limits.monomials - visited))
    let wave := queue.extract cursor stop
    visited := visited + wave.size
    cursor := stop
    let found ← reducers.findAll context limits (wave.foldl Native.Signature.push32 {})
    for j in [:wave.size] do
      let monomial := wave[j]!
      let some d := found[j]! | continue
      let lead := state.leadingAt d
      -- The reducer's signature `monomial / lead · sig(d)`, interned natively.
      let q ← combine limits .quotient monomial lead
      let sc? ← product? limits q (state.labels.schreyerAt d)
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
      rows := rows.push ⟨⟨state.labels.indexAt d, sc⟩, p, false, false, d, q, false⟩
      spend limits p.size
      queueSupport limits p.support
  if cursor < (← get).support.queue.size then throw (.exhausted .monomials)
  let columns ← sortSupport context limits
  spend limits (rows.size * (rows.size.log2 + 1) * (context.variables + 1))
  let table := (← get).table
  let order := (Array.range rows.size).toList.mergeSort fun a b =>
    compareSig table context.order rows[a]!.sig rows[b]!.sig != .gt
  let mut sorted : Array Row := #[]
  for i in order do
    let r := rows[i]!
    if let some prev := sorted.back? then
      if compareSig table context.order prev.sig r.sig == .eq then
        modify fun s => { s with statistics.signature.duplicates :=
          s.statistics.signature.duplicates + 1 }
        sorted := sorted.push { r with duplicate := true }
        continue
    sorted := sorted.push r
  return ⟨columns, sorted, cache⟩

end Signature
end Hex.Groebner
