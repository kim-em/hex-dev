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
signature stands for it. -/
def prepare (context : Context) (limits : Limits) (state : State) (cache : ReducerCache)
    (selected : Array Sig) : Computation Round := do
  let reducers ← Reducers.build context limits state
  let mut cache := cache
  let mut rows : Array Row := #[]
  for s in selected do
    let k ← rewriter context limits state s
    let q ← combine limits .quotient s.schreyer (state.labels.schreyerAt k)
    let (p, next) ← multiple context limits state cache k q
    cache := next
    let some d ← reducers.find context limits (p.monomial 0) | throw (.matrix .dimensions)
    rows := rows.push ⟨s, p, true, state.rank[d]! ≥ state.rank[k]!, k, q, false⟩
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
    let stop := min queue.size (cursor + (limits.monomials - visited))
    let wave := queue.extract cursor stop
    visited := visited + wave.size
    cursor := stop
    let found ← reducers.findAll context limits (wave.foldl Native.Signature.push32 {})
    for j in [:wave.size] do
      let monomial := wave[j]!
      let some d := found[j]! | continue
      let table := (← get).table
      let lead := state.leadingAt d
      let schreyer := values table #[monomial, state.labels.schreyerAt d] #[lead]
      spend limits (2 * (context.variables + 1))
      if compareSigValues table context.order (state.labels.indexAt d) schreyer largest != .lt then
        modify fun s => { s with statistics.signature.droppedReducers :=
          s.statistics.signature.droppedReducers + 1 }
        continue
      let q ← combine limits .quotient monomial lead
      let sc ← intern limits schreyer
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
