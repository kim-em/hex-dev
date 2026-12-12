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
labelled basis element and carries the multiplied signature. Reducer lookups
scan the ratio-priority list natively (`Native.Signature.find`). -/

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
  /-- The 1-singular selected signatures above every other selected signature,
  set aside without a row, with the leading monomial of their rewritten
  multiple; see `F4.settle`. -/
  singular : Array (Sig × Nat) := #[]

/-- Reducer lookup for one immutable labelled basis: one element per leading
monomial, the one of least ratio, then fewer terms, then the earlier element,
listed in that priority order with their leading monomials as packed `UInt32`
words and the divisor masks of those monomials as packed `UInt64` words. -/
structure Reducers where
  elements : Array Nat
  leads : ByteArray
  masks : ByteArray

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
  let table := (← get).table
  allocate limits (12 * elements.size)
  let mut leads := ByteArray.emptyWithCapacity (4 * elements.size)
  let mut masks := ByteArray.emptyWithCapacity (8 * elements.size)
  for k in elements do
    let lead := state.leadingAt k
    let mask := divmaskAt table lead
    leads := Packed.push .u32 leads lead.toUInt64
    masks := Packed.push .u32 (Packed.push .u32 masks (mask &&& 0xffffffff)) (mask >>> 32)
  return ⟨elements, leads, masks⟩

/-- The first element in priority order whose leading monomial divides
`monomial`. The scan is `Native.Signature.find`, whose answer counts the
visited entries and mask hits charged below; when it declines, the same scan
runs in Lean. -/
def find (context : Context) (limits : Limits) (reducers : Reducers) (state : State)
    (monomial : Nat) : Computation (Option Nat) := do
  let table := (← get).table
  if monomial ≤ 4294967295 then
    if let some r := Native.Signature.decode
        (Native.Signature.findNative table reducers.leads reducers.masks monomial.toUInt64) then
      spend limits (context.variables + 1 + r.visited + context.variables * r.hits)
      return if r.found then some reducers.elements[r.visited - 1]! else none
  let mask := divmaskAt table monomial
  let mut work := context.variables + 1
  let mut result := none
  for i in [:reducers.elements.size] do
    work := work + 1
    let m := Packed.read .u32 reducers.masks (2*i) ||| (Packed.read .u32 reducers.masks (2*i+1) <<< 32)
    if m &&& mask == m then
      work := work + context.variables
      let k := reducers.elements[i]!
      if table.divides (state.leadingAt k) monomial then
        result := some k
        break
  spend limits work
  return result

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
that pass the syzygy criterion. A selected row is `singular` when no element of
strictly smaller ratio than its rewriter has a leading monomial dividing its
own. The singular rows above every other selected row are set aside without a
row, as msolve's `sg_round` drops them before preprocessing; `F4.settle`
decides them after the round. Symbolic preprocessing adds, for each support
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
most its label, reduces only rows of larger signature. -/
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
    let some d ← reducers.find context limits state (p.monomial 0) | throw (.matrix .dimensions)
    rows := rows.push ⟨s, p, true, state.rank[d]! ≥ state.rank[k]!, k, q, false⟩
  -- The 1-singular rows above the last other selected row are set aside.
  let cut := rows.size - (rows.reverse.findIdx? (!·.singular)).getD rows.size
  let singular := (rows.extract cut rows.size).map fun r => (r.sig, r.polynomial.monomial 0)
  rows := rows.extract 0 cut
  let some largest := rows.back?.map (·.sig) | return ⟨#[], #[], cache, singular⟩
  resetSupport limits
  for r in rows do
    spend limits r.polynomial.size
    queueSupport limits r.polynomial.support
  let mut cursor := 0
  for _ in [:limits.monomials] do
    if cursor ≥ (← get).support.queue.size then break
    let monomial := (← get).support.queue[cursor]!
    cursor := cursor + 1
    let some d ← reducers.find context limits state monomial | continue
    let table := (← get).table
    let lead := state.leadingAt d
    -- `lead` divides `monomial`, so this is `monomial / lead · sc(d)`.
    let schreyer := lcmShift table lead monomial (state.labels.schreyerAt d)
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
  return ⟨columns, sorted, cache, singular⟩

end Signature
end Hex.Groebner
