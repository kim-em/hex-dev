/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Signature.Pairs
public import HexGroebner.NativeRewrite
public import HexGroebner.NativeReducerRows
import all HexGroebner.NativeReducerRows

public section

/-! Rewriting and signature symbolic preprocessing for one signature-F4 round.

The rows of a round are the selected signature rows, one per selected
signature, and symbolic reducer rows. Every row is a monomial multiple of a
labelled basis element and carries the multiplied signature. Lookups scan the
labelled basis in Lean; native ratio-priority lookups are a later slice. -/

namespace Hex.Groebner
namespace Signature
open Computation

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

/-- One iteration of `addReducers`'s loop at position `j` of the wave. -/
def reducerStep (context : Context) (limits : Limits) (state : State) (reducers : Reducers)
    (largest : Sig) (wave : Array Nat) (found : ByteArray) (j : Nat)
    (st : Rows) : Computation Rows := do
  let (cache, rows) := st
  let monomial := wave[j]!
  let some d := reducers.entry found j | return (cache, rows)
  let lead := state.leadingAt d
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
    return (cache, rows)
  let sc ← match sc? with
    | some sc => pure sc
    | none => combine limits .product q (state.labels.schreyerAt d)
  let (p, next) ← multiple context limits state cache d q
  let rows := rows.push ⟨⟨state.labels.indexAt d, sc⟩, p, false, d, q, false⟩
  spend limits p.size
  queueSupport limits p.support
  return (next, rows)

/-- Symbolic preprocessing over one wave of queued monomials: each monomial
with a reducer (`found`) whose multiplied signature is below `largest` adds
that reducer row, and its support is queued. Compiled as `addReducersFast`. -/
def addReducers (context : Context) (limits : Limits) (state : State) (reducers : Reducers)
    (largest : Sig) (wave : Array Nat) (found : ByteArray) (rows : Array Row)
    (cache : ReducerCache) : Computation (ReducerCache × Array Row) := do
  let mut cache := cache
  let mut rows := rows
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
  return (cache, rows)

/-- Run `attempt` on the current workspace. -/
@[inline] private def attemptRun (context : Context) (limits : Limits) (state : State)
    (reducers : Reducers) (largest : Sig) (wave : Array Nat) (found : ByteArray) (fuel j : Nat)
    (st : Rows) : Computation (Nat × Rows) :=
  ExceptT.mk fun ws =>
    let r := attempt context limits state.basis state.labels.index state.labels.schreyer
      reducers.elements largest wave found (reducerStep context limits state reducers largest wave found)
      fuel j st ws
    (.ok (r.next, r.rows), r.workspace)

/-- `addReducers` with native attempts: each round runs the admitted iterations
natively, then one ordinary `reducerStep` when none was admitted. -/
def addReducersFast (context : Context) (limits : Limits) (state : State) (reducers : Reducers)
    (largest : Sig) (wave : Array Nat) (found : ByteArray) (rows : Array Row)
    (cache : ReducerCache) : Computation Rows :=
  loop wave.size 0 (cache, rows)
where
  loop : Nat → Nat → Rows → Computation Rows
  | 0, _, st => pure st
  | fuel + 1, j, st => do
    let (next, st) ← attemptRun context limits state reducers largest wave found (fuel + 1) j st
    if h : next ≤ j then
      let st ← reducerStep context limits state reducers largest wave found j st
      loop fuel (j + 1) st
    else loop (fuel + 1 - (next - j)) next st
  termination_by fuel => fuel
  decreasing_by all_goals omega

/-- At most `n` iterations of `f` from position `j`. -/
private def iterateRows (f : Nat → Rows → Computation Rows) : Nat → Nat → Rows → Computation Rows
  | 0, _, st => pure st
  | n + 1, j, st => do iterateRows f n (j + 1) (← f j st)

private theorem forIn_rows (f : Nat → Rows → Computation Rows)
    (g : Nat → Rows → Computation (ForInStep Rows))
    (hg : ∀ j st, g j st = f j st >>= fun st => pure (.yield st)) :
    ∀ (n s : Nat) (st : Rows), forIn (List.range' s n) st g = iterateRows f n s st
  | 0, _, _ => rfl
  | n + 1, s, st => by
    rw [List.range'_succ, List.forIn_cons, hg, iterateRows, bind_assoc]
    congr 1; funext x
    rw [pure_bind]
    exact forIn_rows f g hg n (s + 1) x

private theorem addReducers_iterate (context : Context) (limits : Limits) (state : State) (reducers : Reducers)
    (largest : Sig) (wave : Array Nat) (found : ByteArray) (rows : Array Row)
    (cache : ReducerCache) : addReducers context limits state reducers largest wave found rows cache =
      iterateRows (reducerStep context limits state reducers largest wave found) wave.size 0 (cache, rows) := by
  unfold addReducers
  simp only []
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have : ([:wave.size] : Std.Legacy.Range).size = wave.size := by simp [Std.Legacy.Range.size]
  rw [this, forIn_rows (reducerStep context limits state reducers largest wave found)]
  · simp
  · intro j st
    obtain ⟨c, r⟩ := st
    simp only [reducerStep]
    split
    · simp only [bind_assoc]
      congr 1; funext x; obtain ⟨q, sc?⟩ := x
      congr 1; funext u
      congr 1; funext t
      cases sc? <;> dsimp only <;> split <;> simp [map_bind, Functor.map_map]
    · simp

private theorem run_ext {α : Type} {x y : Computation α} (h : ∀ ws, x.run ws = y.run ws) : x = y :=
  funext h

private theorem run_bind' {α β : Type} (x : Computation α) (k : α → Computation β) (ws : Workspace) :
    (x >>= k).run ws = match x.run ws with
      | (.ok a, s) => (k a).run s
      | (.error e, s) => (.error e, s) := by
  show StateT.run (ExceptT.run (x >>= k)) ws = _
  rw [ExceptT.run_bind, StateT.run_bind]
  show _ = match StateT.run (ExceptT.run x) ws with
    | (.ok a, s) => (k a).run s
    | (.error e, s) => (.error e, s)
  cases StateT.run (ExceptT.run x) ws with
  | mk r s => cases r <;> rfl

private theorem iterate_succ (f : Nat → Rows → Computation Rows) (n j : Nat) (st : Rows)
    (ws : Workspace) :
    (iterateRows f (n + 1) j st).run ws = match (f j st).run ws with
      | (.ok b, ws') => (iterateRows f n (j + 1) b).run ws'
      | (.error e, ws') => (.error e, ws') := by
  show (f j st >>= fun b => iterateRows f n (j + 1) b).run ws = _
  rw [run_bind']
  cases (f j st).run ws with
  | mk r s => cases r <;> rfl

private theorem go_spec (context : Context) (limits : Limits) (basis : Array BasisElement)
    (index schreyer : ByteArray) (elements : Array Nat) (largest : Sig) (wave : Array Nat)
    (found : ByteArray) (f : Nat → Rows → Computation Rows) :
    ∀ (n j : Nat) (st : Rows) (ws : Workspace),
      let r := attemptPortable.go context limits basis index schreyer elements largest wave found f n j st ws
      j ≤ r.next ∧ r.next ≤ j + n ∧ (r.next = j → r.rows = st ∧ r.workspace = ws) ∧
      ∀ m, (iterateRows f (r.next - j + m) j st).run ws = (iterateRows f m r.next r.rows).run r.workspace
  | 0, j, st, ws => by simp [attemptPortable.go]
  | n + 1, j, st, ws => by
    simp only [attemptPortable.go]
    split
    · split
      · rename_i next ws' h
        have ih := go_spec context limits basis index schreyer elements largest wave found f n (j + 1) next ws'
        generalize attemptPortable.go context limits basis index schreyer elements largest wave found f n (j + 1) next ws' = r at ih ⊢
        obtain ⟨h1, h2, _, h4⟩ := ih
        refine ⟨by omega, by omega, fun e => by omega, fun m => ?_⟩
        have e : r.next - j + m = (r.next - (j + 1) + m) + 1 := by omega
        rw [e, iterate_succ, h]
        exact h4 m
      · simp
    · simp

private theorem loop_eq (context : Context) (limits : Limits) (state : State) (reducers : Reducers)
    (largest : Sig) (wave : Array Nat) (found : ByteArray) (rows : Array Row) (cache : ReducerCache) :
    ∀ (n j : Nat) (st : Rows),
      addReducersFast.loop context limits state reducers largest wave found n j st =
        iterateRows (reducerStep context limits state reducers largest wave found) n j st
  | 0, _, _ => by rw [addReducersFast.loop]; rfl
  | n + 1, j, st => by
    apply run_ext
    intro ws
    obtain ⟨h1, h2, h3, h4⟩ := go_spec context limits state.basis state.labels.index state.labels.schreyer
      reducers.elements largest wave found (reducerStep context limits state reducers largest wave found)
      (n + 1) j st ws
    rw [addReducersFast.loop, run_bind']
    have ha : attempt context limits state.basis state.labels.index state.labels.schreyer
        reducers.elements largest wave found (reducerStep context limits state reducers largest wave found)
        (n + 1) j st ws =
        attemptPortable.go context limits state.basis state.labels.index state.labels.schreyer
          reducers.elements largest wave found (reducerStep context limits state reducers largest wave found)
          (n + 1) j st ws := rfl
    simp only [attemptRun, ExceptT.run_mk]
    rw [ha]
    generalize attemptPortable.go context limits state.basis state.labels.index state.labels.schreyer
      reducers.elements largest wave found (reducerStep context limits state reducers largest wave found)
      (n + 1) j st ws = r at h1 h2 h3 h4 ⊢
    by_cases h : r.next ≤ j
    · simp only [h, ↓reduceDIte]
      obtain ⟨hc, hw⟩ := h3 (by omega)
      have hj : r.next = j := by omega
      rw [hc, hw, iterate_succ, run_bind']
      cases (reducerStep context limits state reducers largest wave found j st).run ws with
      | mk r s' => cases r with
        | ok b =>
          exact congrArg (fun x : Computation Rows => x.run s')
            (loop_eq context limits state reducers largest wave found rows cache n (j + 1) b)
        | error => rfl
    · simp only [h, ↓reduceDIte]
      have e : r.next - j + (n + 1 - (r.next - j)) = n + 1 := by omega
      rw [loop_eq context limits state reducers largest wave found rows cache _ _ _, ← h4, e]
  termination_by n => n
  decreasing_by all_goals omega

/-- The compiled reducer loop performs admitted iterations natively. -/
@[csimp] theorem addReducers_eq_addReducersFast : @addReducers = @addReducersFast := by
  funext context limits state reducers largest wave found rows cache
  rw [addReducers_iterate]
  exact (loop_eq context limits state reducers largest wave found rows cache _ _ _).symm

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
    let (cache', rows') ← addReducers context limits state reducers largest wave found rows cache
    cache := cache'
    rows := rows'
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
