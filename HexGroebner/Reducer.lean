/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Polynomial
public import HexGroebner.NativeTrie
public import HexGroebner.NativeLeads

public section

/-! Divisibility-trie reducer lookup. Edges store an exponent and child index
as two unsigned 32-bit scalars. Lookup explores only exponents bounded by the
queried monomial; leaf choice prefers sparse rows, then higher-degree reducers. -/

namespace Hex.Groebner
open Computation

/-- A basis polynomial together with its propagated sugar degree. -/
structure BasisElement where
  polynomial : Polynomial
  sugar : Nat
  deriving Inhabited

namespace Computation

/-- The positions of `leads` in increasing order of cached leading degree,
ties in increasing position. A proper divisor has smaller degree and an equal
leading identifier at an earlier position comes first, so every element that
dominates another precedes it. -/
def degreeOrder (table : MonomialTable) (leads : Array Nat) : List Nat :=
  (List.range leads.size).mergeSort fun a b =>
    table.degree leads[a]! < table.degree leads[b]! ||
      (table.degree leads[a]! == table.degree leads[b]! && a ≤ b)

/-- Scan the positions `order` against the leading identifiers `kept` retained
so far, charging `charge` per visit: a position is retained, and its flag set,
when no retained identifier divides its own. `kept` only grows; the native scan
of `kept.push leads[p]!` from its last position is exactly that test. Returns
`none` on exhaustion, with the exact charged prefix. -/
def retain (table : MonomialTable) (leads : Array Nat) (charge maxWork : Nat) :
    List Nat → Array Nat → Array Bool → Nat → Option (Array Bool) × Nat
  | [], _, keep, work => (some keep, work)
  | p :: order, kept, keep, work =>
    let kept := kept.push leads[p]!
    match Native.Leads.redundant table kept (kept.size - 1) charge maxWork 0 work with
    | (none, charged) => (none, charged)
    | (some true, charged) => retain table leads charge maxWork order kept.pop keep charged
    | (some false, charged) => retain table leads charge maxWork order kept (keep.set! p true) charged

/-- Retain the first representative of each minimal leading monomial, in basis
order. The polynomial argument is a constant-time projection from a basis
entry. Positions are visited in `degreeOrder`, each against the minimal leading
identifiers found so far, so the scan is proportional to the number of minimal
elements rather than the basis size. Work is kept locally and the exact
successful or exhausted prefix is committed once. -/
@[specialize] def minimal {α : Type} [Inhabited α] (context : Context) (limits : Limits)
    (basis : Array α) (polynomial : α → Polynomial) : Computation (Array α) :=
  ExceptT.mk fun state =>
    let table := state.table
    let charge := context.variables+1
    -- Every element costs at least one charge, so a short allowance exhausts
    -- before any leading monomial is read.
    let affordable := (limits.work - state.statistics.work) / charge
    if affordable < basis.size then
      (.error (.exhausted .work), { state with
        statistics.work := state.statistics.work + affordable * charge }) else
    let leads := basis.map fun g => (polynomial g).monomial 0
    -- The order costs one unit per element; the allowance covers it.
    match retain table leads charge limits.work (degreeOrder table leads) #[]
        (Array.replicate basis.size false) (state.statistics.work + basis.size) with
    | (none, work) => (.error (.exhausted .work), { state with statistics.work := work })
    | (some keep, work) =>
      let minimal := (Array.range basis.size).filterMap fun i =>
        if keep[i]! then some basis[i]! else none
      (.ok minimal, { state with statistics.work := work })

end Computation

/-- A node of a divisibility trie. Edges are insertion ordered, not hash slots. -/
structure DivisorNode where
  edges : ByteArray := {}
  reducer : Option Nat := none
  /-- Path length from the root, so traversal stacks store only node IDs. -/
  depth : Nat := 0
  deriving Inhabited

/-- Leading-monomial index for one immutable basis version. `build` establishes
that every edge points to a distinct child whose depth is its parent depth plus
one; leaves have depth `context.variables`, and the root has depth zero. Lookup
requires this invariant, valid basis references and the associated monomial arena. -/
structure ReducerIndex where
  private mk ::
  nodes : Array DivisorNode := #[{}]
  /-- Validated packed encoding for this immutable basis/index version. -/
  packed : Option Native.Trie.View := none
  /-- For each basis identifier, the trie node holding it as its reducer, or
  zero, as little-endian `u32` words (`leafMap`). Only a lookup hint
  (`ReducerIndex.seed`): every use is checked against the node. -/
  leaves : ByteArray := {}

namespace ReducerIndex

/-- Record each node's reducer, from node `nodes.size - fuel` on. -/
private def leafMapFrom (nodes : Array DivisorNode) : Nat → ByteArray → ByteArray
  | 0, words => words
  | fuel+1, words =>
    let node := nodes.size - (fuel+1)
    let words := match nodes[node]!.reducer with
      | some r => if 4*r+4 ≤ words.size then Packed.set .u32 words r node.toUInt64 else words
      | none => words
    leafMapFrom nodes fuel words

/-- The `leaves` words of a trie: one per identifier up to the largest reducer.
Derived from the nodes that `build` charges for, it is not charged itself.
This is the reference; it is exported for the native fallback. -/
@[export lean_hex_groebner_leaf_map_portable]
def leafMap (nodes : Array DivisorNode) : ByteArray :=
  let size := nodes.foldl (fun n node => max n (node.reducer.map (·+1) |>.getD 0)) 0
  leafMapFrom nodes nodes.size (ByteArray.mk (Array.replicate (4*size) 0))

/-- Native `leafMap` (`ffi/trie_build.c`): one pass over the borrowed nodes for
the size and one to record each reducer's node. Nodes whose reducer is at least
`2^32` reach the reference. -/
@[expose, extern "lean_hex_groebner_leaf_map"]
def leafMapNative (nodes : @& Array DivisorNode) : ByteArray := leafMap nodes

/-- `leafMap` is compiled before this rewrite, so the native fallback reaches the
reference. -/
@[csimp] theorem leafMap_eq_native : @leafMap = @leafMapNative := rfl

/-- Assign the reducer policy in Lean. Stable sorting of global LIFO leaf
order retains the first visited leaf for every divisibility-pruned subtree. -/
private def priorities (table : MonomialTable) (basis : Array BasisElement)
    (nodes : Array DivisorNode) : Array Nat := Id.run do
  let mut pending := #[0]
  let mut leaves : Array (Nat × Nat × Nat) := #[]
  for _ in [:nodes.size] do
    if pending.isEmpty then break
    let node := pending.back!
    pending := pending.pop
    let n := nodes[node]!
    if let some reducer := n.reducer then
      let p := basis[reducer]!.polynomial
      leaves := leaves.push (node, p.size, table.degree (p.monomial 0))
    for i in [:n.edges.size / 8] do
      pending := pending.push (Packed.read .u32 n.edges (2*i+1)).toNat
  let ordered := (leaves.toList.mergeSort fun a b =>
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≥ b.2.2)).toArray
  let mut ranks := Array.replicate nodes.size 0
  for i in [:ordered.size] do ranks := ranks.set! ordered[i]!.1 (i+1)
  return ranks

/-- For each node, the largest reducer key (reducer plus one) of a leaf at or
below it, or zero. Build assigns children larger identifiers than their parents,
so one pass from the last node computes every subtree. -/
def newestKeys (nodes : Array DivisorNode) : Array Nat := Id.run do
  let mut out := Array.replicate nodes.size 0
  for k in [:nodes.size] do
    let i := nodes.size-1-k
    match nodes[i]!.reducer with
    | some r => out := out.set! i (r+1)
    | none =>
      let mut newest := 0
      for j in [:nodes[i]!.edges.size/8] do
        let child := (Packed.read .u32 nodes[i]!.edges (2*j+1)).toNat
        if i < child then newest := max newest out[child]!
      out := out.set! i newest
  return out

/-- The `(exponent, child)` words of a packed edge buffer, in order. -/
def edgePairs (edges : ByteArray) : List (Nat × Nat) :=
  (List.range (edges.size / 8)).map fun k =>
    ((Packed.read .u32 edges (2 * k)).toNat, (Packed.read .u32 edges (2 * k + 1)).toNat)

/-- An edge buffer with its edges in increasing exponent order. Build gives a
node's edges distinct exponents, so lookup can stop at the first edge above
the query's exponent. -/
def sortEdges (edges : ByteArray) : ByteArray :=
  ((edgePairs edges).mergeSort fun a b => a.1 ≤ b.1).foldl
    (fun out e => Packed.push .u32 (Packed.push .u32 out e.1.toUInt64) e.2.toUInt64)
    (ByteArray.emptyWithCapacity edges.size)

/-- Encode bounded tries once, with charged validation and packed payload. Larger
indices and insufficient preparation allowances retain the ordinary traversal. -/
private def encode (context : Context) (limits : Limits) (nodes : Array DivisorNode)
    (basis : Array BasisElement) : Computation (Option Native.Trie.View) := do
  if context.variables > 4096 || nodes.isEmpty || nodes.size > 1048576 then return none
  let edges := nodes.foldl (fun n node => n+node.edges.size/8) 0
  if edges+1 != nodes.size then return none
  let bytes := nodes.size*24+edges*8
  let leaves := nodes.foldl (fun n node => n + if node.reducer.isSome then 1 else 0) 0
  let charge := 16*(nodes.size+edges+1) + leaves*(leaves+1).log2
  let state ← get
  if state.statistics.work+charge > limits.work ||
      state.statistics.allocatedBytes+state.table.bytes+bytes > limits.packedBytes then return none
  spend limits charge
  allocate limits bytes
  let mut data := ByteArray.emptyWithCapacity (nodes.size*24)
  let mut links := ByteArray.emptyWithCapacity (edges*8)
  let mut maximum : UInt64 := 0
  let mut ranks := priorities state.table basis nodes
  let newest := newestKeys nodes
  -- Build assigns children larger identifiers than their parents. Cache the
  -- minimum leaf priority so lookup can omit subtrees that cannot improve it.
  for k in [:nodes.size] do
    let i := nodes.size-1-k
    if nodes[i]!.reducer.isNone then
      let mut lower := 0
      for j in [:nodes[i]!.edges.size/8] do
        let child := (Packed.read .u32 nodes[i]!.edges (2*j+1)).toNat
        if child ≤ i || child ≥ ranks.size then return none
        let bound := ranks[child]!
        if bound == 0 then return none
        lower := if lower == 0 then bound else min lower bound
      ranks := ranks.set! i lower
  for i in [:nodes.size] do
    let node := nodes[i]!
    let mut key := 0
    let mut priority := ranks[i]!
    let mut leading := newest[i]!
    if let some reducer := node.reducer then
      if reducer ≥ basis.size || reducer ≥ 4294967295 then return none
      let polynomial := basis[reducer]!.polynomial
      priority := ranks[i]!
      leading := polynomial.monomial 0
      if polynomial.size == 0 || priority == 0 || leading > 4294967295 then return none
      key := reducer+1
      maximum := max maximum leading.toUInt64
    for value in #[node.depth,links.size/8,node.edges.size/8,key,priority,leading] do
      if value > 4294967295 then return none
      data := Packed.push .u32 data value.toUInt64
    links := links++sortEdges node.edges
  return Native.Trie.View.check context.variables data links maximum

/-- Position of the first edge labelled `exponent` at or after `i`, or `count`. -/
private def edge (edges : @& ByteArray) (exponent : UInt64) (count : Nat) : Nat → Nat
  | i => if i < count then
      if Packed.read .u32 edges (2 * i) == exponent then i else edge edges exponent count (i + 1)
    else count
termination_by i => count - i

/-- Build the index once for a symbolic-preprocessing pass. Duplicate leading
monomials retain the sparsest representative, with deterministic tie breaking. -/
def build (context : Context) (limits : Limits) (basis : Array BasisElement) :
    Computation ReducerIndex := do
  let table := (← get).table
  let mut nodes : Array DivisorNode := #[{}]
  for reducer in [:basis.size] do
    let p := basis[reducer]!.polynomial
    if p.size == 0 then continue
    let leading := p.monomial 0
    let mut node := 0
    for coordinate in [:context.variables] do
      let exponent := table.exponent leading coordinate
      let count := nodes[node]!.edges.size / 8
      spend limits (count + 1)
      let child := edge nodes[node]!.edges exponent count 0
      if child < count then
        node := (Packed.read .u32 nodes[node]!.edges (2 * child + 1)).toNat
      else
        allocate limits 8
        let id := nodes.size
        if id > 4294967295 then throw (.representation .index)
        -- `modify` moves the node out, so a uniquely owned edge buffer can be extended in place.
        nodes := nodes.modify node fun n =>
          { n with edges := Packed.push .u32 (Packed.push .u32 n.edges exponent) id.toUInt64 }
        nodes := nodes.push { depth := coordinate + 1 }
        node := id
    spend limits 1
    let old := nodes[node]!.reducer
    if old.isNone || p.size < basis[old.getD reducer]!.polynomial.size then
      nodes := nodes.modify node fun n => { n with reducer := some reducer }
  return { nodes, packed := ← encode context limits nodes basis, leaves := leafMap nodes }

/-! `build` is the reference. Its `@[csimp]` twin `buildImpl` calls `buildNative`,
whose body is `buildPortable`, the reference run. `ffi/trie_build.c` computes
the whole insertion loop, `priorities`, `encode` and `leafMap` when every arena
read is in range and the build's total charge fits the remaining work and bytes, and
passes all of its arguments to `buildPortable` everywhere else, including every
run that would exhaust or reach `.representation .index`. A successful
reference run changes only the work and allocation counters. -/

/-- The counters, limits and table arenas `ffi/trie_build.c` reads, as object
fields in this order. -/
structure BuildInputs where
  variables : Nat
  arity : Nat
  count : Nat
  width : Nat
  exponents : ByteArray
  metadata : ByteArray
  work : Nat
  allocated : Nat
  tableBytes : Nat
  workLimit : Nat
  byteLimit : Nat

/-- The fields of `BuildInputs` for one native build. -/
@[export lean_hex_groebner_build_inputs]
def buildInputs (context : Context) (limits : Limits) (s : Workspace) : BuildInputs :=
  { variables := context.variables, arity := s.table.arity, count := s.table.count,
    width := s.table.width.bytes, exponents := s.table.exponents, metadata := s.table.metadata,
    work := s.statistics.work, allocated := s.statistics.allocatedBytes,
    tableBytes := s.table.bytes, workLimit := limits.work, byteLimit := limits.packedBytes }

/-- The outcome of a successful build: the nodes, the packed view checked from
`encode`'s payload when `encode` reached its check, the nodes' `leafMap`, and
the final counters. -/
@[export lean_hex_groebner_build_commit]
def buildCommit (variables : Nat) (nodes : Array DivisorNode) (encoded : Bool)
    (data links : ByteArray) (maximum : UInt64) (leaves : ByteArray) (work allocated : Nat)
    (s : Workspace) : Except ComputeError ReducerIndex × Workspace :=
  (.ok { nodes, packed := if encoded then Native.Trie.View.check variables data links maximum else none,
         leaves },
    { s with statistics.work := work, statistics.allocatedBytes := allocated })

/-- The reference run of `build`, exported for the native fallback. -/
@[expose, export lean_hex_groebner_build_portable]
def buildPortable (context : Context) (limits : Limits) (basis : Array BasisElement)
    (s : Workspace) : Except ComputeError ReducerIndex × Workspace :=
  (build context limits basis).run s

/-- Native `buildPortable` (`ffi/trie_build.c`). Borrows the context, limits
and basis and consumes the workspace. -/
@[expose, extern "lean_hex_groebner_build_trie"]
def buildNative (context : @& Context) (limits : @& Limits) (basis : @& Array BasisElement)
    (s : Workspace) : Except ComputeError ReducerIndex × Workspace :=
  buildPortable context limits basis s

/-- `build` through one native call. -/
@[expose] def buildImpl (context : Context) (limits : Limits) (basis : Array BasisElement) :
    Computation ReducerIndex :=
  ExceptT.mk fun s => buildNative context limits basis s

-- Stated for a variable, so checking it never unfolds `build`.
private theorem eta {α : Type} (x : Computation α) : x = ExceptT.mk fun s => ExceptT.run x s := rfl

/-- `buildPortable` is compiled before this rewrite, so the native fallback
reaches the reference loop. -/
@[csimp] theorem build_eq_impl : @build = @buildImpl := by
  funext context limits basis
  exact eta (build context limits basis)

/-- Exact divisibility lookup. Masks/degrees reject candidates; they never
replace the exponent tests performed by the trie path. -/
-- For a fixed immutable basis/index, selection depends only on the monomial.
-- Shared and separate symbolic closures rely on this deterministic choice.
def findPortable (context : Context) (index : ReducerIndex)
    (basis : Array BasisElement) (table : MonomialTable) (monomial initialWork maxWork : Nat)
    (prune := true) :
    Except ComputeError (Option Nat) × Nat := Id.run do
  let mut work := initialWork
  let mut pending := #[0]
  let mut result : Option Nat := none
  let mut bestPriority := 0
  let data := if prune then index.packed.map (·.nodes) |>.getD {} else {}
  let cached := !data.isEmpty
  let lower := if cached then Native.Trie.word data 4 else 0
  -- Each trie node has one parent, so at most nodes.size nodes can be visited.
  for _ in [:index.nodes.size] do
    if pending.isEmpty then break
    let node := pending.back!
    pending := pending.pop
    if work + 1 > maxWork then return (.error (.exhausted .work), work)
    work := work + 1
    let bound := if cached then Native.Trie.word data (6*node+4) else 0
    if result.isSome && bound != 0 && bound ≥ bestPriority then continue
    let n := index.nodes[node]!
    let coordinate := n.depth
    if coordinate == context.variables then
      if let some candidate := n.reducer then
        let p := basis[candidate]!.polynomial
        let leading := p.monomial 0
        if table.degree leading ≤ table.degree monomial &&
            table.mask leading &&& table.mask monomial == table.mask leading then
          if let some old := result then
            let q := basis[old]!.polynomial
            if p.size < q.size || (p.size == q.size && table.degree leading > table.degree (q.monomial 0)) then
              result := some candidate
              bestPriority := bound
          else
            result := some candidate
            bestPriority := bound
          if lower != 0 && bestPriority == lower then return (.ok result, work)
    else
      let exponent := table.exponent monomial coordinate
      let charge := n.edges.size / 8
      if work + charge > maxWork then return (.error (.exhausted .work), work)
      work := work + charge
      for i in [:n.edges.size / 8] do
        if Packed.read .u32 n.edges (2 * i) ≤ exponent then
          pending := pending.push (Packed.read .u32 n.edges (2 * i + 1)).toNat
  return (.ok result, work)

/-- The seed of a lookup from a remembered reducer: `hint` is that basis
identifier plus one, or zero. When the hinted element is a reducer of the
packed view whose leading monomial divides `monomial`, the seed is its key and
leaf priority; otherwise it is zero. The third component is the charge: one
unit to read the leaf, plus `variables + 1` for the divisibility check. -/
def seed (context : Context) (index : ReducerIndex) (table : MonomialTable)
    (monomial hint : Nat) : UInt64 × UInt64 × Nat :=
  match index.packed with
  | none => (0, 0, 0)
  | some view =>
    if hint == 0 || 4*hint > index.leaves.size then (0, 0, 0) else
    let node := (Packed.read .u32 index.leaves (hint-1)).toNat
    if node ≥ view.nodes.size/24 || Native.Trie.word view.nodes (6*node+3) != hint then (0, 0, 1) else
    if table.divides (Native.Trie.word view.nodes (6*node+5)) monomial then
      (hint.toUInt64, (Native.Trie.word view.nodes (6*node+4)).toUInt64, context.variables + 2)
    else (0, 0, context.variables + 2)

/-- The largest reducer key of the packed view, the stamp of a choice made with
it; zero without a view. -/
def newest (index : ReducerIndex) : Nat :=
  match index.packed with
  | some view => Native.Trie.word view.nodes 5
  | none => 0

/-- Perform the read-only trie traversal with local work accounting, then
commit its exact charged prefix once. This preserves exhausted-call statistics
without rebuilding the workspace and statistics at every visited node/edge.
Native dispatch uses precomputed Lean priorities. The index, basis and context
must be the immutable version supplied to `build`, and the arena may only
extend or widen while preserving existing monomial values. A nonzero `hint`
(a basis identifier plus one, normally the reducer chosen for this monomial in
an earlier round) seeds the packed walk through `seed`. Leaf priorities are
distinct, so the seed only prunes and the chosen reducer is the one the
unseeded walk chooses. A seeded walk also omits the leaves of keys at most
`since`, the `newest` stamp of the view in which the hint was chosen: the hint
beat them there. Any answer is a basis divisor, whatever `hint` and `since`. -/
def find (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (monomial : Nat) (hint : Nat := 0) (since : Nat := 0) :
    Computation (Option Nat) :=
  ExceptT.mk fun state =>
    let (key, priority, charge) := index.seed context state.table monomial hint
    if charge != 0 && state.statistics.work + charge > limits.work then (.error (.exhausted .work), state) else
    let work := state.statistics.work + charge
    let native : Native.Trie.Result := if let some view := index.packed then
      if state.table.count ≤ 4294967295 && monomial ≤ 4294967295 then
        Native.Trie.lookupFrom view state.table.width.bytes.toUInt8 state.table.count.toUInt64 monomial.toUInt64
          state.table.exponents state.table.metadata
          (min (limits.work-work) 32768).toUInt64 key priority (if key == 0 then 0 else since.toUInt64)
      else { status := 3 }
      else { status := 3 }
    let (result, work) := if native.status == (3 : UInt8) then
      findPortable context index basis state.table monomial work limits.work
      else (if native.status == (2 : UInt8) then .error (.exhausted .work) else .ok native.reducer,
        work+native.work)
    (result, { state with statistics.work := work })

/-- The reducer of `monomial`: its earlier choice in `choices` while that basis
element is nonzero and its leading monomial divides `monomial`, otherwise `find`
seeded by `hint`. Choices from earlier batches of a round keep their reducer
rows, so the cached products are reused; any nonzero basis divisor is a valid reducer. -/
def choose (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (choices : Std.HashMap Nat Nat) (monomial : Nat) (hint : Nat := 0)
    (since : Nat := 0) : Computation (Option Nat) :=
  match (if choices.isEmpty then none else choices[monomial]?) with
  | some r => do
    spend limits (context.variables + 1)
    let table := (← get).table
    if r < basis.size && basis[r]!.polynomial.size != 0 &&
        table.divides (basis[r]!.polynomial.monomial 0) monomial then pure (some r)
    else index.find context limits basis monomial hint since
  | none => index.find context limits basis monomial hint since

/-- Depth-first divisor enumeration with explicit loop state and local work.
`fuel` bounds the visited nodes; each trie node has one parent. -/
private def collect (variables : Nat) (index : @& ReducerIndex) (table : @& MonomialTable)
    (monomial maxWork : Nat) : Nat → Array Nat → Array Nat → Nat →
    Except ComputeError (Array Nat) × Nat
  | 0, _, result, work => (.ok result, work)
  | fuel+1, pending, result, work =>
    if pending.isEmpty then (.ok result, work) else
    let node := pending.back!
    let pending := pending.pop
    if work + 1 > maxWork then (.error (.exhausted .work), work) else
    let work := work + 1
    let n := index.nodes[node]!
    if n.depth == variables then
      let result := if let some reducer := n.reducer then result.push reducer else result
      collect variables index table monomial maxWork fuel pending result work
    else
      let exponent := table.exponent monomial n.depth
      let count := n.edges.size / 8
      if work + count > maxWork then (.error (.exhausted .work), work) else
      let pending := Id.run do
        let mut pending := pending
        for i in [:count] do
          if Packed.read .u32 n.edges (2 * i) ≤ exponent then
            pending := pending.push (Packed.read .u32 n.edges (2 * i + 1)).toNat
        return pending
      collect variables index table monomial maxWork fuel pending result (work + count)

/-- Enumerate indexed divisors rather than scanning the entire basis. The trie
stores one representative per distinct leading monomial; F4 basis leading
monomials are distinct. Every returned identifier passes the exact path tests.
Work is accumulated locally and the exact charged prefix committed once. -/
def divisors (context : Context) (limits : Limits) (index : ReducerIndex)
    (monomial : Nat) : Computation (Array Nat) :=
  ExceptT.mk fun state =>
    let (result, work) := collect context.variables index state.table monomial limits.work
      index.nodes.size #[0] #[] state.statistics.work
    (result, { state with statistics.work := work })

/-! `divisors` is the reference. Its `@[csimp]` twin `divisorsImpl` calls
`collectNative`, whose body is `collectPortable`, the traversal of `divisors`.
`ffi/trie_build.c` walks the same nodes when every input is a scalar, every
visited node and arena read is in range and no charge exhausts `maxWork`, and
passes all of its arguments to `collectPortable` everywhere else. -/

/-- The traversal of `divisors` from the root with initial work `work`,
exported for the native fallback. -/
@[export lean_hex_groebner_collect_portable]
def collectPortable (variables : Nat) (index : ReducerIndex) (table : MonomialTable)
    (monomial maxWork work : Nat) : Except ComputeError (Array Nat) × Nat :=
  collect variables index table monomial maxWork index.nodes.size #[0] #[] work

/-- The arity, exponent width in bytes and exponent arena that `collectNative`
reads from `table`. -/
@[export lean_hex_groebner_collect_table]
def collectTable (table : MonomialTable) : Nat × Nat × ByteArray :=
  (table.arity, table.width.bytes, table.exponents)

/-- Native `collectPortable` (`ffi/trie_build.c`). Borrows every argument. -/
@[expose, extern "lean_hex_groebner_collect_divisors"]
def collectNative (variables : @& Nat) (index : @& ReducerIndex) (table : @& MonomialTable)
    (monomial maxWork work : @& Nat) : Except ComputeError (Array Nat) × Nat :=
  collectPortable variables index table monomial maxWork work

/-- `divisors` through one native call. -/
@[expose] def divisorsImpl (context : Context) (limits : Limits) (index : ReducerIndex)
    (monomial : Nat) : Computation (Array Nat) :=
  ExceptT.mk fun state =>
    let (result, work) := collectNative context.variables index state.table monomial limits.work
      state.statistics.work
    (result, { state with statistics.work := work })

@[csimp] theorem divisors_eq_impl : @divisors = @divisorsImpl := by
  funext context limits index monomial
  rfl

end ReducerIndex
end Hex.Groebner
