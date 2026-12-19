/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CodeF4
public import HexGroebner.ExtensionCore
public import HexGroebner.ExtensionMatrix

public section

/-! F4 over the codes of a characteristic-two adapter, with derivations.

This is `HexGroebner.CodeF4` round for round, recording how every basis
element derives from the generators, for the checked results of
`HexGroebner.Extension`. A basis element is tracked by the derivation node of
its polynomial. A reducer row `x^e g` of a symbolic matrix is the single-term
product of the node of its basis element `g`, recorded where the elimination
uses it, scaled by the code it is used with; a pair row is the product of its
basis element by its multiplier. Matrices are eliminated by
`Extension.eliminate` with provenance, natively when the adapter supplies a
kernel, and every operation of the trace becomes an addition or scaling node,
as on the generic F4 route (`Extension.round`). In the final interreduction
the tail of an element is reduced in place of the element: the reducers are
below its leading monomial, so the node of the element with the tail's trace
applied derives the reduced element. Each node records its replay cost from
bounds on the sizes of its operands, as the generic route does. -/

namespace Hex.Groebner
namespace CodeF4
namespace Traced
open Computation

/-- Recorded derivation nodes and their replay costs. -/
structure Log where
  nodes : Array Extension.Record := #[]
  costs : Array Nat := #[]

/-- A computation that records derivation nodes. -/
abbrev M := StateT Log Computation

/-- Record `node` with replay cost `cost`, returning its index. -/
def note (node : Certificate.Node) (cost : Nat) : M Nat :=
  modifyGet fun s => (s.nodes.size, { nodes := s.nodes.push (.node node), costs := s.costs.push cost })

variable (A : Adapter) (context : Context) (limits : Limits)

/-- Work of one single-term product of a `size`-term polynomial during replay,
as `Extension.round` charges it. -/
def productCost (size : Nat) : Nat :=
  2 * (context.variables + 1) + Extension.productCost 1 size

/-- The node of `c * multiplier * g` for the node `node` of a `size`-term `g`.
A unit multiplier with code `1` is `g` itself. The multiplier stays an arena
identifier in `Record.monomial` until `run` materializes the nodes it keeps. -/
def multiple (node size multiplier c : Nat) : M Nat := do
  let table := (← getThe Workspace).table
  if c == 1 && table.degree multiplier == 0 then return node
  modifyGet fun s => (s.nodes.size,
    { nodes := s.nodes.push (.monomial multiplier c node), costs := s.costs.push (productCost context size) })

/-- The source of a row of a tracked elimination: a basis element, by its
node and size, and a monomial multiplier. -/
structure Source where
  node : Nat
  size : Nat
  multiplier : Nat
  deriving Inhabited

/-- Eliminate with provenance and record the trace. `reducers` are monic
multiples of tracked basis elements, and `targets` have the nodes and sizes
`targetNodes` and `targetSizes`. Returns the elimination, the recorded node of
every row and operation of its trace, and the node of every target after its
last operation. -/
def traced (columns : Nat) (reducers : Array (Extension.Row × Source))
    (targets : Array Extension.Row) (targetNodes targetSizes : Array Nat) (independent : Bool) :
    M (Extension.Echelon × Array Nat × Array Nat) := do
  let budget := limits.work - (← getThe Workspace).statistics.work
  let C := A.fast
  let E := Extension.eliminate A.kernel C.add C.mul C.neg A.inv columns (reducers.map (·.1))
    targets true budget independent
  spend limits E.work
  if !E.complete then throw (.exhausted .work)
  modifyThe Workspace fun s => { s with statistics.matrixCalls := s.statistics.matrixCalls + 1 }
  let r := reducers.size
  -- Nodes and size bounds of every elimination row: reducers on demand, then
  -- targets, then the operations in trace order.
  let mut nodes : Array Nat := Array.replicate r 0 ++ targetNodes
  let mut sizes : Array Nat := reducers.map (·.2.size) ++ targetSizes
  let mut owners : Array Nat := Array.replicate r 0 ++ Array.range targets.size
  let mut last := targetNodes
  for op in E.trace do
    match op with
    | .addScaled left right c =>
      let product ← if right < r then
          let s := reducers[right]!.2
          multiple context s.node s.size s.multiplier c
        else note (.scale c nodes[right]!) (1 + sizes[right]!)
      let node ← note (.add nodes[left]! product) (1 + 2 * (sizes[left]! + sizes[right]!))
      nodes := nodes.push node
      sizes := sizes.push (min columns (sizes[left]! + sizes[right]!))
      let owner := owners[left]!
      owners := owners.push owner
      last := last.set! owner node
    | .scale row c =>
      let node ← note (.scale c nodes[row]!) (1 + sizes[row]!)
      nodes := nodes.push node
      sizes := sizes.push sizes[row]!
      let owner := owners[row]!
      owners := owners.push owner
      last := last.set! owner node
  return (E, nodes, last)

private def row (positions : ColumnMap) (p : Polynomial) : Computation Extension.Row := do
  spend limits (p.size * positions.lookupCost)
  allocate limits p.support.size
  let some columns := positions.encode p.support limits.nativeRows |
    throw (.representation .index)
  let some r := Extension.Row.ofPacked (width A) ⟨columns, p.coefficients⟩ |
    throw (.matrix .dimensions)
  return r

private def decode (columns : Array Nat) (r : Extension.Row) : Computation Polynomial := do
  let w := width A
  spend limits r.columns.size
  allocate limits (r.columns.size * (4 + w.bytes))
  let mut support := ByteArray.emptyWithCapacity (4 * r.columns.size)
  let mut coefficients := ByteArray.emptyWithCapacity (w.bytes * r.columns.size)
  for i in [:r.columns.size] do
    support := Packed.push .u32 support columns[r.columns[i]!]!.toUInt64
    coefficients := Packed.push w coefficients r.coefficients[i]!.toUInt64
  return { support, coefficients }

/-- The tracked reducer rows of a symbolic matrix over tracked `basis`. -/
private def reducerRows (positions : ColumnMap) (matrix : SymbolicMatrix)
    (basis : Array BasisElement) (nodes : Array Nat) :
    Computation (Array (Extension.Row × Source)) :=
  matrix.reducers.mapM fun r => do
    if r.basis ≥ basis.size then throw (.matrix .dimensions)
    return (← row A limits positions r.polynomial,
      ⟨nodes[r.basis]!, basis[r.basis]!.polynomial.size, r.multiplier⟩)

/-- `CodeF4.eliminate` with derivations: the new monic pivots with their
nodes, for targets with the nodes `targetNodes`. -/
def eliminate (matrix : SymbolicMatrix) (basis : Array BasisElement) (nodes : Array Nat)
    (targetNodes : Array Nat) : M (Array (BasisElement × Nat)) := do
  if matrix.columns.size > 4294967295 then throw (.representation .index)
  if targetNodes.size != matrix.targets.size then throw (.matrix .dimensions)
  let positions ← ColumnMap.build limits matrix.columns
  let reducers ← reducerRows A limits positions matrix basis nodes
  let size := matrix.columns.size
  let lead (g : BasisElement) :=
    if g.polynomial.size == 0 then size else positions.getD (g.polynomial.monomial 0) size
  let indexed := (Array.range matrix.targets.size).map fun i => (matrix.targets[i]!, targetNodes[i]!)
  let ordered := if indexed.size ≤ 1 then indexed else
    (indexed.toList.mergeSort fun (a, _) (b, _) =>
      lead a > lead b || (lead a == lead b && a.polynomial.size ≤ b.polynomial.size)).toArray
  spend limits (2 * ordered.size * (ordered.size + 1).log2 * positions.lookupCost)
  let rows ← ordered.mapM fun (g, _) => row A limits positions g.polynomial
  let (E, ids, _) ← traced A context limits size reducers rows (ordered.map (·.2))
    (ordered.map (·.1.polynomial.size)) false
  let mut found := E.rows.map fun p =>
    (p.row, ordered[p.target]!.1.sugar, ids[p.derivation.getD 0]!)
  let table := (← getThe Workspace).table
  let leading (r : Extension.Row) := r.columns[0]!
  let isUnit := found.any fun (r, _, _) =>
    r.columns.size != 0 && table.degree (matrix.columns[leading r]!) == 0
  if found.size ≥ 2 && !isUnit then
    -- Lowest leading monomial first, so each pivot is reduced by the lower ones.
    spend limits (found.size * (found.size.log2 + 1))
    let sorted := found.qsort fun a b => leading a.1 > leading b.1
    let (E', ids', _) ← traced A context limits size #[] (sorted.map (·.1)) (sorted.map (·.2.2))
      (sorted.map (·.1.columns.size)) false
    if E'.rows.size != sorted.size then throw (.matrix .dimensions)
    found := E'.rows.map fun p => (p.row, sorted[p.target]!.2.1, ids'[p.derivation.getD 0]!)
  found.mapM fun (r, sugar, node) => return (⟨← decode A limits matrix.columns r, sugar⟩, node)

private def unit (basis : Array BasisElement) (nodes : Array Nat) :
    Computation (Option (BasisElement × Nat)) := do
  spend limits basis.size
  let table := (← get).table
  return (basis.zip nodes).find? fun (g, _) =>
    g.polynomial.size != 0 && table.degree (g.polynomial.monomial 0) == 0

/-- `CodeF4.interreduce` with derivations: every tail is reduced in place of
its element, whose node the trace then extends. -/
def interreduce (basis : Array BasisElement) (nodes : Array Nat) (cache : ReducerCache) :
    M (Array (BasisElement × Nat)) := do
  let w := width A
  let tracked := basis.zip nodes
  let minimal ← Computation.minimal context limits tracked (·.1.polynomial)
  let elements := minimal.map (·.1)
  let index ← ReducerIndex.build context limits elements
  let mut inputs : Array BasisElement := #[]
  for (g, _) in minimal do
    let p := g.polynomial
    let mut tail : Polynomial := {}
    if p.size > 1 then
      allocate limits ((p.size - 1) * (4 + w.bytes))
      spend limits p.size
      tail := {
        support := p.support.extract 4 p.support.size
        coefficients := p.coefficients.extract w.bytes p.coefficients.size }
    inputs := inputs.push ⟨tail, g.sugar⟩
  spend limits inputs.size
  let nonzero := (Array.range minimal.size).filter fun i => inputs[i]!.polynomial.size != 0
  let remainders ← if nonzero.isEmpty then pure #[] else do
    let matrix ← SymbolicMatrix.prepareWith context limits index elements
      (nonzero.map (inputs[·]!)) cache
    if matrix.columns.size > 4294967295 then throw (.representation .index)
    let positions ← ColumnMap.build limits matrix.columns
    let reducers ← reducerRows A limits positions matrix elements (minimal.map (·.2))
    let rows ← matrix.targets.mapM fun g => row A limits positions g.polynomial
    let (E, _, last) ← traced A context limits matrix.columns.size reducers rows
      (nonzero.map (minimal[·]!.2)) (nonzero.map (minimal[·]!.1.polynomial.size)) true
    let mut output := (Array.range rows.size).map fun i => ((({} : Polynomial)), last[i]!)
    for p in E.rows do
      if p.target ≥ output.size then throw (.matrix .dimensions)
      output := output.set! p.target (← decode A limits matrix.columns p.row, last[p.target]!)
    pure output
  let mut cursor := 0
  let mut reduced : Array (BasisElement × Nat) := #[]
  for i in [:minimal.size] do
    let (g, node) := minimal[i]!
    let p := g.polynomial
    let (tail, node) := if inputs[i]!.polynomial.size == 0 then (inputs[i]!.polynomial, node) else
      remainders[cursor]!
    if inputs[i]!.polynomial.size != 0 then cursor := cursor + 1
    -- Basis elements are monic, so the leading term is `1` times its monomial.
    if p.size == 0 || code A p 0 != 1 then throw (.matrix .dimensions)
    allocate limits ((tail.size + 1) * (4 + w.bytes))
    spend limits tail.size
    let support := Packed.push .u32 (.emptyWithCapacity (4 * (tail.size + 1))) (p.monomial 0).toUInt64 ++
      tail.support.extract 0 (4 * tail.size)
    let coefficients := Packed.push w (.emptyWithCapacity (w.bytes * (tail.size + 1))) 1 ++
      tail.coefficients.extract 0 (w.bytes * tail.size)
    reduced := reduced.push (⟨{ support, coefficients }, g.sugar⟩, node)
  let leading := reduced.map fun (g, _) => g.polynomial.monomial 0
  let order ← sort context limits leading
  spend limits reduced.size
  let positions := (reduced.zipIdx).foldl
    (fun (m : Std.HashMap Nat Nat) ((g, _), i) => m.insert (g.polynomial.monomial 0) i) {}
  return order.map fun id => reduced[positions[id]!]!

/-- `CodeF4.basis` with derivations, for nonzero packed generators with the
generator nodes `inputNodes`. -/
def basis (generators : Array Polynomial) (inputNodes : Array Nat) :
    M (Array (BasisElement × Nat)) := do
  let mut inputs := #[]
  let mut sources := #[]
  for i in [:generators.size] do
    let p := generators[i]!
    if p.size != 0 then
      inputs := inputs.push ⟨p, ← CodeF4.degree limits p⟩
      sources := sources.push inputNodes[i]!
  let first ← eliminate A context limits (← SymbolicMatrix.prepare context limits #[] inputs) #[]
    #[] sources
  let mut basis := first.map (·.1)
  let mut nodes := first.map (·.2)
  if let some g ← unit limits basis nodes then return #[g]
  let mut queue ← CodeF4.install context limits basis {} 0
  let mut cache := ReducerCache.empty
  let mut choices : Std.HashMap Nat Nat := {}
  let mut priority := 0
  for _ in [:limits.rounds] do
    if queue.heap.isEmpty then break
    modifyThe Workspace fun s => { s with statistics.rounds := s.statistics.rounds + 1 }
    let index ← ReducerIndex.build context limits basis
    let (pairs, next) ← queue.select context limits index basis (some priority)
    modifyThe Workspace fun s => { s with statistics.largestBatch := max s.statistics.largestBatch pairs.size }
    queue := next
    if pairs.isEmpty then continue
    -- A new priority discards the choices.
    let current := pairs[0]!.priority
    let same := priority == current
    let more := queue.heap.first?.any (·.priority == current)
    let rows ← PairRows.prepare context limits basis pairs cache
    spend limits rows.targets.size
    let targets := rows.targets.map fun row => BasisElement.mk row.polynomial row.sugar
    let mut targetNodes := #[]
    for t in rows.targets do
      if t.basis ≥ basis.size then throw (.matrix .dimensions)
      targetNodes := targetNodes.push
        (← multiple context nodes[t.basis]! basis[t.basis]!.polynomial.size t.multiplier 1)
    let matrix ← SymbolicMatrix.prepareWith context limits index basis targets
      rows.cache rows.reducers (if same then choices else {}) more
    let new ← eliminate A context limits matrix basis nodes targetNodes
    if let some g ← unit limits (new.map (·.1)) (new.map (·.2)) then return #[g]
    let start := basis.size
    basis := basis ++ new.map (·.1)
    nodes := nodes ++ new.map (·.2)
    for pair in pairs do queue ← queue.resolve limits pair.left pair.right
    queue ← CodeF4.install context limits basis queue start
    cache := matrix.cache
    choices := matrix.choices
    priority := current
  if !queue.heap.isEmpty then throw (.exhausted .rounds)
  interreduce A context limits basis nodes cache

/-- The nodes of `log` with every single-term product reachable from `roots`
given its multiplier's exponents; unreachable ones become zero nodes, which
pruning drops. -/
def materialize (table : MonomialTable) (log : Log) (roots : Array Nat) : Log := Id.run do
  let nodes := log.nodes
  let mut reachable := Array.replicate nodes.size false
  for root in roots do
    if root < nodes.size then reachable := reachable.set! root true
  for offset in [:nodes.size] do
    let index := nodes.size - 1 - offset
    if reachable[index]! then
      match nodes[index]! with
      | .node .zero | .node (.generator _) => pure ()
      | .node (.scale _ source) | .node (.multiply _ source) | .monomial _ _ source =>
        if source < index then reachable := reachable.set! source true
      | .node (.add left right) =>
        if left < index then reachable := reachable.set! left true
        if right < index then reachable := reachable.set! right true
  let mut out := nodes
  for index in [:nodes.size] do
    match nodes[index]! with
    | .monomial multiplier c source =>
      out := out.set! index <| if reachable[index]! then
        .node (.multiply [((table.exponentsAt multiplier).toList, c)] source) else .node .zero
    | _ => pure ()
  return { log with nodes := out }

/-- The reduced basis of canonical code lists in descending lex storage, with
its derivation from the generators: the recorded nodes, their replay costs and
the node of every basis element; and the work consumed. -/
def run (n : Nat) (order : TermOrder) (work : Nat)
    (generators : Array Certificate.Polynomial) :
    Except ComputeError (Array Certificate.Polynomial × Log × Array Nat) × Nat :=
  let context := CodeF4.context n order
  let limits := limitsOf work
  let action : M (Array Certificate.Polynomial × Array Nat) := do
    let packed ← generators.mapM fun f => monadLift (ofCertificate A context limits f)
    let mut inputNodes := #[]
    for i in [:packed.size] do
      inputNodes := inputNodes.push (← note (.generator i) (1 + packed[i]!.size))
    let reduced ← basis A context limits packed inputNodes
    let table := (← getThe Workspace).table
    return (reduced.map (CodeF4.toCertificate A context table ·.1.polynomial), reduced.map (·.2))
  let (result, workspace) := (action.run {}).run { table := { arity := n } }
  match result with
  | .ok ((polynomials, roots), log) =>
    (.ok (polynomials, materialize workspace.table log roots, roots), workspace.statistics.work)
  | .error e => (.error e, workspace.statistics.work)

end Traced
end CodeF4
end Hex.Groebner
