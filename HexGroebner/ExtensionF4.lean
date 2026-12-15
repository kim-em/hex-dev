/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.ExtensionCore
public import HexGroebner.ExtensionMatrix
public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-! F4 over extension-field codes.

The generators are first echelonized as one matrix. Then each round selects
all critical pairs of least LCM degree, forms both monomial multiples of every
pair, and completes them by symbolic preprocessing over packed monomials:
every monomial of the matrix divisible by a basis leading monomial receives
one reducer row `x^e g`. A pair LCM is the leading column of one of its rows,
which becomes that column's reducer; the other rows are targets. The matrix is
eliminated by `Extension.eliminate`, natively when the adapter supplies a
kernel `Field`. Every new pivot has a leading monomial that no basis leading
monomial divides; it joins the basis through the same Gebauer–Möller update
as the Buchberger route (`Queue.install`). The result is interreduced as on
that route.

When derivations are recorded, the elimination trace becomes derivation
nodes: a reducer row multiplied by a code is one single-term product of its
basis element, a sum is an addition node and a scaling a scaling node, so the
basis certificate has the same form as on the Buchberger route. -/

namespace Hex.Groebner
namespace Extension

variable (A : Adapter) (order : TermOrder) (limits : Limits) (L : Layout)

/-- A packed monomial as a hash key. The default `Nat` hash is the low word,
whose bucket bits combine only a few exponent fields, so the monomials of a
matrix crowd into few buckets; this hash is the SplitMix64 finalizer, which
mixes every bit of the word. -/
structure Key where
  key : Nat
  deriving BEq

instance : Hashable Key where
  hash k :=
    let h := UInt64.ofNat k.key
    let h := (h ^^^ (h >>> 30)) * 0xBF58476D1CE4E5B9
    let h := (h ^^^ (h >>> 27)) * 0x94D049BB133111EB
    h ^^^ (h >>> 31)

/-- A Macaulay matrix: decreasing column monomials and rows `x^e * sources[s]`
as `(e, s)`, reducers with distinct leading columns and targets. -/
structure Symbolic where
  columns : Array Nat
  reducers : Array (Nat × Nat)
  targets : Array (Nat × Nat)

/-- Symbolic preprocessing of `rows` over `sources`, whose first `basis`
elements are the monic basis with leading monomials `heads`. A row whose
leading monomial has no reducer yet becomes its reducer when its source is a
basis element; the other rows are targets, and repeated rows are dropped. Every
monomial of a row that has no reducer and that some head divides receives the
reducer `x^(m - h) g` of the first such head. -/
def prepare (sources : Array Tracked) (basis : Nat) (heads : Array Nat)
    (rows : Array (Nat × Nat)) : M Symbolic := do
  let mut distinct : Std.HashSet (Nat × Nat) := {}
  let mut pivots : Std.HashSet Key := {}
  let mut reducers : Array (Nat × Nat) := #[]
  let mut targets : Array (Nat × Nat) := #[]
  for (e, s) in rows do
    spend limits 1
    let f := sources[s]!.poly
    if f.size == 0 || distinct.contains (e, s) then continue
    distinct := distinct.insert (e, s)
    let lead := e + f.lead
    if lead &&& L.guard != 0 then throw .width
    if s < basis && !pivots.contains ⟨lead⟩ then
      reducers := reducers.push (e, s)
      pivots := pivots.insert ⟨lead⟩
    else targets := targets.push (e, s)
  -- Scan every row once, targets first, then reducers including those the
  -- scan adds.
  let mut seen : Std.HashSet Key := {}
  let mut monomials : Array Nat := #[]
  let mut queue := targets ++ reducers
  let mut next := 0
  let mut fuel := limits.work
  while next < queue.size do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    let (e, s) := queue[next]!
    next := next + 1
    let f := sources[s]!.poly
    spend limits (f.size + 1)
    for k in f.keys do
      let m := e + k
      -- A monomial outside the layout is reported before it is used.
      if m &&& L.guard != 0 then throw .width
      if seen.contains ⟨m⟩ then continue
      seen := seen.insert ⟨m⟩
      monomials := monomials.push m
      if pivots.contains ⟨m⟩ then continue
      spend limits (heads.size + 1)
      if let some i := divisor L heads m then
        let row := (m - heads[i]!, i)
        reducers := reducers.push row
        pivots := pivots.insert ⟨m⟩
        queue := queue.push row
  spend limits ((monomials.size + 1) * (monomials.size.log2 + 1))
  let columns := monomials.qsort fun a b => L.cmp order a b == .gt
  return ⟨columns, reducers, targets⟩

/-- The sparse row of `x^e * f` in the column numbering `index`. -/
def matrixRow (index : Std.HashMap Key Nat) (e : Nat) (f : Poly) : Row :=
  ⟨f.keys.map fun k => index.getD ⟨e + k⟩ 0, f.coeffs⟩

/-- Eliminate the matrix of `rows` over `sources` and return its new pivots as
monic tracked polynomials, recording their derivations from the trace. -/
def round (sources : Array Tracked) (basis : Nat) (heads : Array Nat)
    (rows : Array (Nat × Nat)) : M (Array Tracked) := do
  let S ← prepare order limits L sources basis heads rows
  let columns := S.columns
  spend limits (columns.size + 1)
  let index : Std.HashMap Key Nat :=
    (List.range columns.size).foldl (fun m i => m.insert ⟨columns[i]!⟩ i) {}
  let toRow := fun ((e, s) : Nat × Nat) => matrixRow index e sources[s]!.poly
  let recording := (← get).recording
  let budget := limits.work - (← get).work
  let C := A.fast
  let E := eliminate A.kernel C.add C.mul C.neg A.inv columns.size (S.reducers.map toRow)
    (S.targets.map toRow) recording budget
  spend limits E.work
  if !E.complete then throw .exhausted
  -- Derivation nodes of the trace: reducers on demand, then targets and the
  -- operations, with bounds on their sizes for the replay charges.
  let r := S.reducers.size
  let mut nodes : Array Nat := Array.replicate r 0
  let mut sizes : Array Nat := S.reducers.map fun (_, s) => sources[s]!.poly.size
  if recording then
    let width := 2 * (L.variables + 1)
    for (e, s) in S.targets do
      let g := sources[s]!
      let node ← if e == 0 then pure g.node
        else record (.monomial e 1 g.node) (width + productCost 1 g.poly.size)
      nodes := nodes.push node
      sizes := sizes.push g.poly.size
    for op in E.trace do
      match op with
      | .addScaled left right c =>
        let product ← if right < r then
            let (e, s) := S.reducers[right]!
            let g := sources[s]!
            record (.monomial e c g.node) (width + productCost 1 g.poly.size)
          else record (.node (.scale c nodes[right]!)) (1 + sizes[right]!)
        let size := min columns.size (sizes[left]! + sizes[right]!)
        nodes := nodes.push (← record (.node (.add nodes[left]! product))
          (1 + 2 * (sizes[left]! + sizes[right]!)))
        sizes := sizes.push size
      | .scale row c =>
        nodes := nodes.push (← record (.node (.scale c nodes[row]!)) (1 + sizes[row]!))
        sizes := sizes.push sizes[row]!
  let mut fresh : Array Tracked := Array.emptyWithCapacity E.rows.size
  for p in E.rows do
    spend limits (p.row.columns.size + 1)
    let poly : Poly := ⟨p.row.columns.map (columns[·]!), p.row.coefficients⟩
    fresh := fresh.push ⟨poly, (p.derivation.map (nodes[·]!)).getD 0⟩
  return fresh

/-- F4 with degree batches and the Gebauer–Möller pair update, followed by
interreduction. -/
def f4 (inputs : Array Tracked) : M (Array Tracked) := do
  let mut Q : Queue := {}
  for g in ← round A order limits L inputs 0 #[] (Array.ofFn fun (i : Fin inputs.size) => (0, i.1)) do
    Q ← Q.install order limits L g
  let mut fuel := limits.work
  while !Q.pairs.isEmpty do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    spend limits (2 * Q.pending + 1)
    let degree := Q.pairs.foldl (fun d q => min d (L.degree q.lcm)) (L.degree Q.pairs.head!.lcm)
    let (batch, rest) := Q.pairs.partition fun q => L.degree q.lcm == degree
    Q := { Q with pairs := rest, pending := Q.pending - batch.length }
    let mut rows : Array (Nat × Nat) := #[]
    for q in batch do
      rows := (rows.push (q.lcm - Q.heads[q.left]!, q.left)).push (q.lcm - Q.heads[q.right]!, q.right)
    for g in ← round A order limits L Q.basis Q.basis.size Q.heads rows do
      Q ← Q.install order limits L g
  interreduce A order limits L Q.basis Q.heads

/-- The quotients of each dividend by the monic `basis`, from one Macaulay
matrix whose targets are the dividends and whose reducers the symbolic
preprocessing supplies. Each term is divided by the first basis element whose
leading monomial divides it, in decreasing order, so the quotients are those
of `divide`; every remainder must be zero. Each dividend's quotients are
sparse: the nonzero ones with their basis indices in increasing order, with
the packed multipliers as keys. -/
def quotients (basis dividends : Array Poly) : M (Array (Array (Nat × Poly))) := do
  let b := basis.size
  let sources : Array Tracked := (basis ++ dividends).map (⟨·, 0⟩)
  let rows := Array.ofFn fun (i : Fin dividends.size) => (0, b + i.1)
  let S ← prepare order limits L sources b (basis.map (·.lead)) rows
  let columns := S.columns
  spend limits (columns.size + 1)
  let index : Std.HashMap Key Nat :=
    (List.range columns.size).foldl (fun m i => m.insert ⟨columns[i]!⟩ i) {}
  let toRow := fun ((e, s) : Nat × Nat) => matrixRow index e sources[s]!.poly
  let C := A.fast
  let E := eliminate A.kernel C.add C.mul C.neg A.inv columns.size (S.reducers.map toRow)
    (S.targets.map toRow) true (limits.work - (← get).work)
  spend limits E.work
  if !E.complete then throw .exhausted
  if E.rows.size != 0 then throw .internal
  let r := S.reducers.size
  -- The dividend of every trace node, and the quotient terms of every
  -- dividend as `(basis index, multiplier, code)` in reduction order.
  let mut owners : Array Nat := Array.replicate r 0 ++ S.targets.map (·.2 - b)
  let mut terms : Array (Array (Nat × Nat × Nat)) := Array.replicate dividends.size #[]
  for op in E.trace do
    match op with
    | .addScaled left right c =>
      let owner := owners[left]!
      owners := owners.push owner
      if right ≥ r then throw .internal
      let (e, s) := S.reducers[right]!
      terms := terms.modify owner (·.push (s, e, C.neg c))
    | .scale .. => throw .internal
  -- Group by basis index; the sort is stable, so each quotient keeps the
  -- decreasing order of its multipliers.
  let mut result : Array (Array (Nat × Poly)) := Array.emptyWithCapacity dividends.size
  for ts in terms do
    spend limits ((ts.size + 1) * (ts.size.log2 + 1))
    let sorted := ts.toList.mergeSort (fun x y => x.1 ≤ y.1)
    let mut sparse : Array (Nat × Poly) := #[]
    for (s, e, c) in sorted do
      if sparse.size != 0 && sparse[sparse.size - 1]!.1 == s then
        sparse := sparse.modify (sparse.size - 1) fun (s, q) => (s, ⟨q.keys.push e, q.coeffs.push c⟩)
      else sparse := sparse.push (s, ⟨#[e], #[c]⟩)
    result := result.push sparse
  return result

end Extension
end Hex.Groebner
