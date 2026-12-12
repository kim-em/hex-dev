/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Adapter
public import HexGroebner.CertificateBasis
public import HexGroebner.CertificateNonmember
public import HexGroebner.Member

@[expose] public section

/-! The generic field-adapter route.

This route computes reduced Gröbner bases over any `Adapter`, using only the
adapter's code arithmetic and inverse. It is the lawful fallback for fields
without a specialized kernel: the explicit finite extensions of `HexGFqField`
and the packed characteristic-two fields of `HexGF2`. Monomials are packed
into one natural number per term (`Layout`), and polynomials are arrays of
packed monomials in decreasing order for the selected monomial order, with a
parallel array of coefficient codes. Pairs are processed in increasing LCM
order with the Gebauer–Möller criteria, and the result is interreduced and
made monic.

Every successful result is certified: production records shared derivations
of each basis element from the generators, cofactors of each generator in the
basis and the sparse S-pair witnesses of the prime route (a quotient row
below the pair LCM or a chain-criterion reference for every pair whose leading
monomials are not coprime), and the independent `Setting.checkBasis` replay
must accept them. Only the derivation nodes reachable from the basis are kept.
Candidates, division results and membership witnesses use the same checkers
as the prime route.
Work is bounded by an explicit allowance that also covers the independent
replay: each derivation node records its replay cost from the sizes of its
operands, and the cost of the kept nodes, the pair witnesses and the division
checks are charged before the checker runs. Unchecked candidate production
records no derivation. Exhaustion is reported separately from invalid input
and rejection. -/

namespace Hex.Groebner
namespace Extension

open Certificate (Node)

/-- Failure of a generic computation. -/
inductive Error where
  /-- Input polynomial `index` is not a canonical code list. -/
  | invalid (index : Nat)
  /-- The work allowance was consumed. -/
  | exhausted
  /-- An internal invariant failed; no result is claimed. -/
  | internal
  /-- An exponent outgrew the packed field width. Production retries with a
  wider layout; this never escapes a public operation. -/
  | width
  deriving BEq, Repr, Inhabited

/-! A layout packs an exponent vector of `n` variables into one natural number:
exponent `i` occupies the `width`-bit field `slot i`, and the total degree
sits above all fields. Every exponent stays below `2^(width-1)`, so the top bit
of each field is a guard that stays clear. Then products are sums,
quotients are differences, divisibility is a single guarded subtraction and
the comparison of the named orders is one or two integer comparisons. Graded
reverse lexicographic order stores the last variable in the most significant
field; the other orders store the first variable there. Block orders compare
unpacked exponent lists. A product whose guard bits are set has outgrown the
layout and raises `Error.width`. -/

/-- Field geometry of packed monomials. -/
structure Layout where
  variables : Nat
  width : Nat
  /-- The last variable is the most significant field. -/
  reverse : Bool
  /-- Bit offset of the total degree, `variables * width`. -/
  shift : Nat
  /-- Mask of all exponent fields. -/
  low : Nat
  /-- Top bit of every exponent field. -/
  guard : Nat
  /-- Mask of one field. -/
  field : Nat
  deriving Inhabited

namespace Layout

/-- The layout of `n` variables with `width`-bit fields. -/
def make (n width : Nat) (reverse : Bool) : Layout :=
  let ones := (List.range n).foldl (fun acc i => acc + 2 ^ (i * width)) 0
  { variables := n, width, reverse, shift := n * width, low := 2 ^ (n * width) - 1,
    guard := ones * 2 ^ (width - 1), field := 2 ^ width - 1 }

variable (L : Layout)

/-- Field index of variable `i`. -/
@[inline] def slot (i : Nat) : Nat := if L.reverse then i else L.variables - 1 - i

/-- Pack an exponent list of length `variables`, or `none` when an exponent
reaches the guard bit. -/
def pack (e : List Nat) : Option Nat := Id.run do
  let mut key := 0
  let mut degree := 0
  let mut i := 0
  for x in e do
    if x ≥ 2 ^ (L.width - 1) then return none
    key := key ||| (x <<< (L.slot i * L.width))
    degree := degree + x
    i := i + 1
  return some ((degree <<< L.shift) ||| key)

/-- The exponent list of a packed monomial. -/
def unpack (k : Nat) : List Nat :=
  (List.range L.variables).map fun i => (k >>> (L.slot i * L.width)) &&& L.field

/-- Total degree. -/
@[inline] def degree (k : Nat) : Nat := k >>> L.shift

/-- Exponent-wise divisibility `a ∣ b`. -/
@[inline] def divides (a b : Nat) : Bool :=
  L.degree a ≤ L.degree b &&
    ((((b &&& L.low) ||| L.guard) - (a &&& L.low)) &&& L.guard) == L.guard

/-- Exponent-wise least common multiple. -/
def lcm (a b : Nat) : Nat := Id.run do
  let pa := a &&& L.low
  let pb := b &&& L.low
  -- Fields where `a` is at least `b` keep their guard bit.
  let ge := ((pa ||| L.guard) - pb) &&& L.guard
  let mask := (ge >>> (L.width - 1)) * L.field
  let p := (pa &&& mask) ||| (pb &&& (L.low ^^^ mask))
  let mut degree := 0
  for i in [:L.variables] do degree := degree + ((p >>> (i * L.width)) &&& L.field)
  return (degree <<< L.shift) ||| p

/-- Leading monomials with no common variable. -/
@[inline] def coprime (a b : Nat) : Bool := L.lcm a b == a + b

/-- Comparison in the selected order. -/
@[inline] def cmp (order : TermOrder) (a b : Nat) : Ordering :=
  match order with
  | .grevlex =>
    let da := L.degree a
    let db := L.degree b
    if da < db then .lt else if db < da then .gt else compare (b &&& L.low) (a &&& L.low)
  | .grlex => compare a b
  | .lex => compare (a &&& L.low) (b &&& L.low)
  | .block .. => Certificate.compare order (L.unpack a) (L.unpack b)

end Layout

/-- A polynomial: packed monomials in strictly decreasing computation order
with their nonzero coefficient codes. -/
structure Poly where
  keys : Array Nat := #[]
  coeffs : Array Nat := #[]
  deriving Inhabited

namespace Poly

/-- Number of terms. -/
@[inline] def size (f : Poly) : Nat := f.keys.size

/-- The leading monomial, `0` for zero. -/
@[inline] def lead (f : Poly) : Nat := f.keys[0]?.getD 0

end Poly

/-- A derivation node, with single-term multipliers kept packed until the
node is emitted. -/
inductive Record where
  | node (node : Node)
  /-- `.multiply [(unpack exponent, coefficient)] source`. -/
  | monomial (exponent coefficient source : Nat)
  deriving Inhabited

/-- Work counter and shared derivation nodes. Unchecked candidate production
turns `recording` off, so it builds no derivation. -/
structure State where
  work : Nat := 0
  nodes : Array Record := #[]
  recording : Bool := true
  /-- Work the checker will spend replaying the recorded nodes, accumulated as
  they are recorded from the known sizes of their operands. -/
  replay : Nat := 0
  /-- Replay work of each recorded node, so that pruning can charge only the
  nodes it keeps. -/
  costs : Array Nat := #[]

/-- Bounded generic computation. -/
abbrev M := ExceptT Error (StateM State)

/-- Allowance for the generic route, in term operations. -/
structure Limits where
  work : Nat := 100000000
  deriving Repr, Inhabited

variable (A : Adapter) (order : TermOrder) (limits : Limits) (L : Layout)

/-- Charge work before performing it. -/
def spend (amount : Nat) : M Unit := do
  let s ← get
  if s.work + amount > limits.work then throw .exhausted
  set { s with work := s.work + amount }

/-- Work of one code-list product of `a` and `b` terms with balanced merges. -/
def productCost (a b : Nat) : Nat := a * b * (a.log2 + 1) + a + b + 1

/-- Record a derivation node and return its index. `cost` is the work of
evaluating it during independent replay, from the sizes of its operands. -/
def record (node : Record) (cost : Nat) : M Nat :=
  -- `modifyGet` keeps the node array uniquely owned, so `push` is in place.
  modifyGet fun s =>
    if !s.recording then (0, s)
    else
      (s.nodes.size,
        { s with nodes := s.nodes.push node, replay := s.replay + cost, costs := s.costs.push cost })

/-- `f + c * x^e * g` for `f` from term `start` on, in decreasing order.
Products of `x^e` preserve the order of `g`, so the result is one linear
merge. A product outside the layout raises `Error.width`. -/
def axpy (f : Poly) (start : Nat) (c e : Nat) (g : Poly) : M Poly := do
  let C := A.coefficients
  let capacity := f.size - start + g.size
  -- The merge is a tail-recursive loop over explicit arguments, so it
  -- allocates nothing per term beyond the pushes.
  let rec go : Nat → Nat → Nat → Nat → Array Nat → Array Nat → Poly × Nat
    | 0, _, _, seen, keys, coeffs => (⟨keys, coeffs⟩, seen)
    | fuel + 1, i, j, seen, keys, coeffs =>
      if h : j < g.size then
        let pk := e + g.keys[j]
        let seen := seen ||| pk
        if i < f.size then
          let fk := f.keys[i]!
          match L.cmp order fk pk with
          | .gt => go fuel (i + 1) j seen (keys.push fk) (coeffs.push f.coeffs[i]!)
          | .lt =>
            let d := C.mul c g.coeffs[j]!
            if d != 0 then go fuel i (j + 1) seen (keys.push pk) (coeffs.push d)
            else go fuel i (j + 1) seen keys coeffs
          | .eq =>
            let d := C.add f.coeffs[i]! (C.mul c g.coeffs[j]!)
            if d != 0 then go fuel (i + 1) (j + 1) seen (keys.push fk) (coeffs.push d)
            else go fuel (i + 1) (j + 1) seen keys coeffs
        else
          let d := C.mul c g.coeffs[j]!
          if d != 0 then go fuel i (j + 1) seen (keys.push pk) (coeffs.push d)
          else go fuel i (j + 1) seen keys coeffs
      else
        (⟨keys ++ f.keys.extract i f.size, coeffs ++ f.coeffs.extract i f.size⟩, seen)
  let (r, seen) := go capacity start 0 0 (Array.emptyWithCapacity capacity)
    (Array.emptyWithCapacity capacity)
  if seen &&& L.guard != 0 then throw .width
  return r

/-- A polynomial with its derivation node. -/
structure Tracked where
  poly : Poly
  node : Nat
  deriving Inhabited

/-- Record `f + c * x^e * g`, for `f` from term `start` on, as shared derivation
nodes. The node of `f` stands for the whole of `f` plus `saved` further terms
that the caller has already moved out of `f.poly`; its replay merges all of
them, so they are charged with it. -/
def step (f : Tracked) (saved start : Nat) (c e : Nat) (g : Tracked) : M Tracked := do
  spend limits (f.poly.size - start + g.poly.size + 1)
  let product ← record (.monomial e c g.node) (2 * (L.variables + 1) + productCost 1 g.poly.size)
  let node ← record (.node (.add f.node product))
    (1 + 2 * (saved + f.poly.size + g.poly.size))
  return ⟨← axpy A order L f.poly start c e g.poly, node⟩

/-- Make a nonzero polynomial monic. -/
def monic (f : Tracked) : M Tracked := do
  if f.poly.size == 0 then return f
  let lead := f.poly.coeffs[0]!
  if lead == 1 then return f
  spend limits f.poly.size
  let c := A.inv lead
  let node ← record (.node (.scale c f.node)) (1 + f.poly.size)
  let C := A.coefficients
  let mut keys := Array.emptyWithCapacity f.poly.size
  let mut coeffs := Array.emptyWithCapacity f.poly.size
  for i in [:f.poly.size] do
    let d := C.mul c f.poly.coeffs[i]!
    if d != 0 then
      keys := keys.push f.poly.keys[i]!
      coeffs := coeffs.push d
  return ⟨⟨keys, coeffs⟩, node⟩

/-- Index of the first divisor whose leading monomial divides `t`. -/
@[inline] def divisor (heads : Array Nat) (t : Nat) : Option Nat :=
  heads.findIdx? fun h => L.divides h t

/-- Fully reduce `f` by monic divisors with leading monomials `heads`,
recording every step. Terms that no leading monomial divides move into the
remainder. -/
def reduce (divisors : Array Tracked) (heads : Array Nat) (f : Tracked) : M Tracked := do
  let neg := A.coefficients.neg
  let mut active := f
  let mut start := 0
  let mut keys : Array Nat := #[]
  let mut coeffs : Array Nat := #[]
  let mut fuel := limits.work
  while start < active.poly.size do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    spend limits (divisors.size + 1)
    let t := active.poly.keys[start]!
    match divisor L heads t with
    | some i =>
      let g := divisors[i]!
      active ← step A order limits L active (keys.size - start) start
        (neg active.poly.coeffs[start]!) (t - heads[i]!) g
      start := 0
    | none =>
      keys := keys.push t
      coeffs := coeffs.push active.poly.coeffs[start]!
      start := start + 1
  return ⟨⟨keys, coeffs⟩, active.node⟩

/-- Critical pair, ordered by its LCM. -/
structure Pair where
  left : Nat
  right : Nat
  lcm : Nat
  deriving Inhabited

/-- Insert a pair keeping increasing LCM order, ties by insertion. -/
def insertPair (pairs : List Pair) (q : Pair) : List Pair :=
  let (before, after) := pairs.span fun r => (L.cmp order r.lcm q.lcm).isLE
  before ++ q :: after

/-- The S-polynomial of monic tracked polynomials with LCM `m`. -/
def spoly (f g : Tracked) (m : Nat) : M Tracked := do
  let neg := A.coefficients.neg 1
  -- `x^a f - x^b g`, starting from the empty polynomial.
  let start ← record (.node .zero) 1
  let left ← step A order limits L ⟨{}, start⟩ 0 0 1 (m - f.poly.lead) f
  step A order limits L left 0 0 neg (m - g.poly.lead) g

/-- Buchberger's algorithm with the Gebauer–Möller pair update, followed by
interreduction. -/
def groebner (inputs : Array Tracked) : M (Array Tracked) := do
  let mut basis : Array Tracked := #[]
  let mut heads : Array Nat := #[]
  -- Whether a basis element still forms new pairs: an element whose leading
  -- monomial a later element's divides is superseded.
  let mut live : Array Bool := #[]
  let mut pairs : List Pair := []
  -- `pairs.length`, kept so that scans are charged before they run.
  let mut pending := 0
  let mut queue := inputs.toList
  let mut fuel := limits.work
  while true do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    -- Reduce the next input or S-polynomial.
    let next ← match queue with
      | f :: fs => do queue := fs; pure (some f)
      | [] => match pairs with
        | [] => pure none
        | q :: qs => do
          pairs := qs
          pending := pending - 1
          pure (some (← spoly A order limits L basis[q.left]! basis[q.right]! q.lcm))
    let some f := next | break
    let r ← reduce A order limits L basis heads f
    if r.poly.size == 0 then continue
    let r ← monic A limits r
    let h := r.poly.lead
    let k := basis.size
    -- Chain criterion against the new leading monomial.
    spend limits (pending + 1)
    pairs := pairs.filter fun q =>
      !(L.divides h q.lcm &&
        q.lcm != L.lcm heads[q.left]! h &&
        q.lcm != L.lcm heads[q.right]! h)
    -- Counting the survivors costs no more than the filter just charged.
    pending := pairs.length
    -- New pairs `(i, k)` with their LCMs and whether the leading monomials
    -- are coprime.
    let mut fresh : Array (Nat × Nat × Bool) := #[]
    for i in [:k] do
      if live[i]! then
        let m := L.lcm heads[i]! h
        fresh := fresh.push (m, i, m == heads[i]! + h)
    spend limits (fresh.size * fresh.size + 1)
    -- Gebauer–Möller: in order, a pair survives if it is coprime or no later
    -- pair and no surviving earlier one has an LCM dividing its own; coprime
    -- survivors then need no reduction.
    let mut kept : Array (Nat × Nat × Bool) := #[]
    -- `survives[b]`: whether `fresh[b]` was kept.
    let mut survives := Array.replicate fresh.size false
    for a in [:fresh.size] do
      let (m, _, coprime) := fresh[a]!
      let covered := (List.range fresh.size).any fun b =>
        b != a && L.divides fresh[b]!.1 m && (b > a || survives[b]!)
      if coprime || !covered then
        kept := kept.push fresh[a]!
        survives := survives.set! a true
    for (m, i, coprime) in kept do
      if !coprime then
        spend limits (pending + 1)
        pairs := insertPair order L pairs ⟨i, k, m⟩
        pending := pending + 1
    live := (live.mapIdx fun i a => a && !L.divides h heads[i]!).push true
    basis := basis.push r
    heads := heads.push h
  -- Keep minimal leading monomials, then interreduce.
  let mut minimal : Array Tracked := #[]
  let mut minimalHeads : Array Nat := #[]
  for i in [:basis.size] do
    let redundant := (List.range basis.size).any fun j =>
      j != i && L.divides heads[j]! heads[i]! && (heads[j]! != heads[i]! || j < i)
    if !redundant then
      minimal := minimal.push basis[i]!
      minimalHeads := minimalHeads.push heads[i]!
  let mut reduced : Array Tracked := #[]
  for i in [:minimal.size] do
    let g := minimal[i]!
    let others := (minimal.toList.eraseIdx i).toArray
    let otherHeads := (minimalHeads.toList.eraseIdx i).toArray
    if g.poly.size == 0 then throw .internal
    -- Reduce the tail; the leading term is unchanged.
    let mut keys := #[g.poly.keys[0]!]
    let mut coeffs := #[g.poly.coeffs[0]!]
    let mut active := g
    let mut start := 1
    let mut steps := limits.work
    while start < active.poly.size do
      if steps = 0 then throw .exhausted
      steps := steps - 1
      spend limits (others.size + 1)
      let t := active.poly.keys[start]!
      match divisor L otherHeads t with
      | some j =>
        active ← step A order limits L active (keys.size - start) start
          (A.coefficients.neg active.poly.coeffs[start]!) (t - otherHeads[j]!) others[j]!
        start := 0
      | none =>
        keys := keys.push t
        coeffs := coeffs.push active.poly.coeffs[start]!
        start := start + 1
    reduced := reduced.push ⟨⟨keys, coeffs⟩, active.node⟩
  return reduced.qsort fun a b => L.cmp order a.poly.lead b.poly.lead == .gt

/-- Division of `f` by monic or nonmonic `divisors`: quotients and remainder,
all in decreasing order. -/
def divide (divisors : Array Poly) (f : Poly) : M (Array Poly × Poly) := do
  let C := A.coefficients
  let heads := divisors.map (·.lead)
  let mut quotients : Array Poly := Array.replicate divisors.size {}
  let mut active := f
  let mut start := 0
  let mut keys : Array Nat := #[]
  let mut coeffs : Array Nat := #[]
  let mut fuel := limits.work
  while start < active.size do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    spend limits (divisors.size + 1)
    let t := active.keys[start]!
    let tc := active.coeffs[start]!
    match divisors.findIdx? fun g => g.size != 0 && L.divides g.lead t with
    | some i =>
      let g := divisors[i]!
      -- Basis divisors are monic, so the inverse is needed only otherwise.
      let lc := g.coeffs[0]!
      let c := if lc == 1 then tc else C.mul tc (A.inv lc)
      let e := t - heads[i]!
      spend limits (active.size - start + g.size)
      quotients := quotients.modify i fun q => ⟨q.keys.push e, q.coeffs.push c⟩
      active ← axpy A order L active start (C.neg c) e g
      start := 0
    | none =>
      keys := keys.push t
      coeffs := coeffs.push tc
      start := start + 1
  return (quotients, ⟨keys, coeffs⟩)

/-- Unpack into the descending-lex certificate storage. -/
def toCertificate (f : Poly) : Certificate.Polynomial :=
  let terms := (List.range f.size).map fun i => (L.unpack f.keys[i]!, f.coeffs[i]!)
  match order with
  | .lex => terms
  | _ => terms.mergeSort fun a b => (Hex.MvPoly.Kernel.expCmp a.1 b.1).isGE

/-- Pack a canonical code list into computation order, raising `Error.width`
when an exponent does not fit the layout. -/
def ofCertificate (f : Certificate.Polynomial) : M Poly := do
  let mut terms : Array (Nat × Nat) := Array.emptyWithCapacity f.length
  for t in f do
    let some k := L.pack t.1 | throw .width
    terms := terms.push (k, t.2)
  let sorted := terms.qsort fun a b => L.cmp order a.1 b.1 == .gt
  return ⟨sorted.map (·.1), sorted.map (·.2)⟩

/-- The initial layout for exponents up to `bound`: fields of at least two
bits more than `bound` needs, and wide enough that `n` fields and the degree
fit a machine word when possible. -/
def initialLayout (n bound : Nat) : Layout :=
  let width := max (bound.log2 + 3) (max 4 (56 / max n 1))
  Layout.make n width (order == .grevlex)

/-- Largest exponent of the polynomials. -/
def maxExponent (polys : Array Certificate.Polynomial) : Nat :=
  polys.foldl (fun m f => f.foldl (fun m t => t.1.foldl max m) m) 0

/-- Run `body` with packed layouts, starting from `initialLayout` and doubling
the field width whenever an exponent outgrows it. A retry keeps the work
already charged and discards the derivation recorded by the failed attempt. -/
def withLayout (n bound : Nat) (body : Layout → M α) : M α := do
  let saved ← get
  let mut layout := initialLayout order n bound
  for _ in [:64] do
    try
      return ← body layout
    catch e =>
      if e != .width then throw e
      modify fun s => { saved with work := s.work }
      layout := Layout.make n (2 * layout.width) layout.reverse
  throw .internal

/-- Keep exactly the recorded nodes reachable from `roots`, renumbered in
order, with the replay work of the kept nodes. Reductions to zero and other
abandoned work leave unreachable nodes, which independent replay would
otherwise evaluate. A reference to the current or a later node is an internal
failure. -/
def prune (nodes : Array Record) (costs : Array Nat) (roots : Array Nat) :
    M (List Node × Array Nat × Nat) := do
  spend limits (2 * nodes.size + roots.size + 1)
  let mut reachable := Array.replicate nodes.size false
  for root in roots do
    if root ≥ nodes.size then throw .internal
    reachable := reachable.set! root true
  for offset in [:nodes.size] do
    let index := nodes.size - 1 - offset
    if reachable[index]! then
      match nodes[index]! with
      | .node .zero | .node (.generator _) => pure ()
      | .node (.scale _ source) | .node (.multiply _ source) | .monomial _ _ source =>
        if source ≥ index then throw .internal
        reachable := reachable.set! source true
      | .node (.add left right) =>
        if left ≥ index || right ≥ index then throw .internal
        reachable := (reachable.set! left true).set! right true
  let mut mapping := Array.replicate nodes.size 0
  let mut kept : Array Node := #[]
  let mut replay := 0
  for index in [:nodes.size] do
    if reachable[index]! then
      let node := match nodes[index]! with
        | .node .zero => Node.zero
        | .node (.generator i) => .generator i
        | .node (.scale c source) => .scale c mapping[source]!
        | .node (.multiply factor source) => .multiply factor mapping[source]!
        | .node (.add left right) => .add mapping[left]! mapping[right]!
        | .monomial e c source => .multiply [(L.unpack e, c)] mapping[source]!
      mapping := mapping.set! index kept.size
      kept := kept.push node
      replay := replay + costs[index]!
  return (kept.toList, roots.map (mapping[·]!), replay)

/-- The certificate node of a record, without renumbering. -/
def emit : Record → Node
  | .node node => node
  | .monomial e c source => .multiply [(L.unpack e, c)] source

/-- Validate canonical code lists. -/
def validate (n : Nat) (generators : Array Certificate.Polynomial) : M Unit := do
  for i in [:generators.size] do
    spend limits (generators[i]!.length + 1)
    if !A.coefficients.isCanonical n generators[i]! then throw (.invalid i)

/-- Shared derivation of `Σ qᵢ basisᵢ` with the basis as derivation inputs. -/
def combination (basis : Array Poly) (quotients : Array Poly) : M Nat := do
  let mut root ← record (.node .zero) 1
  let mut size := 0
  for i in [:quotients.size] do
    let q := quotients[i]!
    if q.size != 0 then
      let g := (basis[i]?).getD {}
      let source ← record (.node (.generator i)) (1 + g.size)
      let width := L.variables + 1
      let product ← record (.node (.multiply (toCertificate order L q) source))
        ((q.size + 1) * width + productCost q.size g.size)
      root ← record (.node (.add root product)) (1 + 2 * (size + q.size * g.size))
      size := size + q.size * g.size
  return root

/-- Unchecked candidate and complete certificate data. -/
structure Produced where
  basis : Array Certificate.Polynomial
  certificate : Certificate.Basis
  /-- Replay work of the forward derivation alone, and of the whole check. -/
  forwardReplay : Nat
  replay : Nat

/-- Packed generators in computation order and their tracked reduced basis,
whose derivation nodes are the current state. -/
def reducedBasis (generators : Array Certificate.Polynomial) :
    M (Array Poly × Array Tracked) := do
  let mut inputs := #[]
  let mut tracked := #[]
  for i in [:generators.size] do
    let f ← ofCertificate order L generators[i]!
    inputs := inputs.push f
    tracked := tracked.push ⟨f, ← record (.node (.generator i)) (1 + f.size)⟩
  return (inputs, ← groebner A order limits L tracked)

/-- Sparse S-pair justifications for a monic reduced basis, given packed and in
certificate storage. Pairs are visited in increasing LCM order. Coprime pairs
need no entry; a pair is justified by the chain criterion when some middle
element's leading monomial divides its LCM and both of its pairs are already
justified; otherwise division of its S-polynomial by the basis gives a sparse
quotient row, every product of which lies below the pair LCM. The entries
remain untrusted until `Setting.checkBasis` replays them. -/
def pairWitnesses (basis : Array Poly) : M (List Certificate.Pair) := do
  let s := basis.size
  let heads := basis.map (·.lead)
  if basis.any (·.size == 0) then throw .internal
  spend limits (s * s + 1)
  let mut candidates : Array (Nat × Nat × Nat) := #[]
  for i in [:s] do
    for j in [i+1:s] do
      if !L.coprime heads[i]! heads[j]! then
        candidates := candidates.push (L.lcm heads[i]! heads[j]!, i, j)
  spend limits ((candidates.size + 1) * (candidates.size.log2 + 1))
  let sorted := candidates.qsort fun a b => L.cmp order a.1 b.1 == .lt
  let mut table := Array.replicate (s * s) false
  let mut pairs : Array Certificate.Pair := Array.emptyWithCapacity candidates.size
  let neg := A.coefficients.neg 1
  for (l, i, j) in sorted do
    spend limits (s + 1)
    let mut middle := none
    for k in [:s] do
      if k != i && k != j && L.divides heads[k]! l &&
          (table[i*s+k]! || L.coprime heads[i]! heads[k]!) &&
          (table[k*s+j]! || L.coprime heads[k]! heads[j]!) then
        middle := some k
        break
    match middle with
    | some k => pairs := pairs.push (.chain i j k)
    | none =>
      let left ← axpy A order L {} 0 1 (l - heads[i]!) basis[i]!
      let f ← axpy A order L left 0 neg (l - heads[j]!) basis[j]!
      spend limits (f.size + 1)
      let (quotients, remainder) ← divide A order limits L basis f
      if remainder.size != 0 then throw .internal
      let mut sparse : List (Nat × Certificate.Polynomial) := []
      for k' in [:s] do
        let k := s - 1 - k'
        if quotients[k]!.size != 0 then
          sparse := (k, toCertificate order L quotients[k]!) :: sparse
      pairs := pairs.push (.reduce i j sparse)
    table := (table.set! (i*s+j) true).set! (j*s+i) true
  return pairs.toList

/-- Work of validating `f` as a canonical code list in `n` variables. -/
def canonicalCost (n : Nat) (f : Certificate.Polynomial) : Nat := (f.length + 1) * (n + 1)

/-- Charge comparison of every containment target with its root. -/
def chargeRoots (n : Nat) (targets : Array Certificate.Polynomial) : M Unit :=
  spend limits (2 * targets.foldl (fun k f => k + canonicalCost n f) 1)

/-- Charge the shape check and replay of the sparse S-pair witnesses before
the checker runs: the
S-polynomial, every quotient product and their merged sum for each quotient
row, and a bounded scan for each chain entry. -/
def chargePairs (n : Nat) (basis : Array Certificate.Polynomial)
    (pairs : List Certificate.Pair) : M Unit := do
  let s := basis.size
  let size := fun (k : Nat) => ((basis[k]?).map List.length).getD 0
  let widest := basis.foldl (fun k f => max k f.length) 0
  spend limits ((s * s + 1) * (widest + 1) * (n + 1))
  for pair in pairs do
    match pair with
    | .chain .. => spend limits (8 * (n + 1))
    | .reduce i j quotients =>
      let mut cost := productCost 1 (size i) + productCost 1 (size j) +
        2 * (size i + size j) + 4 * (n + 1)
      -- The checker sums the product rows with a left fold, so each row is
      -- merged with the sum of the rows before it.
      let mut products := 0
      for (k, q) in quotients do
        cost := cost + canonicalCost n q + productCost q.length (size k)
        products := products + q.length * size k
        cost := cost + 1 + 2 * products
      spend limits (cost + products * (quotients.length.log2 + 1))

/-- Charge the parts of `Setting.checkBasis` that are not node replay: the
canonical checks and root comparisons of both containments and the pairs. -/
def chargeChecks (n : Nat) (generators basis : Array Certificate.Polynomial)
    (pairs : List Certificate.Pair) : M Unit := do
  chargeRoots limits n basis
  chargeRoots limits n generators
  chargePairs limits n basis pairs

/-- Charge the independent division check: canonical inputs, every quotient
product, the merged reconstruction and the irreducibility scan. -/
def chargeDivision (n : Nat) (divisors : Array Certificate.Polynomial)
    (dividend : Certificate.Polynomial) (division : Certificate.Division) : M Unit := do
  let mut cost := canonicalCost n dividend + canonicalCost n division.remainder +
    division.remainder.length * (divisors.size + 1) * (n + 1)
  let mut products := 0
  for i in [:divisors.size] do
    let d := divisors[i]!
    let q := (division.quotients[i]?).getD []
    cost := cost + canonicalCost n d + canonicalCost n q + productCost q.length d.length
    products := products + q.length * d.length
    -- Left-fold summation merges each row with the sum before it, after
    -- measuring both.
    cost := cost + 1 + 2 * products
  spend limits (cost + products * (divisors.size.log2 + 1))

/-- Compute a reduced basis and its complete certificate in one layout. -/
def produceIn (n : Nat) (generators : Array Certificate.Polynomial) : M Produced := do
  let (inputs, reduced) ← reducedBasis A order limits L generators
  let s ← get
  let (nodes, roots, forwardReplay) ← prune limits L s.nodes s.costs (reduced.map (·.node))
  let forward : Certificate.Containment := ⟨nodes, roots⟩
  let basis := reduced.map (·.poly)
  let polynomials := basis.map (toCertificate order L)
  -- Cofactors of every generator in the basis.
  modify fun s => { s with nodes := #[], costs := #[], replay := forwardReplay }
  let mut roots := #[]
  for f in inputs do
    let (quotients, remainder) ← divide A order limits L basis f
    if remainder.size != 0 then throw .internal
    roots := roots.push (← combination order L basis quotients)
  let backward : Certificate.Containment := ⟨(← get).nodes.toList.map (emit L), roots⟩
  let pairs ← pairWitnesses A order limits L basis
  -- Independent replay shares the same allowance and is charged before it runs.
  let start := (← get).work
  spend limits (← get).replay
  chargeChecks limits n generators polynomials pairs
  return ⟨polynomials, ⟨forward, backward, pairs⟩, forwardReplay, (← get).work - start⟩

/-- Compute a reduced basis and its complete certificate. -/
def produce (n : Nat) (generators : Array Certificate.Polynomial) : M Produced := do
  validate A limits n generators
  withLayout order n (maxExponent generators) fun L => produceIn A order limits L n generators

/-- The unchecked reduced basis in certificate storage. -/
def candidate (n : Nat) (generators : Array Certificate.Polynomial) :
    M (Array Certificate.Polynomial) := do
  validate A limits n generators
  withLayout order n (maxExponent generators) fun L => do
    let (_, reduced) ← reducedBasis A order limits L generators
    return reduced.map (toCertificate order L ·.poly)

end Extension

namespace Adapter

open Extension

/-- A reduced basis accepted by the independent complete-certificate check,
tied to the adapter, variables, order and original generators. -/
structure Basis (A : Adapter) (n : Nat) (order : TermOrder)
    (generators : Array Certificate.Polynomial) where
  polynomials : Array Certificate.Polynomial
  certificate : Certificate.Basis
  accepted : (A.setting n order).checkBasis generators polynomials certificate = true
  /-- Replay work of the forward derivation, charged again when a membership
  witness reuses it. -/
  forwardReplay : Nat := 0
  /-- Work of the complete check, charged again by a nonmembership witness. -/
  replay : Nat := 0

/-- Outcome of a checked generic computation. -/
inductive Result (A : Adapter) (n : Nat) (order : TermOrder)
    (generators : Array Certificate.Polynomial) where
  /-- Certified reduced basis and consumed work. -/
  | success (basis : Basis A n order generators) (work : Nat)
  /-- Input polynomial `index` is not a canonical code list. -/
  | invalid (index : Nat)
  /-- The supplied candidate differs from the reduced basis, or replay failed. -/
  | rejected (work : Nat)
  /-- The work allowance was consumed. -/
  | exhausted (work : Nat)
  /-- An internal invariant failed; no result is claimed. -/
  | internal (work : Nat)

variable (A : Adapter) (n : Nat) (order : TermOrder) (limits : Extension.Limits)

/-- Unchecked reduced-basis candidate over the adapter's field. No certificate
is built or replayed; use `basisWith` or `certifyWith` for a checked result. -/
def computeWith (generators : Array Certificate.Polynomial) :
    Except Extension.Error (Array Certificate.Polynomial) :=
  match (candidate A order limits n generators).run.run { recording := false } with
  | (.ok basis, _) => .ok basis
  | (.error e, _) => .error e

/-- Classify a production run, accepting only certified results. -/
def classify {generators : Array Certificate.Polynomial}
    (expected : Option (Array Certificate.Polynomial)) :
    Except Extension.Error Produced × Extension.State → Result A n order generators
  | (.ok value, s) =>
    if expected.all (· == value.basis) then
      if h : (A.setting n order).checkBasis generators value.basis value.certificate = true then
        .success ⟨value.basis, value.certificate, h, value.forwardReplay, value.replay⟩ s.work
      else .rejected s.work
    else .rejected s.work
  | (.error (.invalid i), _) => .invalid i
  | (.error .exhausted, s) => .exhausted s.work
  | (.error .internal, s) => .internal s.work
  | (.error .width, s) => .internal s.work

/-- Compute and independently certify the reduced basis of canonical code
generators in descending lex storage. -/
def basisWith (generators : Array Certificate.Polynomial) : Result A n order generators :=
  classify A n order none ((produce A order limits n generators).run.run {})

/-- Certify an explicit candidate against the original generators. The
candidate is validated, compared with the computed reduced basis and accepted
only through complete certificate replay. Validation and production share one
work allowance. -/
def certifyWith (generators candidate : Array Certificate.Polynomial) :
    Result A n order generators :=
  match (validate A limits n candidate).run.run {} with
  | (.error (.invalid _), s) => .rejected s.work
  | (.error .exhausted, s) => .exhausted s.work
  | (.error .internal, s) => .internal s.work
  | (.error .width, s) => .internal s.work
  | (.ok _, s) => classify A n order (some candidate)
      ((produce A order limits n generators).run.run { work := s.work })

/-- A classified success with an expected basis returns exactly that basis. -/
theorem classify_candidate {generators candidate : Array Certificate.Polynomial}
    {run : Except Extension.Error Produced × Extension.State}
    {basis : Basis A n order generators} {work : Nat}
    (h : classify A n order (some candidate) run = .success basis work) :
    basis.polynomials = candidate := by
  unfold classify at h
  split at h
  · rename_i value s
    split at h
    · rename_i hall
      split at h
      · cases h
        simp only [Option.all_some, beq_iff_eq] at hall
        exact hall.symm
      · cases h
    · cases h
  all_goals cases h

/-- Successful certification accepts exactly the supplied candidate. -/
theorem certifyWith_candidate {generators candidate : Array Certificate.Polynomial}
    {basis : Basis A n order generators} {work : Nat}
    (h : certifyWith A n order limits generators candidate = .success basis work) :
    basis.polynomials = candidate := by
  unfold certifyWith at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · exact classify_candidate A n order h

/-- Division data accepted by the independent division check. -/
structure Division (A : Adapter) (n : Nat) (order : TermOrder)
    (divisors : Array Certificate.Polynomial) (dividend : Certificate.Polynomial) where
  value : Certificate.Division
  accepted : Certificate.checkDivision A.coefficients n order divisors dividend value = true

/-- Division data for `dividend` by `divisors`, with the independent division
check charged to the same allowance. -/
def divideAction (divisors : Array Certificate.Polynomial) (dividend : Certificate.Polynomial) :
    M Certificate.Division := do
  validate A limits n #[dividend]
  let value ← withLayout order n (maxExponent (divisors.push dividend)) fun L => do
    let f ← ofCertificate order L dividend
    let ds ← divisors.mapM (ofCertificate order L)
    let (quotients, remainder) ← divide A order limits L ds f
    return (⟨quotients.map (toCertificate order L), toCertificate order L remainder⟩ :
      Certificate.Division)
  chargeDivision limits n divisors dividend value
  return value

/-- Divide by the polynomials of a certified basis. The result is accepted only
after independent reconstruction, degree and irreducibility checks; then its
remainder is the normal form. -/
def divideWith {generators : Array Certificate.Polynomial} (basis : Basis A n order generators)
    (dividend : Certificate.Polynomial) :
    Except Extension.Error (Division A n order basis.polynomials dividend) :=
  match (divideAction A n order limits basis.polynomials dividend).run.run {} with
  | (.error e, _) => .error e
  | (.ok value, _) =>
    if h : Certificate.checkDivision A.coefficients n order basis.polynomials dividend value = true then
      .ok ⟨value, h⟩
    else .error .internal

/-- A checked membership classification against a certified basis. -/
inductive Membership (A : Adapter) (n : Nat) (order : TermOrder)
    (generators : Array Certificate.Polynomial) (target : Certificate.Polynomial) where
  /-- Accepted positive certificate. -/
  | member (witness : Certificate.Member)
      (accepted : (A.setting n order).checkMember generators target witness = true)
  /-- Accepted negative certificate. -/
  | nonmember (witness : Certificate.Nonmember)
      (accepted : (A.setting n order).checkNonmember generators target witness = true)

/-- Decide ideal membership of a canonical target with a checked witness.
Division, its check and the replay of the witness share one allowance: a
positive answer replays the forward derivation and the division again, a
negative one the complete basis certificate and the division. -/
def memberWith {generators : Array Certificate.Polynomial} (basis : Basis A n order generators)
    (target : Certificate.Polynomial) :
    Except Extension.Error (Membership A n order generators target) := do
  let action : M Certificate.Division := do
    let value ← divideAction A n order limits basis.polynomials target
    chargeDivision limits n basis.polynomials target value
    if Hex.MvPoly.Kernel.isZero value.remainder then
      spend limits basis.forwardReplay
      chargeRoots limits n basis.polynomials
      -- The checker validates every original generator, including those
      -- the pruned derivation no longer cites.
      chargeRoots limits n generators
    else
      spend limits basis.replay
    return value
  let value ← match action.run.run {} with
    | (.error e, _) => throw e
    | (.ok value, _) => pure value
  if !Certificate.checkDivision A.coefficients n order basis.polynomials target value then
    throw .internal
  if Hex.MvPoly.Kernel.isZero value.remainder then
    let witness : Certificate.Member :=
      .combination ⟨basis.polynomials, basis.certificate.forward, value⟩
    if h : (A.setting n order).checkMember generators target witness = true then
      return .member witness h
    else throw .internal
  else
    let witness : Certificate.Nonmember := ⟨basis.polynomials, basis.certificate, value⟩
    if h : (A.setting n order).checkNonmember generators target witness = true then
      return .nonmember witness h
    else throw .internal

end Adapter
end Hex.Groebner
