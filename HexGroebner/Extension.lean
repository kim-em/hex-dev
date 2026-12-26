/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.ExtensionF4
public import HexGroebner.CodeF4
public import HexGroebner.CodeF4Traced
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
parallel array of coefficient codes.

The candidate comes from one of two producers (`Route`), both with the
Gebauer–Möller criteria and a final interreduction: F4
(`HexGroebner.ExtensionF4`), which eliminates degree batches of pairs as
Macaulay matrices, and, for small inputs, Buchberger's algorithm with one
S-polynomial at a time reduced by merges (`groebner`). `route` makes the
choice, `Limits.route` can fix it, and a certified basis reports it.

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

variable (A : Adapter) (order : TermOrder) (limits : Limits) (L : Layout)

/-- Division of `f` by monic or nonmonic `divisors`: quotients and remainder,
all in decreasing order. -/
def divide (divisors : Array Poly) (f : Poly) : M (Array Poly × Poly) := do
  let C := A.fast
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

/-- Shared derivation of `Σ qᵢ basisᵢ` with the basis as derivation inputs,
for sparse quotients `(i, qᵢ)` in increasing order of `i`. -/
def combination (basis : Array Poly) (quotients : Array (Nat × Poly)) : M Nat := do
  let mut root ← record (.node .zero) 1
  let mut size := 0
  for (i, q) in quotients do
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
  route : Route

/-- The producer for `generators` in `n` variables: `Limits.route` when it is
fixed, otherwise Buchberger's algorithm for inputs with at most four variables
and fewer than 40 generator terms over a field with table arithmetic, and F4
for all others. Adjacent timings of both producers on the benchmark corpus
place the crossover there (`HexGroebner/README.md`). -/
def route (n : Nat) (generators : Array Certificate.Polynomial) : Route :=
  limits.route.getD <|
    let terms := generators.foldl (fun k f => k + f.length) 0
    let tables := match A.kernel with
      | some (.table ..) => true
      | _ => false
    if tables && n ≤ 4 && terms < 40 then .buchberger else .f4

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
  match route A limits L.variables generators with
  | .buchberger => return (inputs, ← groebner A order limits L tracked)
  | .f4 => return (inputs, ← f4 A order limits L tracked)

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
  -- Chain entries, and the pairs whose S-polynomials are divided below.
  let mut entries : Array (Option (Nat × Nat × Nat)) := Array.emptyWithCapacity candidates.size
  let mut spolys : Array Poly := #[]
  let neg := A.fast.neg 1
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
    | some k => entries := entries.push (some (i, j, k))
    | none =>
      let left ← axpy A order L {} 0 1 (l - heads[i]!) basis[i]!
      let f ← axpy A order L left 0 neg (l - heads[j]!) basis[j]!
      spend limits (f.size + 1)
      entries := entries.push none
      spolys := spolys.push f
    table := (table.set! (i*s+j) true).set! (j*s+i) true
  let rows ← quotients A order limits L basis spolys
  let mut pairs : Array Certificate.Pair := Array.emptyWithCapacity candidates.size
  let mut next := 0
  for h : index in [:sorted.size] do
    let (_, i, j) := sorted[index]
    match entries[index]! with
    | some (i, j, k) => pairs := pairs.push (.chain i j k)
    | none =>
      let qs := rows[next]!
      next := next + 1
      pairs := pairs.push (.reduce i j (qs.toList.map fun (k, q) => (k, toCertificate order L q)))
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
  -- Term counts are read once: a basis element is addressed by many entries.
  let sizes := basis.map List.length
  let size := fun (k : Nat) => sizes.getD k 0
  let widest := sizes.foldl max 0
  spend limits ((s * s + 1) * (widest + 1) * (n + 1))
  for pair in pairs do
    match pair with
    | .chain .. => spend limits (8 * (n + 1))
    -- `pairWitnesses` writes no division entry.
    | .divide .. => throw .internal
    | .reduce i j quotients =>
      let mut cost := productCost 1 (size i) + productCost 1 (size j) +
        2 * (size i + size j) + 4 * (n + 1)
      -- The checker sums the product rows with a left fold, so each row is
      -- merged with the sum of the rows before it.
      let mut products := 0
      let mut entries := 0
      for (k, q) in quotients do
        let terms := q.length
        cost := cost + (terms + 1) * (n + 1) + productCost terms (size k)
        products := products + terms * size k
        cost := cost + 1 + 2 * products
        entries := entries + 1
      spend limits (cost + products * (entries.log2 + 1))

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

/-- The complete certificate of the reduced `basis` of `generators`, packed as
`inputs`, from its forward derivation: the recorded `nodes` with their replay
`costs` and the node of every basis element (`roots`). -/
def certify (n : Nat) (generators : Array Certificate.Polynomial) (inputs basis : Array Poly)
    (nodes : Array Record) (costs roots : Array Nat) : M Produced := do
  let (nodes, roots, forwardReplay) ← prune limits L nodes costs roots
  let forward : Certificate.Containment := ⟨nodes, roots⟩
  let polynomials := basis.map (toCertificate order L)
  -- Cofactors of every generator in the basis.
  modify fun s => { s with nodes := #[], costs := #[], replay := forwardReplay }
  let mut roots := #[]
  for qs in ← quotients A order limits L basis inputs do
    roots := roots.push (← combination order L basis qs)
  let backward : Certificate.Containment := ⟨(← get).nodes.toList.map (emit L), roots⟩
  let pairs ← pairWitnesses A order limits L basis
  -- Independent replay shares the same allowance and is charged before it runs.
  let start := (← get).work
  spend limits (← get).replay
  chargeChecks limits n generators polynomials pairs
  return ⟨polynomials, ⟨forward, backward, pairs⟩, forwardReplay, (← get).work - start,
    route A limits n generators⟩

/-- Compute a reduced basis and its complete certificate in one layout. -/
def produceIn (n : Nat) (generators : Array Certificate.Polynomial) : M Produced := do
  let (inputs, reduced) ← reducedBasis A order limits L generators
  let s ← get
  certify A order limits L n generators inputs (reduced.map (·.poly)) s.nodes s.costs
    (reduced.map (·.node))

/-- Compute a reduced basis and its complete certificate. Over the adapters of
`CodeF4.admits`, F4 and its derivation come from the prime route's symbolic
machinery (`HexGroebner.CodeF4Traced`); an exponent or identifier beyond its
representation falls back to the packed layouts here. -/
def produce (n : Nat) (generators : Array Certificate.Polynomial) : M Produced := do
  validate A limits n generators
  if CodeF4.admits A && route A limits n generators == .f4 then
    let (result, work) := CodeF4.Traced.run A n order (limits.work - (← get).work) generators
    match result with
    | .ok (basis, log, roots) =>
      spend limits work
      return ← withLayout order n (maxExponent generators) fun L => do
        let inputs ← generators.mapM (ofCertificate order L)
        let packed ← basis.mapM (ofCertificate order L)
        certify A order limits L n generators inputs packed log.nodes log.costs roots
    | .error (.representation _) => spend limits work
    | .error (.exhausted _) => throw .exhausted
    | .error _ => throw .internal
  withLayout order n (maxExponent generators) fun L => produceIn A order limits L n generators

/-- The unchecked reduced basis in certificate storage. Over the adapters of
`CodeF4.admits`, F4 runs on the prime route's symbolic machinery
(`HexGroebner.CodeF4`); an exponent or identifier beyond its representation
falls back to the packed layouts here. -/
def candidate (n : Nat) (generators : Array Certificate.Polynomial) :
    M (Array Certificate.Polynomial) := do
  validate A limits n generators
  if CodeF4.admits A && route A limits n generators == .f4 then
    let (result, work) := CodeF4.candidate A n order (limits.work - (← get).work) generators
    match result with
    | .ok basis => spend limits work; return basis
    | .error (.representation _) => spend limits work
    | .error (.exhausted _) => throw .exhausted
    | .error _ => throw .internal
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
  /-- The producer that computed the basis. -/
  route : Extension.Route := .f4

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
        .success ⟨value.basis, value.certificate, h, value.forwardReplay, value.replay,
          value.route⟩ s.work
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

/-- The unique normal form of `target` against a certified basis: the accepted
remainder of `divideWith`, sharing its allowance and checks. -/
def normalFormWith {generators : Array Certificate.Polynomial} (basis : Basis A n order generators)
    (target : Certificate.Polynomial) :
    Except Extension.Error (Division A n order basis.polynomials target) :=
  divideWith A n order limits basis target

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
