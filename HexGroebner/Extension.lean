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
and the packed characteristic-two fields of `HexGF2`. Polynomials are term
lists in decreasing order for the selected monomial order. Pairs are
processed in increasing LCM order with the product and chain criteria, and
the result is interreduced and made monic.

Every successful result is certified: production records shared derivations
of each basis element from the generators, cofactors of each generator in the
basis and the sparse S-pair witnesses of the prime route (a quotient row
below the pair LCM or a chain-criterion reference for every pair whose leading
monomials are not coprime), and the independent `Setting.checkBasis` replay
must accept them. Candidates, division
results and membership witnesses use the same checkers as the prime route.
Work is bounded by an explicit allowance that also covers the independent
replay: each derivation node records its replay cost from the sizes of its
operands, and that cost, the pair witnesses and the division checks are
charged before the checker runs. Unchecked candidate production records no
derivation. Exhaustion is reported separately from invalid input and
rejection. -/

namespace Hex.Groebner
namespace Extension

open Certificate (Node)

/-- A term list in strictly decreasing computation order. -/
abbrev Poly := List (List Nat × Nat)

/-- Failure of a generic computation. -/
inductive Error where
  /-- Input polynomial `index` is not a canonical code list. -/
  | invalid (index : Nat)
  /-- The work allowance was consumed. -/
  | exhausted
  /-- An internal invariant failed; no result is claimed. -/
  | internal
  deriving BEq, Repr, Inhabited

/-- Work counter and shared derivation nodes. Unchecked candidate production
turns `recording` off, so it builds no derivation. -/
structure State where
  work : Nat := 0
  nodes : Array Node := #[]
  recording : Bool := true
  /-- Work the checker will spend replaying the recorded nodes, accumulated as
  they are recorded from the known sizes of their operands. -/
  replay : Nat := 0

/-- Bounded generic computation. -/
abbrev M := ExceptT Error (StateM State)

/-- Allowance for the generic route, in term operations. -/
structure Limits where
  work : Nat := 100000000
  deriving Repr, Inhabited

variable (A : Adapter) (order : TermOrder) (limits : Limits)

/-- Charge work before performing it. -/
def spend (amount : Nat) : M Unit := do
  let s ← get
  if s.work + amount > limits.work then throw .exhausted
  set { s with work := s.work + amount }

/-- Work of one code-list product of `a` and `b` terms with balanced merges. -/
def productCost (a b : Nat) : Nat := a * b * (a.log2 + 1) + a + b + 1

/-- Record a derivation node and return its index. `cost` is the work of
evaluating it during independent replay, from the sizes of its operands. -/
def record (node : Node) (cost : Nat) : M Nat := do
  let s ← get
  if !s.recording then return 0
  set { s with nodes := s.nodes.push node, replay := s.replay + cost }
  return s.nodes.size

/-- Comparison in the selected order. -/
@[inline] def cmp (a b : List Nat) : Ordering := Certificate.compare order a b

/-- Sort a code list into decreasing computation order. -/
def sortPoly (f : Certificate.Polynomial) : Poly :=
  f.mergeSort fun a b => (cmp order a.1 b.1).isGE

/-- Sort into the descending-lex certificate storage. -/
def toCertificate (f : Poly) : Certificate.Polynomial :=
  f.mergeSort fun a b => (Hex.MvPoly.Kernel.expCmp a.1 b.1).isGE

/-- `f + c * x^e * g` for terms in decreasing order. Exponent sums preserve
the order of `g`, so the result is one linear merge. -/
def axpy (f : Poly) (c : Nat) (e : List Nat) (g : Poly) : Poly := Id.run do
  let C := A.coefficients
  let g := g.filterMap fun t =>
    let d := C.mul c t.2
    if d == 0 then none else some (e.zipWith (· + ·) t.1, d)
  let mut out : Poly := []
  let mut a := f
  let mut b := g
  for _ in [:f.length + g.length] do
    match a, b with
    | [], _ => break
    | _, [] => break
    | s :: ss, t :: ts =>
      match cmp order s.1 t.1 with
      | .gt => out := s :: out; a := ss
      | .lt => out := t :: out; b := ts
      | .eq =>
        let d := C.add s.2 t.2
        if d != 0 then out := (s.1, d) :: out
        a := ss
        b := ts
  return out.reverse ++ a ++ b

/-- Exponent-wise divisibility. -/
@[inline] def divides (a b : List Nat) : Bool := Certificate.divides a b

/-- Exponent-wise quotient, for `a ∣ b`. -/
@[inline] def quotient (b a : List Nat) : List Nat := b.zipWith (· - ·) a

/-- Exponent-wise least common multiple. -/
@[inline] def lcm (a b : List Nat) : List Nat := a.zipWith max b

/-- A polynomial with its derivation node. -/
structure Tracked where
  poly : Poly
  node : Nat
  deriving Inhabited

/-- Record `f + c * x^e * g` as shared derivation nodes. -/
def step (f : Tracked) (c : Nat) (e : List Nat) (g : Tracked) : M Tracked := do
  spend limits (f.poly.length + g.poly.length + 1)
  let product ← record (.multiply [(e, c)] g.node) (2 * (e.length + 1) + productCost 1 g.poly.length)
  let node ← record (.add f.node product) (1 + 2 * (f.poly.length + g.poly.length))
  return ⟨axpy A order f.poly c e g.poly, node⟩

/-- Make a nonzero polynomial monic. -/
def monic (f : Tracked) : M Tracked := do
  match f.poly with
  | [] => return f
  | t :: _ =>
    if t.2 == 1 then return f
    spend limits f.poly.length
    let c := A.inv t.2
    let node ← record (.scale c f.node) (1 + f.poly.length)
    return ⟨f.poly.filterMap fun s =>
      let d := A.coefficients.mul c s.2
      if d == 0 then none else some (s.1, d), node⟩

/-- Fully reduce `f` by monic divisors, recording every step. Terms that no
leading monomial divides move into the remainder. -/
def reduce (divisors : Array Tracked) (f : Tracked) : M Tracked := do
  let neg := A.coefficients.neg
  let mut active := f
  let mut done : Poly := []
  let mut fuel := limits.work
  while true do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    match active.poly with
    | [] => break
    | t :: ts =>
      spend limits (divisors.size + 1)
      match divisors.find? (fun g => match g.poly with
          | [] => false
          | h :: _ => divides h.1 t.1) with
      | some g =>
        let h := g.poly.head!
        active ← step A order limits active (neg t.2) (quotient t.1 h.1) g
      | none =>
        done := t :: done
        active := { active with poly := ts }
  return { active with poly := done.reverse }

/-- Critical pair, ordered by its LCM. -/
structure Pair where
  left : Nat
  right : Nat
  lcm : List Nat
  deriving Inhabited

/-- Insert a pair keeping increasing LCM order, ties by insertion. -/
def insertPair (pairs : List Pair) (q : Pair) : List Pair :=
  let (before, after) := pairs.span fun r => (cmp order r.lcm q.lcm).isLE
  before ++ q :: after

/-- The S-polynomial of monic tracked polynomials. -/
def spoly (f g : Tracked) (m : List Nat) : M Tracked := do
  let one := 1
  let neg := A.coefficients.neg one
  let a := quotient m f.poly.head!.1
  let b := quotient m g.poly.head!.1
  -- `x^a f - x^b g`, starting from the empty polynomial.
  let start ← record .zero 1
  let left ← step A order limits ⟨[], start⟩ one a f
  step A order limits left neg b g

/-- Buchberger's algorithm with the product and chain criteria. -/
def groebner (inputs : Array Tracked) : M (Array Tracked) := do
  let mut basis : Array Tracked := #[]
  let mut pairs : List Pair := []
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
          let f := basis[q.left]!
          let g := basis[q.right]!
          pure (some (← spoly A order limits f g q.lcm))
    let some f := next | break
    let r ← reduce A order limits basis f
    if r.poly.isEmpty then continue
    let r ← monic A limits r
    let h := r.poly.head!.1
    let k := basis.size
    -- Chain criterion against the new leading monomial.
    pairs := pairs.filter fun q =>
      !(divides h q.lcm &&
        q.lcm != lcm basis[q.left]!.poly.head!.1 h &&
        q.lcm != lcm basis[q.right]!.poly.head!.1 h)
    for i in [:k] do
      match basis[i]!.poly with
      | [] => pure ()
      | g :: _ =>
        let m := lcm g.1 h
        spend limits 1
        -- Product criterion: coprime leading monomials need no pair.
        if m != g.1.zipWith (· + ·) h then
          pairs := insertPair order pairs ⟨i, k, m⟩
    basis := basis.push r
  -- Keep minimal leading monomials, then interreduce.
  let heads := basis.map fun g => g.poly.head!.1
  let mut minimal : Array Tracked := #[]
  for i in [:basis.size] do
    let redundant := (List.range basis.size).any fun j =>
      j != i && divides heads[j]! heads[i]! && (heads[j]! != heads[i]! || j < i)
    if !redundant then minimal := minimal.push basis[i]!
  let mut reduced : Array Tracked := #[]
  for i in [:minimal.size] do
    let g := minimal[i]!
    let others := (minimal.toList.eraseIdx i).toArray
    match g.poly with
    | [] => throw .internal
    | t :: ts =>
      let tail ← reduce A order limits others { g with poly := ts }
      -- The leading term is unchanged; rebuild `t + tail`.
      reduced := reduced.push ⟨t :: tail.poly, tail.node⟩
  return reduced.qsort fun a b => cmp order a.poly.head!.1 b.poly.head!.1 == .gt

/-- Division of `f` by monic `divisors`: quotients and remainder, both in
decreasing order. -/
def divide (divisors : Array Poly) (f : Poly) : M (Array Poly × Poly) := do
  let neg := A.coefficients.neg
  let mut quotients : Array Poly := Array.replicate divisors.size []
  let mut active := f
  let mut remainder : Poly := []
  let mut fuel := limits.work
  while true do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    match active with
    | [] => break
    | t :: ts =>
      spend limits (divisors.size + 1)
      match (List.range divisors.size).find? (fun i => match divisors[i]! with
          | [] => false
          | h :: _ => divides h.1 t.1) with
      | some i =>
        let h := divisors[i]!.head!
        -- Basis divisors are monic, so the inverse is needed only otherwise.
        let c := if h.2 == 1 then t.2 else A.coefficients.mul t.2 (A.inv h.2)
        let e := quotient t.1 h.1
        spend limits (active.length + divisors[i]!.length)
        quotients := quotients.modify i fun q => (e, c) :: q
        active := axpy A order active (neg c) e divisors[i]!
      | none =>
        remainder := t :: remainder
        active := ts
  return (quotients.map List.reverse, remainder.reverse)

/-- Validate canonical code lists and convert them to computation order. -/
def validate (n : Nat) (generators : Array Certificate.Polynomial) : M (Array Poly) := do
  let mut result := #[]
  for i in [:generators.size] do
    spend limits (generators[i]!.length + 1)
    if !A.coefficients.isCanonical n generators[i]! then throw (.invalid i)
    result := result.push (sortPoly order generators[i]!)
  return result

/-- Shared derivation of `Σ qᵢ basisᵢ` with the basis as derivation inputs. -/
def combination (basis : Array Poly) (quotients : Array Poly) : M Nat := do
  let mut root ← record .zero 1
  let mut size := 0
  for i in [:quotients.size] do
    let q := quotients[i]!
    if !q.isEmpty then
      let g := (basis[i]?).getD []
      let source ← record (.generator i) (1 + g.length)
      let width := ((q.head?.map (·.1.length)).getD 0) + 1
      let product ← record (.multiply (toCertificate q) source)
        ((q.length + 1) * width + productCost q.length g.length)
      root ← record (.add root product) (1 + 2 * (size + q.length * g.length))
      size := size + q.length * g.length
  return root

/-- Unchecked candidate and complete certificate data. -/
structure Produced where
  basis : Array Certificate.Polynomial
  certificate : Certificate.Basis
  /-- Replay work of the forward derivation alone, and of the whole check. -/
  forwardReplay : Nat
  replay : Nat

/-- Validated generators in computation order and their tracked reduced basis,
whose derivation nodes are the current state. -/
def reducedBasis (n : Nat) (generators : Array Certificate.Polynomial) :
    M (Array Poly × Array Tracked) := do
  let inputs ← validate A order limits n generators
  let mut tracked := #[]
  for i in [:inputs.size] do
    tracked := tracked.push ⟨inputs[i]!, ← record (.generator i) (1 + inputs[i]!.length)⟩
  return (inputs, ← groebner A order limits tracked)

/-- Sparse S-pair justifications for a monic reduced basis, given in
computation order and in certificate storage. Pairs are visited in increasing
LCM order. Coprime pairs need no entry; a pair is justified by the chain
criterion when some middle element's leading monomial divides its LCM and both
of its pairs are already justified; otherwise division of its S-polynomial by
the basis gives a sparse quotient row, every product of which lies below the
pair LCM. The entries remain untrusted until `Setting.checkBasis` replays them. -/
def pairWitnesses (basis : Array Poly) (polynomials : Array Certificate.Polynomial) :
    M (List Certificate.Pair) := do
  let s := basis.size
  let mut exps : Array (List Nat) := Array.emptyWithCapacity s
  for g in basis do
    match g with
    | [] => throw .internal
    | t :: _ => exps := exps.push t.1
  spend limits (s * s + 1)
  let mut candidates : Array (List Nat × Nat × Nat) := #[]
  for i in [:s] do
    for j in [i+1:s] do
      if !Certificate.coprime exps[i]! exps[j]! then
        candidates := candidates.push (lcm exps[i]! exps[j]!, i, j)
  spend limits ((candidates.size + 1) * (candidates.size.log2 + 1))
  let sorted := candidates.toList.mergeSort fun a b => cmp order a.1 b.1 != .gt
  let mut table := Array.replicate (s * s) false
  let mut pairs : Array Certificate.Pair := Array.emptyWithCapacity candidates.size
  for (l, i, j) in sorted do
    spend limits (s + 1)
    let mut middle := none
    for k in [:s] do
      if k != i && k != j && divides exps[k]! l &&
          (table[i*s+k]! || Certificate.coprime exps[i]! exps[k]!) &&
          (table[k*s+j]! || Certificate.coprime exps[k]! exps[j]!) then
        middle := some k
        break
    match middle with
    | some k => pairs := pairs.push (.chain i j k)
    | none =>
      let f := Certificate.sPolynomial A.coefficients order polynomials[i]! polynomials[j]!
      spend limits (f.length + 1)
      let (quotients, remainder) ← divide A order limits basis (sortPoly order f)
      if !remainder.isEmpty then throw .internal
      let mut sparse : List (Nat × Certificate.Polynomial) := []
      for k' in [:s] do
        let k := s - 1 - k'
        if !quotients[k]!.isEmpty then
          sparse := (k, toCertificate quotients[k]!) :: sparse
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
      let mut products := 0
      for (k, q) in quotients do
        cost := cost + canonicalCost n q + productCost q.length (size k)
        products := products + q.length * size k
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
  spend limits (cost + products * (divisors.size.log2 + 1))

/-- Compute a reduced basis and its complete certificate. -/
def produce (n : Nat) (generators : Array Certificate.Polynomial) : M Produced := do
  let (inputs, reduced) ← reducedBasis A order limits n generators
  let forward : Certificate.Containment := ⟨(← get).nodes.toList, reduced.map (·.node)⟩
  let forwardReplay := (← get).replay
  let basis := reduced.map (·.poly)
  let polynomials := basis.map toCertificate
  -- Cofactors of every generator in the basis.
  modify fun s => { s with nodes := #[] }
  let mut roots := #[]
  for f in inputs do
    let (quotients, remainder) ← divide A order limits basis f
    if !remainder.isEmpty then throw .internal
    roots := roots.push (← combination basis quotients)
  let backward : Certificate.Containment := ⟨(← get).nodes.toList, roots⟩
  let pairs ← pairWitnesses A order limits basis polynomials
  -- Independent replay shares the same allowance and is charged before it runs.
  let start := (← get).work
  spend limits (← get).replay
  chargeChecks limits n generators polynomials pairs
  return ⟨polynomials, ⟨forward, backward, pairs⟩, forwardReplay, (← get).work - start⟩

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
  match (reducedBasis A order limits n generators).run.run { recording := false } with
  | (.ok (_, reduced), _) => .ok (reduced.map (toCertificate ·.poly))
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
  match (validate A order limits n candidate).run.run {} with
  | (.error (.invalid _), s) => .rejected s.work
  | (.error .exhausted, s) => .exhausted s.work
  | (.error .internal, s) => .internal s.work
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
  let f ← validate A order limits n #[dividend]
  let (quotients, remainder) ← divide A order limits (divisors.map (sortPoly order)) f[0]!
  let value : Certificate.Division := ⟨quotients.map toCertificate, toCertificate remainder⟩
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
