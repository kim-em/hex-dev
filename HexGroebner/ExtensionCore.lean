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

/-! Packed polynomials and the shared machinery of the generic field-adapter
route: layouts, bounded work, derivation recording, single-term reduction
steps, the Gebauer–Möller pair update, interreduction and the Buchberger
producer. `HexGroebner.ExtensionF4` builds the F4 producer on the same
machinery, and `HexGroebner.Extension` the certificates and public
operations. -/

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

/-- Candidate producer of the generic route. -/
inductive Route where
  /-- One S-polynomial at a time, reduced by merges. -/
  | buchberger
  /-- Degree batches of pairs eliminated as Macaulay matrices. -/
  | f4
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Allowance for the generic route, in term operations, and an optional fixed
producer; by default the producer is chosen from the input size. -/
structure Limits where
  work : Nat := 100000000
  route : Option Route := none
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
  let C := A.fast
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
  let C := A.fast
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
  let neg := A.fast.neg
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
  let neg := A.fast.neg 1
  -- `x^a f - x^b g`, starting from the empty polynomial.
  let start ← record (.node .zero) 1
  let left ← step A order limits L ⟨{}, start⟩ 0 0 1 (m - f.poly.lead) f
  step A order limits L left 0 0 neg (m - g.poly.lead) g

/-- A basis under construction with its outstanding critical pairs. -/
structure Queue where
  basis : Array Tracked := #[]
  heads : Array Nat := #[]
  /-- Whether a basis element still forms new pairs: an element whose leading
  monomial a later element's divides is superseded. -/
  live : Array Bool := #[]
  /-- Pairs in increasing LCM order. -/
  pairs : List Pair := []
  /-- `pairs.length`, kept so that scans are charged before they run. -/
  pending : Nat := 0
  deriving Inhabited

/-- Add a monic polynomial to the basis with the Gebauer–Möller pair update. -/
def Queue.install (Q : Queue) (r : Tracked) : M Queue := do
  let h := r.poly.lead
  let k := Q.basis.size
  let heads := Q.heads
  -- Chain criterion against the new leading monomial.
  spend limits (Q.pending + 1)
  let mut pairs := Q.pairs.filter fun q =>
    !(L.divides h q.lcm &&
      q.lcm != L.lcm heads[q.left]! h &&
      q.lcm != L.lcm heads[q.right]! h)
  -- Counting the survivors costs no more than the filter just charged.
  let mut pending := pairs.length
  -- New pairs `(i, k)` with their LCMs and whether the leading monomials
  -- are coprime.
  let mut fresh : Array (Nat × Nat × Bool) := #[]
  for i in [:k] do
    if Q.live[i]! then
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
  return { basis := Q.basis.push r, heads := heads.push h, pairs, pending,
           live := (Q.live.mapIdx fun i a => a && !L.divides h heads[i]!).push true }

/-- Keep the elements with minimal leading monomials, reduce their tails by
each other and sort them in decreasing order of leading monomial. -/
def interreduce (basis : Array Tracked) (heads : Array Nat) : M (Array Tracked) := do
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
          (A.fast.neg active.poly.coeffs[start]!) (t - otherHeads[j]!) others[j]!
        start := 0
      | none =>
        keys := keys.push t
        coeffs := coeffs.push active.poly.coeffs[start]!
        start := start + 1
    reduced := reduced.push ⟨⟨keys, coeffs⟩, active.node⟩
  return reduced.qsort fun a b => L.cmp order a.poly.lead b.poly.lead == .gt

/-- Buchberger's algorithm with the Gebauer–Möller pair update, one
S-polynomial at a time, followed by interreduction. -/
def groebner (inputs : Array Tracked) : M (Array Tracked) := do
  let mut Q : Queue := {}
  let mut queue := inputs.toList
  let mut fuel := limits.work
  while true do
    if fuel = 0 then throw .exhausted
    fuel := fuel - 1
    -- Reduce the next input or S-polynomial.
    let next ← match queue with
      | f :: fs => do queue := fs; pure (some f)
      | [] => match Q.pairs with
        | [] => pure none
        | q :: qs => do
          let f := Q.basis[q.left]!
          let g := Q.basis[q.right]!
          Q := { Q with pairs := qs, pending := Q.pending - 1 }
          pure (some (← spoly A order limits L f g q.lcm))
    let some f := next | break
    let r ← reduce A order limits L Q.basis Q.heads f
    if r.poly.size == 0 then continue
    Q ← Q.install order limits L (← monic A limits r)
  interreduce A order limits L Q.basis Q.heads

end Extension
end Hex.Groebner
