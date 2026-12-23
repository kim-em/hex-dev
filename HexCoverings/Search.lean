/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Projection
public import HexCoverings.Lifting

@[expose] public section

/-!
Model-constructing search by cylindrical algebraic coverings.

This is the conflict-driven covering search of Ábrahám, Davenport, England
and Kremer (JLAMP 2021), with Collins projection in place of McCallum's so
that each cell explanation rests only on the Collins delineability theorem.
At a sample prefix `s` of length `k` the search covers the real line of
`x_k` by cells. A cell is either a *conflict*, on which the formula is false
because every polynomial of a justification has invariant sign, or it carries
a covering of `x_{k+1}` found recursively over its sample. The recursive
covering is generalized to a cell by projecting the boundary polynomials of
its children (the *characterization*, `Budget.characterization`): by default
each of them alone and the pairs of `coveringPairs`, or with `.full` every
pair, the Collins projection of their union; the children's lower polynomials
are added to either. The search returns a
model at the first sample where the formula evaluates to true.

The search is untrusted. Its covering tree is the input to certificate
export; nothing here is a soundness claim.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

variable {n : Nat}

/-- One cell of a stack over a sample prefix: a section at a root, or an open
sector between consecutive roots (`none` is an infinite end). -/
inductive Cell where
  /-- The section at the root `root`. -/
  | section (root : RAN)
  /-- The open sector between `lo` and `hi`; `none` is an infinite end. -/
  | sector (lo hi : Option RAN)
  deriving Inhabited

namespace Cell

/-- Exact membership of a coordinate value. -/
def contains : Cell → RAN → Bool
  | .section r, x => x == r
  | .sector lo hi, x =>
    (lo.all fun l => decide (l < x)) && (hi.all fun h => decide (x < h))

/-- Finite endpoints. -/
def endpoints : Cell → List RAN
  | .section r => [r]
  | .sector lo hi => lo.toList ++ hi.toList

end Cell

/-- Search data for one cell over a sample prefix of length `k`. -/
structure CellInfo (n : Nat) where
  /-- Stack cell in coordinate `x_k`. -/
  cell : Cell
  /-- Value of `x_k` used to classify the cell. -/
  sample : RAN
  /-- Normalized polynomials with main variable `x_k` whose stack contains
  `cell`; their real roots over the prefix bound it. -/
  boundary : List (Poly n)
  /-- Normalized polynomials of level at most `k` that must be sign-invariant
  on the base cell. -/
  lower : List (Poly n)
  deriving Inhabited

/-- A covering tree: a conflict cell, or a cell with a covering of the next
coordinate over its sample. -/
inductive Tree (n : Nat) where
  /-- A cell on which the formula is false over the sample prefix. -/
  | conflict (info : CellInfo n)
  /-- A cell with covering trees of the next coordinate over its sample. -/
  | split (info : CellInfo n) (children : List (Tree n))
  deriving Inhabited

namespace Tree

/-- Cell data at the root of a subtree. -/
def info : Tree n → CellInfo n
  | .conflict i | .split i _ => i

/-- Number of cells in a forest. -/
partial def size (ts : List (Tree n)) : Nat :=
  ts.foldl (fun acc t => match t with
    | .conflict _ => acc + 1
    | .split _ cs => acc + 1 + size cs) 0

end Tree

/-- How the search generalizes a covering of `x_{k+1}` over a sample to a
cell of `x_k`. -/
inductive Characterization where
  /-- The Collins projection of the union of the children's boundary
  polynomials. -/
  | full
  /-- The covering characterization of Ábrahám, Davenport, England and
  Kremer, with Collins projections: see `coveringPairs`. Refutations of
  either characterization are certified by `Covering.checkRefutation`. -/
  | covering
  deriving Inhabited, Repr, BEq, DecidableEq

/-- The export guards and search options. A guard's decline in export returns `unknown`,
never `unsat`. -/
structure Budget where
  /-- The *uninterruptible-evaluation guard* on the degree of the field an exported sample with
  an irrational coordinate is evaluated in: the largest degree of its coordinates and, unless
  the others are read off or recovered in that coordinate's field, the product of their
  degrees. When the product exceeds the guard, the recovery is tried only up to `towerDegree`
  (`presentationWithin`). See `exportDegreeName`. -/
  exportDegree : Nat := 64
  /-- The *uninterruptible-evaluation guard* on the precision of an exported isolating
  interval: at most this many doublings from 8 bits. See `exportFuelName`. -/
  exportFuel : Nat := 12
  /-- The *uninterruptible-evaluation guard* on the dense coefficients of a projected
  polynomial (`Poly.denseSize`), checked on every projection before it is factored, in the
  search and in certificate export. See `projectionName`. -/
  projectionSize : Nat := projectionLimit
  /-- How to raise `projectionSize`, quoted in the decline. -/
  projectionRemedy : String := "a larger `Budget.projectionSize` raises it"
  /-- The characterization used to generalize coverings. -/
  characterization : Characterization := .covering
  /-- Whether the search tallies the formal Collins coefficient minors of its projection
  pairs (`pscWork`; the executable computes the coefficients from Brown runs) in
  `Stats.determinants` and `Stats.maxDeterminant`. Off by default, since the
  tally walks the reducta a second time; only the characterization report sets it, so its
  `List.eraseDups` (`reductaDegrees`, `collinsWork`) is not on the tactics' path. -/
  countWork : Bool := false
  deriving Inhabited, Repr

/-- The name reported when `Budget.exportDegree` declines. For a sample with an irrational
coordinate, the guard bounds the degree of the number field export works in. Export finds one
number field for a sample's coordinates (`presentationWithin`). When every coordinate is the
first coordinate of largest degree (`largest`) itself or rational, it reads the coordinates off in
the field of that coordinate (`trivialEntries?`) and searches no field. Otherwise, when every
coordinate's degree divides that coordinate's (`degreesDivide`) and, if the product of the
degrees exceeds the guard, that degree is at most `towerDegree`, it tries to recover the coordinates
in that field (`QAdjoin.ofAlgebraics?`); when they are not all there, and the product is within the
guard, it searches for a primitive element (`QAdjoin.common`). On the tactic path
(`exportSampleM`, through `presentationWithinM`) these run as `QAdjoin.ofAlgebraicsM` and
`QAdjoin.commonM`, which tick between their steps, but the work between two ticks runs without
checking heartbeats or cancellation. Its largest parts are compiled calls such as an
eliminant, root isolation with factorization, a conversion of a field element to an algebraic
number, a trace-pairing solve, and one composition, Euclidean division or embedding over the
field. The pure `exportSample` does not tick at all. The longest gap between ticks grows
steeply with the field degree. Observed on one CPU of a shared host, for the presentation of
the real roots of `x ^ a - 2` and `x ^ b - 3`
(field degree `a * b`), the longest gap between ticks of `presentationM` was 32 ms at degree 16
(`a = b = 4`), 2.2 s at 36 (`a = b = 6`), 68 s at 64 (`a = b = 8`) and 204 s at 75 (`a = 15`,
`b = 5`), of totals of 46 ms, 2.3 s, 68 s and 206 s; the pure `presentation` took 46 ms, 2.3 s,
68 s and 201 s. By its position among the ticks, the gap falls where `QAdjoin.commonM` isolates
and factors the eliminant of the candidate primitive element; at degrees 36 and 64 computing
that sum alone (`AlgebraicPoly.Common.add?`) takes as long. -/
def exportDegreeName : String := "sample field degree (uninterruptible-evaluation guard)"

/-- The name reported when `Budget.exportFuel` declines. Export refines an isolating interval
by doubling its precision from 8 bits until it isolates the root. One refinement, an
approximation of a real algebraic number and a root count on the box, is a single compiled
call that neither heartbeats nor cancellation stops, and its cost grows about threefold per
doubling: on one CPU, for the primitive generator of degree 64 above, 0.3 s at 4096 bits,
2.9 s at 16384 (the twelfth refinement) and 20 s at 65536. The intervals of every sample
measured there were isolating after the first refinement. Bracketing a coordinate among the
other roots of a polynomial over the prefix (`bracket`) refines its approximation at the same
precisions, so the same guard bounds it. -/
def exportFuelName : String := "isolation precision (uninterruptible-evaluation guard)"

/-- Search outcome: an exact model, a covering tree of the first coordinate,
or `unknown` with its reason. -/
inductive SearchOutcome (n : Nat) where
  /-- An exact model: one real algebraic value per variable. -/
  | sat (model : Array RAN)
  /-- Covering trees whose cells cover the line of the next coordinate over the current sample
  prefix (the first coordinate at the outermost search), each refuting the formula on its
  cell; empty for a closed formula that is false. -/
  | unsat (cover : List (Tree n))
  /-- Undecided, with the reason. -/
  | unknown (reason : String)
  deriving Inhabited

/-! # Three-valued evaluation with justifications -/

/-- Truth of a comparison at a sign. -/
def _root_.Hex.RealFormula.Cmp.holds : Cmp → Int → Bool
  | .eq, s => s == 0 | .ne, s => s != 0
  | .lt, s => s < 0 | .le, s => s ≤ 0
  | .gt, s => s > 0 | .ge, s => s ≥ 0

/-- Kleene value with the atoms' factors that justify it. -/
inductive KVal (n : Nat) where
  /-- True, justified by the factors `just`. -/
  | tt (just : List (Poly n))
  /-- False, justified by the factors `just`. -/
  | ff (just : List (Poly n))
  /-- Not decided at the sample. -/
  | unknown

/-- Maximum level of a justification. -/
def justLevel (j : List (Poly n)) : Nat := j.foldl (fun a p => max a (Poly.level p)) 0

/-- Prefer the justification with the lower level, then the shorter one. -/
def better (a b : List (Poly n)) : List (Poly n) :=
  let la := justLevel a
  let lb := justLevel b
  if la < lb then a else if lb < la then b
  else if a.length ≤ b.length then a else b

/-- Formula with each atom's factor set precomputed. -/
inductive Prepared (n : Nat) where
  /-- The atom `p cmp 0`, with the level of `p` and its nonconstant factors, normalized and
  without multiplicity. -/
  | atom (p : Poly n) (cmp : Cmp) (level : Nat) (factors : List (Poly n))
  /-- True. -/
  | tt
  /-- False. -/
  | ff
  /-- Negation. -/
  | not (p : Prepared n)
  /-- Conjunction. -/
  | and (p q : Prepared n)
  /-- Disjunction. -/
  | or (p q : Prepared n)
  /-- Biconditional. -/
  | iff (p q : Prepared n)
  deriving Inhabited

/-- Precompute levels and factors of every atom, running `tick` before each
factorization. -/
def prepareM {m : Type → Type} [Monad m] [Factorizer m] (tick : m Unit) : QF n → m (Prepared n)
  | .atom a => do tick; pure (.atom a.p a.cmp (Poly.level a.p) (← Factorizer.factors tick a.p))
  | .tt => pure .tt | .ff => pure .ff
  | .not p => do return .not (← prepareM tick p)
  | .and p q => do return .and (← prepareM tick p) (← prepareM tick q)
  | .or p q => do return .or (← prepareM tick p) (← prepareM tick q)
  | .iff p q => do return .iff (← prepareM tick p) (← prepareM tick q)

/-- Precompute levels and factors of every atom. -/
def prepare (φ : QF n) : Prepared n := Id.run (prepareM (pure ()) φ)

/-- Three-valued evaluation at a sample of length `t.size`, running `tick`
before each atom's sign. Atoms of level above the sample length are unknown. -/
def evalKM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (t : Array RAN) :
    Prepared n → m (KVal n)
  | .atom p c l fs => do
    if l ≤ t.size then
      tick
      return if c.holds (← Sample.signM tick t p) then .tt fs else .ff fs
    else return .unknown
  | .tt => pure (.tt []) | .ff => pure (.ff [])
  | .not p => do
    return match ← evalKM tick t p with
    | .tt j => .ff j | .ff j => .tt j | .unknown => .unknown
  | .and p q => do
    let a ← evalKM tick t p
    let b ← evalKM tick t q
    return match a, b with
    | .ff a, .ff b => .ff (better a b)
    | .ff a, _ | _, .ff a => .ff a
    | .tt a, .tt b => .tt (union a b)
    | _, _ => .unknown
  | .or p q => do
    let a ← evalKM tick t p
    let b ← evalKM tick t q
    return match a, b with
    | .tt a, .tt b => .tt (better a b)
    | .tt a, _ | _, .tt a => .tt a
    | .ff a, .ff b => .ff (union a b)
    | _, _ => .unknown
  | .iff p q => do
    -- Both sides decide a biconditional, so each verdict cites both explanations, in the
    -- order the `(¬p ∨ q) ∧ (¬q ∨ p)` expansion would cite them.
    let a ← evalKM tick t p
    let b ← evalKM tick t q
    return match a, b with
    | .tt a, .tt b => .tt (union b a)
    | .tt a, .ff b => .ff (union a b)
    | .ff a, .tt b => .ff (union b a)
    | .ff a, .ff b => .tt (union a b)
    | _, _ => .unknown

/-- Three-valued evaluation at a sample of length `t.size`. Atoms of level
above the sample length are unknown. -/
def evalK (t : Array RAN) (φ : Prepared n) : KVal n := Id.run (evalKM (pure ()) t φ)

/-- Exact truth value of a formula at a full sample. -/
def holdsAt (t : Array RAN) : QF n → Bool
  | .atom a => a.cmp.holds (Sample.sign t a.p)
  | .tt => true | .ff => false
  | .not p => !holdsAt t p
  | .and p q => holdsAt t p && holdsAt t q
  | .or p q => holdsAt t p || holdsAt t q
  | .iff p q =>
    let a := holdsAt t p
    let b := holdsAt t q
    (!a || b) && (!b || a)

/-- Ticked twin of `holdsAt`, deciding each atom's sign with `Sample.signM tick`. -/
def holdsAtM {m : Type → Type} [Monad m] (tick : m Unit) (t : Array RAN) : QF n → m Bool
  | .atom a => return a.cmp.holds (← Sample.signM tick t a.p)
  | .tt => pure true | .ff => pure false
  | .not p => return !(← holdsAtM tick t p)
  | .and p q => do if ← holdsAtM tick t p then holdsAtM tick t q else return false
  | .or p q => do if ← holdsAtM tick t p then return true else holdsAtM tick t q
  | .iff p q => do
    let a ← holdsAtM tick t p
    let b ← holdsAtM tick t q
    return (!a || b) && (!b || a)

/-- `holdsAtM` with a trivial tick in `Id` is `holdsAt`. -/
theorem holdsAtM_id (t : Array RAN) : ∀ φ : QF n, Id.run (holdsAtM (pure ()) t φ) = holdsAt t φ
  | .atom a => by simp only [holdsAtM, holdsAt, Id.run_bind, Id.run_pure, Sample.signM_id]
  | .tt => rfl
  | .ff => rfl
  | .not p => by simp only [holdsAtM, holdsAt, Id.run_bind, Id.run_pure, holdsAtM_id t p]
  | .and p q => by
    simp only [holdsAtM, holdsAt, Id.run_bind, holdsAtM_id t p]
    cases holdsAt t p <;> simp [holdsAtM_id t q]
  | .or p q => by
    simp only [holdsAtM, holdsAt, Id.run_bind, holdsAtM_id t p]
    cases holdsAt t p <;> simp [holdsAtM_id t q]
  | .iff p q => by
    simp only [holdsAtM, holdsAt, Id.run_bind, Id.run_pure, holdsAtM_id t p, holdsAtM_id t q]

/-- A top-level conjunct atom with its precomputed level and factors. -/
structure Conjunct (n : Nat) where
  /-- The atom's polynomial. -/
  p : Poly n
  /-- The comparison of `p` with zero. -/
  cmp : Cmp
  /-- The level of `p` (`Poly.level p`). -/
  level : Nat
  /-- The nonconstant factors of `p`, normalized and without multiplicity. -/
  factors : List (Poly n)

/-- The top-level conjuncts of a prepared formula that are atoms, left to right: descend
through `and` nodes and skip every other non-atomic formula. -/
def Prepared.conjuncts (φ : Prepared n) : List (Conjunct n) := go φ []
where
  /-- `go φ acc` is the top-level conjunct atoms of `φ`, left to right, followed by `acc`. -/
  go : Prepared n → List (Conjunct n) → List (Conjunct n)
    | .atom p c l fs, acc => ⟨p, c, l, fs⟩ :: acc
    | .and p q, acc => go p (go q acc)
    | _, acc => acc

/-! # Cells and coverage -/

/-- The cell of the stack of `ps` over `s` containing `x`, running `tick`
before each root isolation. -/
def cellAroundM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (s : Array RAN) (ps : List (Poly n))
    (x : RAN) : m Cell := do
  let mut lo : Option RAN := none
  let mut hi : Option RAN := none
  for p in ps do
    tick
    for r in (← rootsOverM tick s p) do
      match compare r x with
      | .eq => return .section x
      | .lt => lo := some (match lo with | none => r | some l => if l < r then r else l)
      | .gt => hi := some (match hi with | none => r | some h => if r < h then r else h)
  return .sector lo hi

/-- Sorted distinct finite endpoints of a set of cells. -/
def sortedEndpoints (cells : List Cell) : Array RAN :=
  let all := cells.flatMap Cell.endpoints
  let sorted := all.mergeSort fun a b => decide (a ≤ b)
  sorted.foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]

/-- The index of `r` in the sorted distinct endpoints `es`, by binary search with exact
comparison; `none` when `r` is not one of them. -/
def endpointRank (es : Array RAN) (r : RAN) : Option Nat := go 0 es.size (es.size + 1)
where
  /-- Search `[lo, hi)`; the fuel exceeds the number of halvings. -/
  go (lo hi : Nat) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        match compare r es[mid]! with
        | .lt => go lo mid fuel
        | .gt => go (mid + 1) hi fuel
        | .eq => some mid
      else none

/-- The minimal-polynomial key of an endpoint: the coefficients of its minimal polynomial. -/
def endpointKey (r : RAN) : List Int := r.toAlgebraic.p.coeffs.toList

/-- The indices of the entries of `es`, bucketed by `endpointKey`. Built once for
`endpointIndex`. -/
def endpointTable (es : Array RAN) : Std.HashMap (List Int) (List Nat) :=
  es.zipIdx.foldl (init := {}) fun m (e, j) =>
    m.insert (endpointKey e) (j :: m.getD (endpointKey e) [])

/-- The index of the entry of `es` equal (`==`) to `r`, for `es` without two equal entries and
its table `t = endpointTable es`, or `none`. Only entries sharing the minimal polynomial of `r`
are compared, so a value whose minimal polynomial no entry has costs no comparison. -/
def endpointIndex (es : Array RAN) (t : Std.HashMap (List Int) (List Nat)) (r : RAN) :
    Option Nat :=
  (t.getD (endpointKey r) []).find? fun j => es[j]! == r

/-- Slots of the line cut at sorted endpoints `e₀ < … < e_{m-1}`: slot `2i`
is the open gap below `eᵢ` (slot `2m` the gap above the last endpoint) and
slot `2i + 1` is `eᵢ` itself. A cell covers an inclusive slot range; `none` when an endpoint
of `c` is not in `es`. -/
def cellSlots (es : Array RAN) (c : Cell) : Option (Nat × Nat) :=
  match c with
  | .section r => do let i ← endpointRank es r; pure (2 * i + 1, 2 * i + 1)
  | .sector lo hi => do
    let a ← match lo with | none => pure 0 | some l => do pure (2 * (← endpointRank es l) + 2)
    let b ← match hi with | none => pure (2 * es.size) | some h => do pure (2 * (← endpointRank es h))
    pure (a, b)

/-- The first unassigned slot at or after `i`, for `i < next.size`, where `next` maps each
unassigned slot (and the final sentinel) to itself and each assigned slot to a later slot with
only assigned slots in between; the path from `i` is compressed to the result. -/
def nextFree (next : Array Nat) (i : Nat) : Nat × Array Nat := Id.run do
  let mut r := i
  for _ in [0:next.size] do
    let s := next[r]!
    if s == r then break
    r := s
  let mut j := i
  let mut next := next
  for _ in [0:next.size] do
    if j == r then break
    let s := next[j]!
    next := next.set! j r
    j := s
  return (r, next)

/-- The index of the first of `cells` whose slot range over the sorted distinct endpoints `es`
(`cellSlots`) contains each of the `2 |es| + 1` slots, `none` for a slot no cell covers; `none`
overall when an endpoint of a cell is not in `es`. Each slot is assigned once, skipping assigned
slots by `nextFree`. -/
def slotOwners (es : Array RAN) (cells : List Cell) : Option (Array (Option Nat)) := do
  let ranges ← cells.mapM (cellSlots es)
  let slots := 2 * es.size + 1
  return Id.run do
    let mut owner : Array (Option Nat) := Array.replicate slots none
    let mut next : Array Nat := Array.range (slots + 1)
    for ((a, b), j) in ranges.zipIdx do
      let (i, nx) := nextFree next a
      next := nx
      let mut i := i
      for _ in [0:slots] do
        if b < i || slots ≤ i then break
        owner := owner.set! i (some j)
        next := next.set! i (i + 1)
        let (i', nx) := nextFree next (i + 1)
        next := nx
        i := i'
    return owner

/-- The sorted distinct endpoints of `cells` and each cell's slot range over them. Every
endpoint of a cell is in the array by construction, so `cellSlots` is not expected to fail
here; if it did, the cell would get the empty range `(1, 0)`, an audited emergency value
(SPEC, "Fallbacks"): a cell without slots counts as covering nothing. -/
def coverSlots (cells : List Cell) : Array RAN × Array (Nat × Nat) :=
  let es := sortedEndpoints cells
  (es, cells.toArray.map fun c => (cellSlots es c).getD (1, 0))

/-- How many of `ranges` cover each of the first `slots` slots, by a difference array:
`O(slots + |ranges|)`. -/
def slotCounts (slots : Nat) (ranges : Array (Nat × Nat)) : Array Nat := Id.run do
  let mut diff : Array Int := Array.replicate (slots + 1) 0
  for (a, b) in ranges do
    if a ≤ b && b < slots then
      diff := diff.modify a (· + 1)
      diff := diff.modify (b + 1) (· - 1)
  let mut out : Array Nat := #[]
  let mut run : Int := 0
  for i in [0:slots] do
    run := run + diff[i]!
    out := out.push run.toNat
  return out

/-- The first slot covered by none of the ranges, trying gaps before
endpoints. -/
def freeSlot (slots : Nat) (ranges : Array (Nat × Nat)) : Option Nat :=
  let counts := slotCounts slots ranges
  let free := (List.range slots).filter fun i => counts[i]! == 0
  match free.find? (· % 2 == 0) with
  | some i => some i
  | none => free.head?

/-- A coordinate value covered by no cell: a rational in an open gap when
one is free, otherwise a free endpoint. -/
def uncovered (cells : List Cell) : Option RAN :=
  let (es, ranges) := coverSlots cells
  (freeSlot (2 * es.size + 1) ranges).map fun i =>
    if i % 2 == 1 then es[i / 2]!
    else ratBetween (if i = 0 then none else es[i / 2 - 1]?) es[i / 2]?

/-- Drop cells whose removal keeps the line covered, trying the cells with
the most polynomials first, running `tick` before each trial. Coverage is
decided on endpoint slots only. The slot counts are kept under deletions, so a trial reads
only the slots of its cell; a line that is not covered to begin with is returned unchanged. -/
def pruneCoverM {m : Type → Type} [Monad m] (tick : m Unit) (ts : List (Tree n)) :
    m (List (Tree n)) := do
  let arr := ts.toArray
  let (es, ranges) := coverSlots (ts.map (·.info.cell))
  let slots := 2 * es.size + 1
  let mut counts := slotCounts slots ranges
  if counts.any (· == 0) then return ts
  let cost (t : Tree n) := t.info.boundary.length + t.info.lower.length
  let order := (List.range arr.size).mergeSort fun i j => cost arr[i]! ≥ cost arr[j]!
  let mut keep := Array.replicate arr.size true
  for i in order do
    tick
    let (a, b) := ranges[i]!
    let span := List.range (b + 1 - a) |>.map (a + ·)
    if span.all fun k => counts[k]! ≥ 2 then
      keep := keep.set! i false
      for k in span do counts := counts.modify k (· - 1)
  return (List.range arr.size).filterMap fun j => if keep[j]! then some arr[j]! else none

/-- Split normalized polynomials into those with main variable `x_k` and
those of lower level. -/
def splitLevel (k : Nat) (ps : List (Poly n)) : List (Poly n) × List (Poly n) :=
  (ps.filter fun p => Poly.level p == k + 1, ps.filter fun p => Poly.level p ≤ k)

/-- The defining polynomial of each chain point `e` of `chain`: the index of a
member of `bnd` with a root at `e` (its roots over the prefix are `roots`), of
least degree in `x_k` and then fewest terms. For a strictly increasing `chain` the members with
a root at each point are collected by one hashed lookup (`endpointIndex`) per root. -/
def definingPolys (k : Nat) (bnd : List (Poly n)) (roots : Array (Array RAN))
    (chain : Array RAN) : Array (Option Nat) :=
  let keys : Array (Nat × Nat) := bnd.toArray.map fun p => (Poly.degIn k p, p.termsList.length)
  let pick (cands : List Nat) : Option Nat :=
    cands.foldl (fun best i => match best with
      | none => some i
      | some b =>
        let (a1, a2) := keys[i]!
        let (b1, b2) := keys[b]!
        if a1 < b1 || (a1 == b1 && a2 < b2) then some i else some b) none
  if chain.isEmpty then #[]
  else if (List.range (chain.size - 1)).all fun j => compare chain[j]! chain[j + 1]! == .lt then
    -- `byRank[j]`: the members with a root at `chain[j]`, in decreasing order.
    let table := endpointTable chain
    let byRank := (roots.zipIdx.filter (·.2 < keys.size)).foldl
      (init := Array.replicate chain.size []) fun t (rs, i) =>
        rs.foldl (init := t) fun t r => match endpointIndex chain table r with
          | some j => if t[j]!.head? == some i then t else t.modify j (i :: ·)
          | none => t
    byRank.map fun cands => pick cands.reverse
  else
    chain.map fun e => pick ((List.range keys.size).filter fun i =>
      (roots.getD i #[]).any fun r => compare r e == .eq)

/-- The pairs of boundary polynomials whose Collins cross terms the covering
characterization of the children `cover` of `x_{k+1}` over the sample `t`
requires, as indices into the union `bnd` of their boundaries.

The chain is the sorted list of the children's finite endpoints. Each chain
point gets one *defining polynomial*: a member of `bnd` with a root there, of
least degree in `x_{k+1}` and then fewest terms. The pairs are:

* for each child and each of its boundary polynomials `q`, the defining
  polynomial `d` of each finite endpoint of the child's cell, when `q ≠ d` and
  `q` has a root on that endpoint's side at `t` (at or below the lower
  endpoint, at or above the upper one);
* the defining polynomials of consecutive chain points, when they differ.

The characterization is then the Collins projection of every member of `bnd`
alone, the cross terms of these pairs, and the children's lower
polynomials. `roots` are the real roots of the members of `bnd` over `t`. -/
def coveringPairs (t : Array RAN) (bnd : List (Poly n)) (roots : Array (Array RAN))
    (cover : List (Tree n)) : List (Nat × Nat) :=
  let bndIdx := indexOf bnd
  let idx (p : Poly n) : Nat := bndIdx[p.termsList]?.getD bnd.length
  let chain := sortedEndpoints (cover.map (·.info.cell))
  let defs := definingPolys t.size bnd roots chain
  let defAt (e : RAN) : Option Nat := (endpointRank chain e).bind fun i => defs.getD i none
  let mk (a b : Nat) : Nat × Nat := if a ≤ b then (a, b) else (b, a)
  let within := cover.flatMap fun c =>
    let (lo, hi) : Option RAN × Option RAN := match c.info.cell with
      | .section r => (some r, some r)
      | .sector lo hi => (lo, hi)
    c.info.boundary.flatMap fun q =>
      let i := idx q
      let rs := roots.getD i #[]
      let below := match lo with
        | some e => if rs.any (fun r => decide (r ≤ e)) then (defAt e).toList else []
        | none => []
      let above := match hi with
        | some e => if rs.any (fun r => decide (e ≤ r)) then (defAt e).toList else []
        | none => []
      (below ++ above).filterMap fun d => if d == i then none else some (mk i d)
  let chained := ((defs.toList.zip defs.toList.tail).filterMap fun
    | (some a, some b) => if a == b then none else some (mk a b)
    | _ => none)
  eraseDupsOn id (within ++ chained)

/-- Cell of `x_k` around `x` over `s` explained by the normalized polynomials
`ps`, which all have level at most `k + 1`, running `tick` before each root
isolation. -/
def explainM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (s : Array RAN) (ps : List (Poly n))
    (x : RAN) : m (CellInfo n) := do
  let (bnd, low) := splitLevel s.size ps
  return { cell := ← cellAroundM tick s bnd x, sample := x, boundary := bnd, lower := low }

/-- Cells of `x_k` on which a top-level conjunct atom with main variable
`x_k` is false, running `tick` before each factor's root isolation and each
sector's sign. Factors of lower level stay in the cell's lower set. The
factors of each conjunct divide its atom, as `prepare` supplies them, so the
atom vanishes on every section. -/
def atomConflictsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (s : Array RAN)
    (atoms : List (Conjunct n)) : m (List (Tree n)) :=
  atoms.flatMapM fun a => do
    if a.level != s.size + 1 then return [] else
    let (bnd, low) := splitLevel s.size a.factors
    let roots ← bnd.foldlM (fun acc p => do tick; return acc ++ (← rootsOverM tick s p)) #[]
    let es := roots.toList.mergeSort fun a b => decide (a ≤ b)
    let es := es.foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
    let sectors := (List.range (es.size + 1)).map fun i =>
      let lo := if i = 0 then none else es[i-1]?
      let hi := es[i]?
      (Cell.sector lo hi, ratBetween lo hi)
    let conflict (c : Cell) (x : RAN) : Tree n :=
      .conflict { cell := c, sample := x, boundary := bnd, lower := low }
    let sectorConflicts ← sectors.filterMapM fun (c, x) => do
      tick
      return if a.cmp.holds (← Sample.signM tick (s.push x) a.p) then none else some (conflict c x)
    -- A section is a root of a factor of the atom, so the atom vanishes there.
    let sectionConflicts := es.toList.filterMap fun r =>
      if a.cmp.holds 0 then none else some (conflict (Cell.section r) r)
    return sectorConflicts ++ sectionConflicts

/-- Cells of `x_k` on which a top-level conjunct atom with main variable
`x_k` is false. Factors of lower level stay in the cell's lower set. -/
def atomConflicts (s : Array RAN) (atoms : List (Conjunct n)) : List (Tree n) :=
  Id.run (atomConflictsM (pure ()) s atoms)

/-- Mutable search counters. -/
structure Stats where
  /-- The atom-conflict cells generated plus the samples of uncovered points tried, summed over
  all levels; a tried sample need not end in an added cell. -/
  cells : Nat := 0
  /-- Projection attempts, one each time a covering of the next coordinate is found; an
  attempt that a guard declines adds no split cell. -/
  projections : Nat := 0
  /-- Boundary polynomials projected, summed over projections. -/
  members : Nat := 0
  /-- Pairs of boundary polynomials selected for cross terms, summed over
  projections: every unordered pair for `.full`, the pairs of `coveringPairs`
  for `.covering`. -/
  pairs : Nat := 0
  /-- Formal Collins coefficient minors of the search's projection pairs (reducta of
  positive degrees), summed over projections (see `pscWork`); tallied only when
  `Budget.countWork` is set. -/
  determinants : Nat := 0
  /-- Largest such coefficient-minor size. -/
  maxDeterminant : Nat := 0
  deriving Inhabited, Repr

/-- Covering search over the prefix `s`. It runs `tick` on entering each
level, before each sample, and inside a sample before each root isolation,
sign, factorization and Brown step of `pscsM`, so a caller can stop a long
search, for example on a heartbeat limit or a cancellation. The inner state
caches the factorizations of projected polynomials, since the search can
project the same family again. A projection with a member past `budget.projectionSize`
ends the search with `unknown` before it is factored (`projectionDecline?`).

The sample loop of a level has no bound. Each sample is a point covered by no
cell so far, and the cell added for it contains it. Every polynomial that labels
a cell lies in the finite closure of the atoms' factors under Collins projection
and factorization, so every added cell is a union of cells of the stack of that
closure over `s`, and contains one that no earlier cell does: the loop ends
after at most that many samples.

At a prefix of length `k` the fuel is `n + 1 - k`. A recursive call is made
only when the extended prefix is shorter than `n`, so every call has fuel at
least two and the search entered with `n + 1` never reaches `0`. -/
def cover {m : Type → Type} [Monad m] [Factorizer m] [MonadCharge m] (tick : m Unit) (φ : Prepared n) (atoms : List (Conjunct n))
    (budget : Budget) : Nat → Array RAN → StateT Stats (StateT (FactorCache n) m) (SearchOutcome n)
  | 0, _ => return .unknown "internal error: covering search below a full sample"
  | fuel + 1, s => do
    (tick : m Unit)
    let mut cells : List (Tree n) ← atomConflictsM (tick : m Unit) s atoms
    modify fun st => { st with cells := st.cells + cells.length }
    repeat
      (tick : m Unit)
      let st ← get
      match uncovered (cells.map (·.info.cell)) with
      | none => return .unsat (← pruneCoverM (tick : m Unit) cells)
      | some x =>
        set { st with cells := st.cells + 1 }
        let t := s.push x
        match ← evalKM (tick : m Unit) t φ with
        | .tt _ => return .sat (t ++ Array.replicate (n - t.size) 0)
        | .ff j => cells := cells ++ [.conflict (← explainM (tick : m Unit) s j x)]
        | .unknown =>
          if t.size ≥ n then return .unknown "undetermined formula at a full sample"
          match ← cover tick φ atoms budget fuel t with
          | .sat m => return .sat m
          | .unknown r => return .unknown r
          | .unsat children =>
            modify fun st => { st with projections := st.projections + 1 }
            let bnd := unionAll (children.map (·.info.boundary))
            let k := s.size + 1
            let low := unionAll (children.map (·.info.lower))
            let (raw, pairs, work) : List (Poly n) × Nat × (Nat × Nat) ←
              match budget.characterization with
              | .full => do
                let raw ← collinsRawM (tick : m Unit) k bnd
                pure (raw, bnd.length * (bnd.length - 1) / 2,
                  if budget.countWork then collinsWork k bnd else (0, 0))
              | .covering => do
                let roots ← bnd.toArray.mapM fun q => do
                  (tick : m Unit)
                  rootsOverM (tick : m Unit) t q
                let ps := coveringPairs t bnd roots children
                let single ← bnd.flatMapM fun q => collinsRawM (tick : m Unit) k [q]
                let cross ← ps.flatMapM fun (ij : Nat × Nat) =>
                  crossRawM (tick : m Unit) k bnd[ij.1]! bnd[ij.2]!
                let work := if budget.countWork then
                  ((bnd.map (singleWork k)) ++ ps.map fun (ij : Nat × Nat) =>
                    crossWork k bnd[ij.1]! bnd[ij.2]!).foldl
                    (fun (acc w : Nat × Nat) => (acc.1 + w.1, max acc.2 w.2)) (0, 0)
                  else (0, 0)
                pure (eraseDupsOn MvPoly.termsList (single ++ cross), ps.length, work)
            modify fun st => { st with
              members := st.members + bnd.length, pairs := st.pairs + pairs,
              determinants := st.determinants + work.1,
              maxDeterminant := max st.maxDeterminant work.2 }
            if let some e := projectionDecline? budget.projectionSize budget.projectionRemedy raw
            then return .unknown e
            let r := union low (← factorSetCachedM (tick : m Unit) raw)
            cells := cells ++ [.split (← explainM (tick : m Unit) s r x) children]
    return .unknown "internal error: the sample loop ended without a covering"

/-- Decide satisfiability of `φ` over `ℝⁿ` by covering search, running `tick`
through the search (see `cover`) and returning the search statistics alongside
the outcome. -/
def searchWithStatsM {m : Type → Type} [Monad m] [Factorizer m] [MonadCharge m] (tick : m Unit) (φ : QF n) (budget : Budget := {}) :
    m (SearchOutcome n × Stats) := do
  let ψ := φ.nnf
  let prep ← prepareM tick ψ
  if n = 0 then
    match ← evalKM tick #[] prep with
    | .tt _ => pure (.sat #[], {})
    | _ => pure (.unsat [], {})
  else
    ((cover tick prep prep.conjuncts budget (n + 1) #[]).run {}).run' ∅

/-- Decide satisfiability of `φ` over `ℝⁿ` by covering search, returning the
search statistics alongside the outcome. -/
def searchWithStats (φ : QF n) (budget : Budget := {}) : SearchOutcome n × Stats :=
  Id.run (searchWithStatsM (pure ()) φ budget)

/-- Decide satisfiability of `φ` over `ℝⁿ` by covering search. -/
def search (φ : QF n) (budget : Budget := {}) : SearchOutcome n :=
  (searchWithStats φ budget).1

end Hex.Coverings
