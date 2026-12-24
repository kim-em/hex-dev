/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.Float
public import HexVirtualSubst.Refute
public import Std.Data.HashMap

@[expose] public section

/-!
The Positivstellensatz producer. It searches for a `Leaf.psatz` refutation of a
conjunct list by linear programming: the unknowns are nonnegative weights of
products of premises and squares, polynomial multipliers of the equations, and
a nonnegative constant, constrained so that the combination vanishes
identically and the constant plus the weights of strict products is one.

A floating-point phase-one simplex finds a feasible vertex. Its support is
then solved exactly over `ℚ`, scaled to integers, and accepted only if
`Leaf.check` accepts the resulting leaf, so rounding can make the producer
decline but never produce a wrong certificate. Products of up to `k` pool items
of total degree at most `D` are tried along a ladder of `(k, D)` rungs, first
with the premises alone and then with the squares `(xᵢ - xⱼ)²` of the
differences of the variables, and for at most four variables the squares
`(xᵢ + xⱼ - 2xₖ)²`. A shared work budget, counted in tableau entries updated,
bounds the whole search.
-/

namespace Hex.VirtualSubst.Psatz

open Hex.RealFormula ListPoly

/-- Search limits. They bound the search of an incomplete method: when they run out the
producer finds nothing and `psatz` fails like any method that does not prove its goal. In
dispatch the `rcf` front-end then goes on to the complete methods, so the limits never make
`rcf` decline a goal; run alone, by `(method := .psatz)` or `(methods := [.psatz])`, the
failure is the error. -/
structure Options where
  /-- The `(k, D)` rungs: products of at most `k` pool items of total degree at most `D`. -/
  ladder : List (Nat × Nat) := [(1, 2), (2, 2), (2, 3), (3, 3), (2, 4), (3, 4), (4, 4)]
  /-- Columns of one linear program. -/
  maxColumns : Nat := 3000
  /-- Work units over the whole search: one per floating-point tableau entry allocated or
  updated by a pivot, `Scalar.entryCost` per exact one, as much per entry of an exact
  reconstruction step, and one per refutation node. -/
  work : Nat := 40000000
  /-- Tableau entries up to which a linear program is solved again exactly when the vertex of
  the floating-point simplex does not reconstruct. -/
  exactSize : Nat := 60000
  /-- Variables up to which the centered squares `(xᵢ + xⱼ - 2xₖ)²` join the pool. -/
  centered : Nat := 4
  /-- Degeneracy splits `p ≥ 0` into `p > 0` and `p = 0`, over the whole search, after the
  search without them fails. -/
  splits : Nat := 8
  /-- Work units of the search with degeneracy splits. -/
  splitWork : Nat := 40000000
  /-- Bits of the largest coefficient of the conjuncts. `work` charges an exact tableau entry
  whatever its size, so on larger coefficients the exact simplex could run far longer than
  `work` allows. -/
  coefficientBits : Nat := 2 ^ 18
  deriving Repr, Inhabited

/-- The guard at which a search that found no certificate stopped, with the guard's value. -/
inductive Decline where
  /-- Every rung was tried; `top` is the last, or `none` for an empty ladder. -/
  | ladder (top : Option (Nat × Nat))
  /-- The last rung, `(k, D)`, has more columns than `maxColumns`. -/
  | columns (limit k D : Nat)
  /-- The last square family has `count` squares, more than `maxColumns`. -/
  | squares (limit count : Nat)
  /-- The centered squares are left out: the conjuncts have `vars` variables, more than
  `centered`. -/
  | centered (limit vars : Nat)
  /-- The floating-point simplex of the last rung, `(k, D)`, was unsure or its vertex did not
  reconstruct, and its tableau of `size` entries is larger than `exactSize`, so it is not solved
  again exactly. -/
  | exactSize (limit size k D : Nat)
  /-- A branch with a non-strict linear conjunct was left when the degeneracy splits ran out. -/
  | splits (limit : Nat)
  /-- The last search spent its work units, or could not pay for a step it needed
  (`Options.work`, or `Options.splitWork` for the search with degeneracy splits). -/
  | work (limit : Nat)
  /-- A coefficient of the conjuncts has `requested` bits, more than `coefficientBits`, so no
  search ran. -/
  | coefficientBits (limit requested : Nat)
  /-- A malformed task list (implementation failure). -/
  | internal
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The guard and its value, as the tactic's error states them. -/
def Decline.message : Decline → String
  | .ladder (some (k, D)) => s!"ladder exhausted at (k, D) = ({k}, {D})"
  | .ladder none => "ladder exhausted: ladder = []"
  | .columns l k D => s!"linear program columns exceeded: limit {l} at (k, D) = ({k}, {D})"
  | .squares l c => s!"square family columns exceeded: limit {l}, requested {c}"
  | .centered l v => s!"centered-square variables exceeded: limit {l}, requested {v}"
  | .exactSize l s k D =>
    s!"exact retry tableau entries exceeded: limit {l}, requested {s} at (k, D) = ({k}, {D})"
  | .splits l => s!"degeneracy splits exhausted: limit {l}"
  | .work l => s!"work units exceeded: limit {l}"
  | .coefficientBits l r => s!"coefficient bits exceeded: limit {l}, requested {r}"
  | .internal => "malformed task list (implementation failure)"

/-- A heartbeat check of the search for a step of `units` work units, at every refutation node,
before every linear program and at every simplex and elimination pivot. Every check of the
search goes through here, so that a weight for the size of the step would be added in this one
place; the check is a plain `tick`. -/
@[inline] def charge {M : Type → Type} (tick : M Unit) (_units : Nat) : M Unit := tick

/-- `charge` within the work left in the state: it ends the search, by the exception, at a step
of more units than are left, or once none are. -/
@[inline] def capped {M : Type → Type} [Monad M] (tick : M Unit) (units : Nat) :
    StateT Nat (ExceptT Unit M) Unit := do
  charge (StateT.lift (ExceptT.lift tick)) units
  let w ← get
  if w = 0 || w < units then throw ()
  set (w - units)

/-- How a search pays for its steps: `charge units` before a step of `units` work units, and
`fits units`, whether an optional step of that many units still fits. -/
structure Meter (M : Type → Type) where
  /-- Pay for a step of the given number of work units. -/
  charge : Nat → M Unit
  /-- Whether an optional step of the given number of work units still fits. -/
  fits : Nat → M Bool

/-- The meter of a search with no work bound: each charge is a heartbeat check, and every step
fits. -/
@[inline] def Meter.plain {M : Type → Type} [Monad M] (tick : M Unit) : Meter M :=
  ⟨Psatz.charge tick, fun _ => pure true⟩

/-- The meter of a search within the work left in the state (`capped`); a step fits while it
leaves some work. -/
@[inline] def Meter.capped {M : Type → Type} [Monad M] (tick : M Unit) :
    Meter (StateT Nat (ExceptT Unit M)) :=
  ⟨Psatz.capped tick, fun units => return units < (← get)⟩

/-- Total degree of a polynomial. -/
def degree (p : ListPoly) : Nat := p.foldl (fun d t => max d (t.1.foldl (· + ·) 0)) 0

/-- The exponent list of `xᵢ` in `n` coordinates. -/
def unit (n i : Nat) : List Nat := (List.range n).map fun j => if j = i then 1 else 0

/-- `Σ cᵢ xᵢ` over `n` coordinates, canonical. -/
def linear (n : Nat) (cs : List (Nat × Int)) : ListPoly :=
  MvPoly.Kernel.normalize (cs.map fun (i, c) => (unit n i, c))

/-- The coordinates that occur in `p`, appended to `acc` in order of first occurrence, with
`seen` marking the coordinates `acc` already holds. -/
def supportInto (p : ListPoly) (seen : Array Bool) (acc : Array Nat) : Array Bool × Array Nat :=
  p.foldl (init := (seen, acc)) fun (seen, acc) t => Id.run do
    let mut seen := seen
    let mut acc := acc
    let mut i := 0
    let exps : List Nat := t.1
    for e in exps do
      if e != 0 && !seen.getD i false then
        if seen.size ≤ i then seen := seen ++ Array.replicate (i + 1 - seen.size) false
        seen := seen.set! i true
        acc := acc.push i
      i := i + 1
    return (seen, acc)

/-- The coordinates that occur in `p`, in order of first occurrence. -/
def support (p : ListPoly) : List Nat := (supportInto p #[] #[]).2.toList

/-- Exponent lists of total degree at most `d` in `n` coordinates, in lexicographic order with
the first coordinate slowest. Below the degree bound the next list raises the last coordinate;
at it, the next list clears the last nonzero coordinate and raises the one before it. -/
def monomials (n d : Nat) : List (List Nat) := Id.run do
  if n = 0 then return [[]]
  if n = 1 then return (List.range (d + 1)).map ([·])
  let mut v := Array.replicate n 0
  let mut s := 0
  let mut out : Array (List Nat) := #[v.toList]
  repeat
    if s < d then
      v := v.set! (n - 1) (v[n - 1]! + 1)
      s := s + 1
    else
      -- the last nonzero coordinate; at the first one, the enumeration is complete
      let mut j := n - 1
      while 0 < j && v[j]! == 0 do j := j - 1
      if j == 0 then break
      s := s - v[j]! + 1
      v := (v.set! j 0).set! (j - 1) (v[j - 1]! + 1)
    out := out.push v.toList
  return out.toList

/-- The number of exponent lists of total degree at most `d` in `n` coordinates, the binomial
coefficient `(n + d choose d)`, or `cap + 1` if it exceeds `cap`. -/
def monomialCount (n d cap : Nat) : Nat := Id.run do
  -- `(n + d choose d) = (n + d choose n)`: run over the smaller of the two
  let lo := min n d
  let hi := max n d
  let mut c := 1
  for i in [1:lo + 1] do
    -- `c` is `(hi + i - 1 choose i - 1)`, and `c * (hi + i)` is divisible by `i`; the values
    -- increase with `i`, so the cap is exceeded at the end exactly when it is on the way
    c := c * (hi + i) / i
    if cap < c then return cap + 1
  return c

/-- A pool item: a polynomial known to be nonnegative, its degree, whether it is strictly
positive, where it comes from (a conjunct index, or a square), and whether its strictness is
only assumed (a non-strict linear conjunct, in the search with degeneracy splits). -/
structure Item where
  /-- The polynomial factor, nonnegative under its source conjunct or by virtue of being a
  square. -/
  poly : ListPoly
  /-- The degree of `poly`. -/
  deg : Nat
  /-- Whether the factor is treated as strictly positive, either from its premise or from an
  assumption recorded by `assumed`. -/
  strict : Bool
  /-- Where the item comes from: a conjunct index, or the polynomial whose square it is. -/
  source : Sum Nat ListPoly
  /-- Whether a non-strict premise factor of degree at most one has been provisionally treated
  as strictly positive. -/
  assumed : Bool := false

instance : Inhabited Item := ⟨⟨[], 0, false, .inl 0, false⟩⟩

/-- What one linear program finds: a leaf, or a certificate that holds only if some non-strict
conjuncts are strict, with the first of them, to split. -/
inductive Found where
  | leaf (l : Leaf)
  | split (conjunct : Nat)

/-- A column of the linear program. -/
inductive Column where
  /-- A product of pool items, by index. -/
  | product (items : List Nat) (strict : Bool)
  /-- `±m * e` for equation `e` (a conjunct index) and monomial `m`. -/
  | multiple (eq : Nat) (mono : List Nat) (sign : Bool)
  /-- The constant `1`. -/
  | one
  deriving Inhabited

/-- A minimum tree over `count` values: leaves at `size + i`, each inner node the minimum of
its two children, and padding leaves past `count`. -/
structure MinTree where
  /-- The number of values. -/
  count : Nat
  /-- The number of leaves, a power of two at least `count`; leaf `i` is at `size + i`. -/
  size : Nat
  /-- From index `1`, stores the padded leaf values and the minimum of the two children at each
  internal index. -/
  node : Array Nat

/-- The minimum tree of `ds`, with `size` the least power of two at least `ds.size`. -/
def MinTree.build (ds : Array Nat) : MinTree := Id.run do
  let mut size := 1
  while size < ds.size do size := 2 * size
  let top := ds.foldl max 0 + 1
  let mut node := Array.replicate (2 * size) top
  for h : i in [0:ds.size] do
    node := node.set! (size + i) ds[i]
  for i' in [1:size] do
    let i := size - i'
    node := node.set! i (min node[2 * i]! node[2 * i + 1]!)
  return { count := ds.size, size, node }

/-- The least `j ≥ pos` below `t.count` whose value is at most `bound`, or `t.count` if there
is none. -/
def MinTree.next (t : MinTree) (pos bound : Nat) : Nat := Id.run do
  if t.count ≤ pos then return t.count
  -- climb from the leaf at `pos` until a node holds a fitting leaf at or right of `pos`
  let mut v := t.size + pos
  if t.node[v]! ≤ bound then return pos
  repeat
    -- a left child's right sibling covers the leaves just right of it
    if v % 2 == 0 && t.node[v + 1]! ≤ bound then
      v := v + 1
      break
    v := v / 2
    if v ≤ 1 then return t.count
  -- descend to the leftmost fitting leaf
  while v < t.size do
    v := if t.node[2 * v]! ≤ bound then 2 * v else 2 * v + 1
  -- a padding leaf is past every value
  return min (v - t.size) t.count

/-- For `pos ≤ items.size`, the least `j ≥ pos` with `items[j]` of degree at most `bound`, or
`items.size`: through the minimum tree `t` when there is one, else by a scan. -/
def fitFrom (items : Array Item) (t : Option MinTree) (pos bound : Nat) : Nat := Id.run do
  if let some t := t then return t.next pos bound
  let mut j := pos
  while j < items.size && bound < items[j]!.deg do j := j + 1
  return j

/-- Multisets of item indices of size `1..k`, as nondecreasing lists, of total degree at most
`D`; `none` once there are more than `cap` of them. The extensions of a product skip the items
whose degree does not fit, through a minimum tree over the item degrees for a pool of more than
32 items, and the rounds stop once there is nothing left to extend. -/
def products (items : Array Item) (k D cap : Nat) :
    Option (Array (List Nat × ListPoly × Bool)) := Id.run do
  let degs := if 32 < items.size then some (MinTree.build (items.map (·.deg))) else none
  let mut out : Array (List Nat × ListPoly × Bool) := #[]
  -- frontier: (indices, last index, polynomial, degree, strict)
  let mut frontier : Array (List Nat × Nat × ListPoly × Nat × Bool) := #[]
  for h : i in [0:items.size] do
    let it := items[i]
    if it.deg ≤ D then
      frontier := frontier.push ([i], i, it.poly, it.deg, it.strict)
  for round in [0:k] do
    if frontier.isEmpty then break
    let mut next := #[]
    for (is, last, p, d, st) in frontier do
      out := out.push (is.reverse, p, st)
      if round + 1 < k then
        -- `d ≤ D`, so the items that fit are those of degree at most `D - d`
        let mut j := fitFrom items degs last (D - d)
        while j < items.size do
          let it := items[j]!
          -- every product built is a column, so stop as soon as they exceed the cap
          if cap ≤ out.size + next.size then return none
          next := next.push (j :: is, j, ListPoly.mul p it.poly, d + it.deg, st && it.strict)
          j := fitFrom items degs (j + 1) (D - d)
    if cap < out.size then return none
    frontier := next
  return some out

/-! # Phase-one simplex -/

/-- The arithmetic the simplex runs in: `Float`, with tolerances, or `Rat`, exactly. -/
class Scalar (α : Type) extends Add α, Sub α, Mul α, Div α, Neg α, Inhabited α, Repr α where
  /-- The scalar `0`. -/
  zero : α
  /-- The scalar `1`. -/
  one : α
  /-- The strict order on scalars. -/
  lt : α → α → Bool
  /-- Values within this of zero are treated as zero. -/
  eps : α
  /-- The smallest pivot accepted. -/
  pivotTol : α
  /-- The largest phase-one objective read as feasible. -/
  objTol : α
  /-- Work units charged per tableau entry. -/
  entryCost : Nat

instance : Scalar Float where
  zero := 0
  one := 1
  lt a b := a < b
  eps := 1e-11
  pivotTol := 1e-9
  objTol := 1e-4
  entryCost := 1

instance : Scalar Rat where
  zero := 0
  one := 1
  lt a b := decide (a < b)
  eps := 0
  pivotTol := 0
  objTol := 0
  entryCost := 32

/-- A dense tableau of `rows` constraint rows of `width` entries each, row-major, with the
reduced-cost row of the phase-one objective and the basic column of each row. -/
structure Tableau (α : Type) where
  /-- The number of constraint rows. -/
  rows : Nat
  /-- The number of entries of each row. -/
  width : Nat
  /-- The entries of the constraint rows, row-major. -/
  data : Array α
  /-- The phase-one objective row, with the reduced costs followed by the negated current objective
  value. -/
  cost : Array α
  /-- The basic column of each row. -/
  basis : Array Nat

variable {α : Type} [Scalar α]

/-- Read `t.data` at the flattened index `i * t.width + j` using bang indexing. For an in-range
row and column in a well-formed tableau, this is the entry at row `i`, column `j`. -/
def Tableau.get (t : Tableau α) (i j : Nat) : α := t.data[i * t.width + j]!

/-- Whether `a` is zero up to the tolerance. -/
def isZero (a : α) : Bool := !(Scalar.lt Scalar.eps a || Scalar.lt a (-Scalar.eps))

/-- Pivot on row `r`, column `q`. -/
def Tableau.pivot (t : Tableau α) (r q : Nat) : Tableau α := Id.run do
  let w := t.width
  let mut data := t.data
  let piv := data[r * w + q]!
  for j in [0:w] do
    data := data.set! (r * w + j) (data[r * w + j]! / piv)
  for i in [0:t.rows] do
    if i != r then
      let f := data[i * w + q]!
      unless isZero f do
        for j in [0:w] do
          let v := data[r * w + j]!
          unless isZero v do
            data := data.set! (i * w + j) (data[i * w + j]! - f * v)
  let mut cost := t.cost
  let f := cost[q]!
  unless isZero f do
    for j in [0:w] do
      let v := data[r * w + j]!
      unless isZero v do
        cost := cost.set! j (cost[j]! - f * v)
  return { t with data, cost, basis := t.basis.set! r q }

/-- The outcome of phase one. -/
inductive Phase where
  /-- A feasible vertex, by its basic structural columns. -/
  | feasible (basis : Array Nat)
  /-- The artificial objective stays positive. -/
  | infeasible
  /-- The floating-point search broke down. -/
  | unsure

/-- Phase one on `A x = b`, `x ≥ 0`, `b ≥ 0`, given as sparse columns over `m` rows: the
structural columns basic at a feasible vertex, or why there is none. Entering columns follow
Dantzig's rule, switching to Bland's rule after a run of degenerate pivots so that the exact
search cannot cycle. -/
def phaseOne {M : Type → Type} [Monad M] (charge : Nat → M Unit) (m : Nat)
    (cols : Array (List (Nat × α))) (b : Array α) : M Phase := do
  let n := cols.size
  let w := n + m + 1
  let z : α := Scalar.zero
  let mut data := Array.replicate (m * w) z
  for h : j in [0:n] do
    for (i, v) in cols[j] do
      data := data.set! (i * w + j) v
  for i in [0:m] do
    data := data.set! (i * w + n + i) Scalar.one
    data := data.set! (i * w + n + m) b[i]!
  let mut cost := Array.replicate w z
  for i in [0:m] do
    for j in [0:w] do
      if j < n || j == n + m then
        cost := cost.set! j (cost[j]! - data[i * w + j]!)
  let mut t : Tableau α :=
    { rows := m, width := w, data, cost, basis := (Array.range m).map (n + ·) }
  -- consecutive degenerate pivots; past 20, Bland's rule for the rest of the search
  let mut stalled := 0
  repeat
    -- a heartbeat check on every iteration, including the last, which finds no pivot; with no
    -- work left a capped search ends here, since the reconstruction that would follow allocates
    charge 0
    let mut q := n
    let mut best : α := -Scalar.eps
    for j in [0:n] do
      let c := t.cost[j]!
      if Scalar.lt c best then
        best := c; q := j
        if stalled > 20 then break
    if q == n then break
    -- ratio test, ties to the smallest basic index
    let mut r := m
    let mut ratio : α := z
    for i in [0:m] do
      let a := t.get i q
      if Scalar.lt Scalar.pivotTol a then
        let v := t.get i (n + m) / a
        if r == m || Scalar.lt (v + Scalar.eps) ratio ||
            (!Scalar.lt (ratio + Scalar.eps) v && t.basis[i]! < t.basis[r]!) then
          r := i; ratio := v
    -- no pivot: impossible in exact phase one, so a floating-point breakdown
    if r == m then return .unsure
    stalled := if stalled > 20 then stalled else if Scalar.lt Scalar.eps ratio then 0
      else stalled + 1
    -- each tableau entry a pivot updates
    charge (Scalar.entryCost α * m * w)
    t := t.pivot r q
  if Scalar.lt Scalar.objTol (-t.cost[n + m]!) then return .infeasible
  return .feasible (t.basis.filter (· < n))

/-! # Exact reconstruction -/

/-- Solve `A y = b` exactly for the columns `S`, by Gauss–Jordan elimination over `ℚ` on the
rows those columns or `b` touch. Returns `none` if the system is inconsistent. Free unknowns are
zero. -/
def solveExact {M : Type → Type} [Monad M] (charge : Nat → M Unit) (m : Nat)
    (cols : Array (List (Nat × Int))) (b : Array Int) (S : Array Nat) :
    M (Option (Array Rat)) := do
  -- the touched rows in order of first touch, and the position of each among them
  -- one more than the position of each touched row among them, densely below `m` (`0` while
  -- untouched) and in a map for any row index of a selected column past `m`
  let mut touched : Array Nat := #[]
  let mut pos : Array Nat := Array.replicate m 0
  let mut far : Std.HashMap Nat Nat := {}
  for i in [0:m] do
    if b[i]! != 0 then
      touched := touched.push i
      pos := pos.set! i touched.size
  for j in S do
    for (i, _) in cols[j]! do
      if i < m then
        if pos[i]! == 0 then
          touched := touched.push i
          pos := pos.set! i touched.size
      else unless far.contains i do
        touched := touched.push i
        far := far.insert i touched.size
  let k := S.size
  -- one row update, or the allocation of one row
  let rowCost := Scalar.entryCost Rat * (k + 1)
  charge (rowCost * touched.size)
  -- each selected column scattered into the touched rows; a row's first entry in a column is
  -- the one read, so the entries are written last to first
  let mut rows : Array (Array Rat) := touched.map fun i =>
    (Array.replicate k (0 : Rat)).push ((b[i]! : Int) : Rat)
  for h : c in [0:k] do
    for (i, v) in cols[S[c]]!.reverse do
      let p := (if i < m then pos[i]! else far.getD i 0) - 1
      rows := rows.modify p fun row => row.set! c (v : Rat)
  let mut pivots : Array (Nat × Nat) := #[]
  let mut r := 0
  for c in [0:k] do
    let mut found : Option Nat := none
    for i in [r:rows.size] do
      if rows[i]![c]! != 0 then
        found := some i
        break
    match found with
    | none => pure ()
    | some p =>
      -- the pivot row and the rows it updates
      charge (rowCost * rows.foldl (fun t row => if row[c]! != 0 then t + 1 else t) 0)
      let tmp := rows[p]!
      rows := rows.set! p rows[r]!
      let pr := tmp.map (· / tmp[c]!)
      rows := rows.set! r pr
      for i in [0:rows.size] do
        if i != r then
          let f := rows[i]![c]!
          if f != 0 then
            rows := rows.set! i ((rows[i]!.zip pr).map fun (a, b) => a - f * b)
      pivots := pivots.push (r, c)
      r := r + 1
  for i in [r:rows.size] do
    if rows[i]![k]! != 0 then return none
  let mut y := Array.replicate k (0 : Rat)
  for (i, c) in pivots do
    y := y.set! c rows[i]![k]!
  return some y

/-- Least common multiple of the denominators. -/
def denominators (ys : Array Rat) : Nat := ys.foldl (fun l y => Nat.lcm l y.den) 1

/-! # The leaf search -/

/-- One linear program at rung `(k, D)` over the pool `items`, with each equation of `eqs`
given as its conjunct index, its normalized polynomial and that polynomial's `degree`. When it
finds nothing, the error is the guard that cut the rung short, if one did. -/
def attempt {M : Type → Type} [Monad M] (meter : Meter M) (n : Nat) (cs : List Formula)
    (items : Array Item) (eqs : Array (Nat × ListPoly × Nat)) (k D : Nat) (opts : Options) :
    M (Except (Option Decline) Found) := do
  let cut := Except.error (some (.columns opts.maxColumns k D))
  let multiples := eqs.foldl (fun c (_, _, de) =>
    if de ≤ D then c + 2 * monomialCount n (D - de) opts.maxColumns else c) 0
  if opts.maxColumns < multiples + 1 then return cut
  let some prods := products items k D (opts.maxColumns - multiples - 1) | return cut
  let mut polys : Array ListPoly := #[]
  let mut kinds : Array Column := #[]
  for (is, p, st) in prods do
    polys := polys.push p; kinds := kinds.push (.product is st)
  for (j, e, de) in eqs do
    if de ≤ D then
      for mono in monomials n (D - de) do
        let me := MvPoly.Kernel.mulTerm (mono, 1) e
        polys := polys.push me; kinds := kinds.push (.multiple j mono true)
        polys := polys.push (ListPoly.neg me); kinds := kinds.push (.multiple j mono false)
  polys := polys.push [(MvPoly.Kernel.zeroExp n, 1)]; kinds := kinds.push .one
  -- rows: one per exponent, then the normalization row
  let mut index : Std.HashMap (List Nat) Nat := {}
  for p in polys do
    for t in p do
      unless index.contains t.1 do index := index.insert t.1 index.size
  let m := index.size + 1
  let normRow := index.size
  let mut cols : Array (List (Nat × Int)) := #[]
  for h : j in [0:polys.size] do
    let p := polys[j]
    let mut col := p.map fun t => (index.getD t.1 0, t.2)
    match kinds[j]! with
    | .product _ true | .one => col := col ++ [(normRow, 1)]
    | _ => pure ()
    cols := cols.push col
  let b := (Array.replicate m (0 : Int)).set! normRow 1
  -- each column scaled to largest entry one, which leaves the support of a solution unchanged
  let floatCols := cols.map fun c =>
    let top := c.foldl (fun a (_, v) => max a (Float.ofLargeInt v).abs) (0 : Float)
    c.map fun (i, v) => (i, Float.ofLargeInt v / top)
  -- right-hand sides perturbed to break the degeneracy of the zero rows; a basis feasible for
  -- small enough perturbations is feasible for the exact right-hand side
  let floatB := (Array.range m).map fun i =>
    Float.ofLargeInt b[i]! + 1e-7 * (1 + Float.ofNat (i * 7919 % 997) / 997)
  let size := m * (cols.size + m + 1)
  -- charged before the tableau is allocated, in one step that no heartbeat check interrupts: a
  -- search whose work cannot pay for it ends here
  meter.charge size
  let phase ← phaseOne meter.charge m floatCols floatB
  -- the exact solution on the floating-point basis, dropping columns that come out negative
  let mut y? : Option (Array Nat × Array Rat) := none
  if let .feasible S := phase then
    let mut S := S
    for _ in [0:4] do
      match ← solveExact meter.charge m cols b S with
      | some y =>
        if y.all (0 ≤ ·) then
          y? := some (S, y)
          break
        S := (S.zip y).filterMap fun (j, v) => if 0 < v then some j else none
      | none => break
  -- an exact retry when the floating-point vertex does not reconstruct; not after a
  -- floating-point infeasible verdict, since exact solves of the many infeasible low rungs would
  -- spend the time the rung with the certificate needs
  let retry := match phase with | .infeasible => false | _ => true
  let mut guard : Option Decline := none
  let exactAlloc := Scalar.entryCost Rat * size
  if y?.isNone && retry then
    if opts.exactSize < size then
      guard := some (.exactSize opts.exactSize size k D)
    else if ← meter.fits exactAlloc then
      meter.charge exactAlloc
      let phase ← phaseOne meter.charge m
        (cols.map fun c => c.map fun (i, v) => (i, ((v : Int) : Rat)))
        (b.map fun v => ((v : Int) : Rat))
      if let .feasible S := phase then
        if let some y ← solveExact meter.charge m cols b S then
          if y.all (0 ≤ ·) then y? := some (S, y)
  let some (S, y) := y? | return .error guard
  let L := denominators y
  let scaled : Array Int := y.map fun v => (v * (L : Rat)).num
  let mut terms : Array Product := #[]
  -- each equation's multiplier terms, in order of first use, summed once at the end
  let mut mults : Array (Nat × Array ListPoly) := #[]
  let mut slot : Std.HashMap Nat Nat := {}
  -- the first assumed factor of the first strict product whose strictness is assumed
  let mut assumed : Option Nat := none
  for h : s in [0:S.size] do
    let c := scaled[s]!
    if c == 0 then continue
    match kinds[S[s]]! with
    | .product is st =>
      if st && assumed.isNone then
        assumed := is.findSome? fun i => match items[i]! with
          | { assumed := true, source := .inl c, .. } => some c
          | _ => none
      let (fs, sqs) := is.foldr (fun i (fs, sqs) => match items[i]!.source with
        | .inl c => (c :: fs, sqs)
        | .inr s => (fs, s :: sqs)) ([], [])
      terms := terms.push ⟨fs, sqs, c.toNat⟩
    | .multiple j mono sign =>
      let t : MvPoly.Kernel.Term Int := (mono, if sign then c else -c)
      match slot[j]? with
      | some i => mults := mults.modify i fun (j, rows) => (j, rows.push [t])
      | none =>
        slot := slot.insert j mults.size
        mults := mults.push (j, #[[t]])
    | .one => pure ()
  let leaf := Leaf.psatz terms.toList
    (mults.toList.map fun (j, rows) =>
      (j, MvPoly.Kernel.normalize (MvPoly.Kernel.mergeRows rows.size rows.toList)))
  if leaf.check cs then return .ok (.leaf leaf)
  match assumed with
  | some c => return .ok (.split c)
  | none => return .error none

/-- The pool of a conjunct list: its factors, and the squares of the given rung. With `assume`,
the non-strict linear factors count as strict, marked as assumed. -/
def pool (cs : List Formula) (squares : List ListPoly) (assume : Bool) : Array Item := Id.run do
  let mut items := #[]
  let mut i := 0
  for c in cs do
    if let some (p, st) := factor c then
      let p := MvPoly.Kernel.normalize p
      let a := assume && !st && degree p ≤ 1
      let it : Item := ⟨p, degree p, st || a, .inl i, a⟩
      items := items.push it
    i := i + 1
  for s in squares do
    let sq := ListPoly.mul s s
    let it : Item := ⟨sq, degree sq, false, .inr s, false⟩
    items := items.push it
  return items

/-- The square families of the ladder, by index: none, differences, and for at most
`opts.centered` variables also centered differences. A family is built only when the search
reaches it, and not at all if it alone has more squares than a linear program has columns. -/
def squareFamily (n : Nat) (vars : List Nat) (opts : Options) : Nat → Option (List ListPoly)
  | 0 => some []
  | 1 =>
    let v := vars.length
    if v < 2 || opts.maxColumns < v * (v - 1) / 2 then none else
    some <| vars.flatMap fun i => (vars.filter (i < ·)).map fun j => linear n [(i, 1), (j, -1)]
  | 2 =>
    let v := vars.length
    if v < 3 || opts.centered < v ||
        opts.maxColumns < v * (v - 1) / 2 + v * ((v - 1) * (v - 2) / 2) then none else
    let pairs := vars.flatMap fun i => (vars.filter (i < ·)).map fun j => (i, j)
    some <| pairs.map (fun (i, j) => linear n [(i, 1), (j, -1)]) ++
      vars.flatMap fun k => pairs.filterMap fun (i, j) =>
        if k = i || k = j then none else some (linear n [(i, 1), (j, 1), (k, -2)])
  | _ => none

/-- The guard that leaves out square family `f` of `squareFamily`, when one does rather than
the family not applying to so few variables. -/
def squareGuard (vars : List Nat) (opts : Options) : Nat → Option Decline
  | 1 =>
    let v := vars.length
    let c := v * (v - 1) / 2
    if 2 ≤ v && opts.maxColumns < c then some (.squares opts.maxColumns c) else none
  | 2 =>
    let v := vars.length
    let c := v * (v - 1) / 2 + v * ((v - 1) * (v - 2) / 2)
    if v < 3 then none
    else if opts.centered < v then some (.centered opts.centered v)
    else if opts.maxColumns < c then some (.squares opts.maxColumns c)
    else none
  | _ => none

/-- Search for a `Leaf.psatz` refutation of `cs` over `n` coordinates, through at most `upto`
linear programs, with the non-strict linear factors assumed strict if `assume`. Returns what
was found and the index of the program that found it, or the guard at which the search ended:
the one that cut the last rung or square family short, else the ladder. -/
def leaf {M : Type → Type} [Monad M] (meter : Meter M) (n : Nat) (cs : List Formula)
    (opts : Options) (assume : Bool := false) (upto : Nat := 0) :
    M (Except Decline (Found × Nat)) := do
  -- each equation with its degree, which every rung reads
  let eqs := (cs.zipIdx.filterMap fun (c, i) => (equality c).map fun e =>
    let e := MvPoly.Kernel.normalize e
    (i, e, degree e)).toArray
  let vars := (cs.foldl (fun acc c => match factor c, equality c with
    | some (p, _), _ | none, some p => supportInto p acc.1 acc.2
    | none, none => acc) (#[], #[])).2.toList
  if opts.ladder.isEmpty then return .error (.ladder none)
  let mut t := 0
  let mut last : Decline := .ladder none
  for f in [0:3] do
    let some squares := squareFamily n vars opts f
      | if let some g := squareGuard vars opts f then last := g
        continue
    let items := pool cs squares assume
    for (k, D) in opts.ladder do
      meter.charge 0
      match ← attempt meter n cs items eqs k D opts with
      | .ok r => return .ok (r, t)
      | .error g => last := g.getD (.ladder (some (k, D)))
      t := t + 1
      if 0 < upto && upto ≤ t then return .error last
  return .error last

/-- Whether `c` is a `p ≠ 0` conjunct with `p` of degree at least two, which `splitNe` may
split. -/
def neSplit : Formula → Bool
  | .atom p .ne => 2 ≤ degree p
  | _ => false

/-- The first `p ≠ 0` conjunct with `p` of degree at least two, when there are at most three:
such a conjunct is split into `p < 0` and `p > 0`, since as the factor `p*p` it would need
products of degree at least four. -/
def splitNe (cs : List Formula) : Option Nat := Id.run do
  let mut first : Option Nat := none
  let mut count := 0
  let mut i := 0
  for c in cs do
    if let .atom p .ne := c then
      if 2 ≤ degree p then
        -- a fourth such conjunct rules the split out, so the rest need not be read
        if count == 3 then return none
        if first.isNone then first := some i
        count := count + 1
    i := i + 1
  return first

/-- `splitNe` of the conjuncts, tagged by `neSplit` when they are a sequence. -/
def nextNe : Pool → Option Nat
  | .list cs => splitNe cs
  | .seq cs => if cs.sum.nes ≤ 3 then cs.sum.ne else none

/-- Whether a formula in negation normal form has a linear atom that is non-strict, or, if
`both`, strict: inside a biconditional an atom also occurs negated, as after splitting it. -/
def weakIn (both : Bool) : Formula → Bool
  | .atom p .ge | .atom p .le => degree (MvPoly.Kernel.normalize p) ≤ 1
  | .atom p .lt | .atom p .gt => both && degree (MvPoly.Kernel.normalize p) ≤ 1
  | .and p q | .or p q => weakIn both p || weakIn both q
  | .iff p q => weakIn true p || weakIn true q
  | _ => false

/-- Whether a formula in negation normal form has a non-strict linear atom, which the search
with degeneracy splits may split, also after splitting a disjunction or a biconditional. -/
def weak (φ : Formula) : Bool := weakIn false φ

/-- Whether `weakIn` holds of some formula of `todo`, read in order, at constant native stack
(`weakGo_cons`). -/
def weakGo : List (Bool × Formula) → Bool
  | [] => false
  | (_, .atom p .ge) :: todo | (_, .atom p .le) :: todo =>
    degree (MvPoly.Kernel.normalize p) ≤ 1 || weakGo todo
  | (both, .atom p .lt) :: todo | (both, .atom p .gt) :: todo =>
    (both && degree (MvPoly.Kernel.normalize p) ≤ 1) || weakGo todo
  | (both, .and p q) :: todo | (both, .or p q) :: todo => weakGo ((both, p) :: (both, q) :: todo)
  | (_, .iff p q) :: todo => weakGo ((true, p) :: (true, q) :: todo)
  | _ :: todo => weakGo todo
termination_by todo => (todo.map fun c => 2 * sizeOf c.2 + 1).sum
decreasing_by all_goals (simp_wf; try omega)

/-- `weakGo` of a list headed by `(both, φ)` is `weakIn both φ` or `weakGo` of the rest. -/
theorem weakGo_cons : ∀ (both : Bool) (φ : Formula) (todo : List (Bool × Formula)),
    weakGo ((both, φ) :: todo) = (weakIn both φ || weakGo todo)
  | _, .atom _ .ge, _ | _, .atom _ .le, _ | _, .atom _ .lt, _ | _, .atom _ .gt, _ => by
    rw [weakGo]; rfl
  | _, .atom _ .eq, _ | _, .atom _ .ne, _ | _, .tt, _ | _, .ff, _ | _, .not _, _ => by
    simp [weakGo, weakIn]
  | both, .and p q, todo | both, .or p q, todo => by
    rw [weakGo, weakGo_cons both p, weakGo_cons both q, weakIn, Bool.or_assoc]
  | _, .iff p q, todo => by
    rw [weakGo, weakGo_cons true p, weakGo_cons true q, weakIn, Bool.or_assoc]

/-- `weak` at constant native stack (`weak_eq_weakImpl`). -/
@[inline] def weakImpl (φ : Formula) : Bool := weakGo [(false, φ)]

/-- Both tests detect weak inequalities whose normalized polynomial has total degree at most one
along conjunctions, disjunctions and biconditionals, and also detect strict inequalities of that
degree beneath a biconditional. -/
@[csimp] theorem weak_eq_weakImpl : @weak = @weakImpl := by
  funext φ; simp [weak, weakImpl, weakGo_cons, weakGo]

/-- The steps of `produceAux`: run the tasks in order, with the refutations produced so far on
the second list, newest first, and the splits left, and end with exactly one refutation, or
the guard at which the first branch without one stopped. The first visit skips the recheck if
`skip`. The arity of a visit is `n`; no task eliminates. -/
partial def produceLoop {M : Type → Type} [Monad M] (meter : Meter M) (n : Nat)
    (opts : Options) :
    List Task → List Refutation → Nat → Bool → M (Except Decline (Refutation × Nat))
  | [], [r], splits, _ => pure (.ok (r, splits))
  | .branch i :: ts, r :: l :: rs, splits, _ =>
    produceLoop meter n opts ts (.branch i l r :: rs) splits false
  | .branch _ :: _, _, _, _ | .elim _ :: _, _, _, _ | [], _, _, _ => pure (.error .internal)
  | t :: ts, rs, splits, skip => do
    -- one unit per node
    meter.charge 1
    let cs := (t.open neSplit).2
    -- refute `cs` with conjunct `i` replaced by `a`, then as the task `b` says
    let both (i : Nat) (a : Pool) (b : Task) (splits : Nat) :
        M (Except Decline (Refutation × Nat)) :=
      produceLoop meter n opts (.visit n a :: b :: .branch i :: ts) rs splits false
    if let some r := cs.closed then
      return ← produceLoop meter n opts ts (.leaf r :: rs) splits false
    if let some i := cs.nextSplit then
      match cs.get? i with
      | some (.or p q) => return ← both i (cs.expandAt neSplit i p) (.expand n cs i q) splits
      | some (.iff p q) =>
        return ← both i (cs.expandAt neSplit i (.and (nnf false p) (nnf false q)))
          (.expand n cs i (.and q p)) splits
      | _ => return .error .internal
    if let some i := nextNe cs then
      let some (.atom p .ne) := cs.get? i | return .error .internal
      return ← both i (cs.set neSplit i (.atom p .lt)) (.set n cs i (.atom p .gt)) splits
    let l := cs.toList
    match ← leaf meter n l opts (assume := 0 < splits) with
    | .ok (.leaf r, _) => produceLoop meter n opts ts (.leaf r :: rs) splits false
    | .ok (.split i, t) =>
      -- `skip`: the search without assumptions already ran on `cs`, possibly cut short by
      -- `opts.work`
      if !skip then
        if let .ok (.leaf r, _) ← leaf meter n l opts (upto := t + 1) then
          return ← produceLoop meter n opts ts (.leaf r :: rs) splits false
      match cs.get? i with
      | some (.atom p .ge) =>
        both i (cs.set neSplit i (.atom p .gt)) (.set n cs i (.atom p .eq)) (splits - 1)
      | some (.atom p .le) =>
        both i (cs.set neSplit i (.atom p .lt)) (.set n cs i (.atom p .eq)) (splits - 1)
      | _ => return .error .internal
    -- a search that ran its whole ladder with no split left, on a non-strict linear conjunct
    -- that a split could have used, stopped at the split count
    | .error g =>
      return .error (match g with
        | .ladder (some _) => if splits = 0 && l.any weak then .splits opts.splits else g
        | _ => g)

/-- Produce a refutation of `cs` over `n` coordinates: split disjunctive and biconditional
conjuncts and the `≠` conjuncts that `splitNe` picks, close constant branches, and search a Positivstellensatz
leaf for each remaining branch. With `splits` left, a leaf is searched with the non-strict
linear conjuncts assumed strict; a certificate that needs an assumption `p ≥ 0` to be strict,
and that no ordinary program up to the same one replaces, splits it into `p > 0` and `p = 0`.
Returns the refutation and the splits left, or the guard at which the search stopped. The
pending cases wait on a list of tasks (`produceLoop`), and above 16 conjuncts on a tagged
sequence (`Pool`). -/
def produceAux {M : Type → Type} [Monad M] (meter : Meter M) (n : Nat) (cs : List Formula)
    (opts : Options) (splits : Nat) (skipRecheck : Bool := false) :
    M (Except Decline (Refutation × Nat)) :=
  produceLoop meter n opts [.start n cs] [] splits skipRecheck

/-- The bits of the largest coefficient of the conjuncts' polynomials, `1` for `0`. -/
def maxBits (cs : List Formula) : Nat :=
  cs.foldl (init := 0) fun b φ =>
    (Formula.polys φ).foldl (init := b) fun b p =>
      p.foldl (init := b) fun b t => max b (t.2.natAbs.log2 + 1)

/-- A Positivstellensatz refutation of the conjunct list `cs` of arity `n`, or the guard at which
the last search stopped. If a conjunct has a non-strict linear atom and `opts.splits` is
positive, a search without degeneracy splits within `opts.work` units comes first, and then one
with up to `opts.splits` of them within `opts.splitWork` units; otherwise the search without
splits is the only one. No search runs when a coefficient has more than
`opts.coefficientBits` bits (`maxBits`). `tick` runs at every `charge`; a tactic passes
`Core.checkSystem`, so heartbeat limits and cancellation stop the search. -/
def produceM {M : Type → Type} [Monad M] (tick : M Unit) (n : Nat) (cs : List Formula)
    (opts : Options := {}) : M (Except Decline Refutation) := do
  let bits := maxBits cs
  if bits > opts.coefficientBits then return .error (.coefficientBits opts.coefficientBits bits)
  let first ← search 0 false opts.work
  -- without a non-strict linear atom, the second search would repeat the first
  if first matches .ok _ || opts.splits = 0 || !cs.any weak then return first
  search opts.splits true opts.splitWork
where
  /-- A search with `splits` degeneracy splits within `work` units; a search that found nothing
  and spent all of them reports the work bound. -/
  search (splits : Nat) (skipRecheck : Bool) (work : Nat) : M (Except Decline Refutation) := do
    match ← ((produceAux (.capped tick) n cs opts splits skipRecheck).run work).run with
    | .ok (.ok (r, _), _) => return .ok r
    | .ok (.error g, left) => return .error (if left = 0 then .work work else g)
    | .error () => return .error (.work work)

/-- `produceM` without interruption. -/
def produce (n : Nat) (cs : List Formula) (opts : Options := {}) : Except Decline Refutation :=
  Id.run (produceM (pure ()) n cs opts)

/-- `produceM` in `EIO ε`, compiled in this library: a tactic calls this rather than
`produceM` at its own monad, which would specialize the search into the tactic's module and run
it in the interpreter (see `SPEC/benchmarking.md`, "Compiled solvers called from tactics"). -/
@[noinline] def produceEIO {ε : Type} (tick : EIO ε Unit) (n : Nat) (cs : List Formula)
    (opts : Options := {}) : EIO ε (Except Decline Refutation) :=
  produceM tick n cs opts

end Hex.VirtualSubst.Psatz
