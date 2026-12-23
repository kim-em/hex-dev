/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD.Projection
public import HexCoverings.Search

@[expose] public section

/-!
Base phase, lifting and quantifier folds of a cylindrical algebraic
decomposition.

Over a sample prefix `s` of length `k` the stack for `x_k` is cut at the
distinct real roots `e₀ < … < e_{m-1}` over `s` of the projection factors of
level `k + 1` (main variable `x_k`), except that under Lazard's operator a
factor nullified over `s` contributes the roots of its Lazard evaluation and
keeps sign zero. Cell `2i` is the open sector below `eᵢ`
(cell `2m` the sector above the last root) and cell `2i + 1` is the section
at `eᵢ`. Sections are sampled at the root itself; a sector at a simple
rational in the gap when `ratBetween` finds one, and otherwise at the exact
midpoint. The base phase is the stack over the empty prefix.

Each cell records the signs of its level's factors at its sample. A factor
vanishes there exactly when it is nullified over the prefix or the cell is a
section at one of its roots, which the stack construction already knows;
every other sign is nonzero and found by interval evaluation at increasing
precision, with an exact fallback. When the atoms are signed products of
factors, truth values are read from the factor signs; otherwise the matrix
is evaluated exactly at full samples, and partial samples can use exact
evaluation of the atoms available there.

Truth values are folded from the full samples upwards: a stack for a bound
coordinate folds its cells with that coordinate's quantifier, true when some
(`∃`) or every (`∀`) cell is. In *partial* mode (Collins and Hong 1991) the
fold over a stack stops at the first cell that decides it, and a cell over
which every free coordinate is assigned and whose matrix value is already
fixed is not lifted. Free coordinates are always lifted to full stacks, so
that their cells can be described by sign conditions.
-/

namespace Hex.CAD

open Hex Hex.RealFormula Hex.Coverings

variable {N : Nat}

/-! # Signs of projection factors -/

/-- Product of rational intervals. -/
def imul (a b : Rat × Rat) : Rat × Rat :=
  let ps := [a.1 * b.1, a.1 * b.2, a.2 * b.1, a.2 * b.2]
  (ps.foldl min (a.1 * b.1), ps.foldl max (a.1 * b.1))

/-- Rational enclosure of `p` from rational enclosures `bs` of a coordinate prefix that contains
every coordinate `p` depends on (coordinates past `bs` are ignored). -/
def polyBox (bs : Array (Rat × Rat)) (p : Poly N) : Rat × Rat :=
  p.termsList.foldl (fun acc (m, c) =>
    let mb := (List.range bs.size).foldl (fun b i =>
      (List.range (m.toArray.getD i 0)).foldl (fun b _ => imul b bs[i]!) b)
      ((c : Rat), (c : Rat))
    (acc.1 + mb.1, acc.2 + mb.2)) (0, 0)

/-- Sign of a polynomial of level at most `t.size` that does not vanish at
`t`: up to ten interval evaluations at doubling precision, each after a `tick`, then exact
evaluation (`Sample.signM tick`). -/
def nonzeroSignM {m : Type → Type} [Monad m] (tick : m Unit) (t : Array RAN) (p : Poly N) :
    m Int :=
  go 10 32
where
  /-- At most `fuel` interval evaluations from precision `prec`, ticking before each and doubling
  the precision while the interval contains zero; the sign as soon as it excludes zero, and
  `Sample.signM tick` when the fuel runs out. -/
  go : Nat → Int → m Int
    | 0, _ => Sample.signM tick t p
    | fuel + 1, prec => do
      tick
      let (lo, hi) := polyBox (t.map (ratBounds · prec)) p
      if decide (0 < lo) then return 1 else if decide (hi < 0) then return -1
      else go fuel (2 * prec)

/-- The stack for `x_k` over a prefix of length `k`: its sorted distinct boundaries, the roots
of the nonzero specializations of the factors and, under Lazard's operator, of the Lazard
evaluations of nullified factors; and, for each factor, the indices of its roots, or `none` if
it is nullified over the prefix. -/
structure Stack where
  /-- The sorted distinct boundaries of the stack. -/
  roots : Array RAN
  /-- For each factor, the indices in `roots` of its roots, or `none` if it is nullified over
  the prefix. -/
  zeros : Array (Option (Array Nat))

/-- The terms of `p` grouped by their exponents in the coordinates after
`x_j`, as polynomials in `x_0, …, x_j`. -/
def groupAfter (j : Nat) (p : Poly N) : List (Poly N) :=
  let low (m : Mono N) : Mono N :=
    Vector.ofFn fun i => if i.val ≤ j then m.toArray.getD i.val 0 else 0
  let groups := p.termsList.foldl (fun (acc : Std.HashMap (List Nat) (List (Mono N × Int))) (m, c) =>
    acc.alter (m.toList.drop (j + 1)) fun ts => some ((low m, c) :: ts.getD [])) {}
  groups.toList.map fun (_, ts) => MvPoly.ofTerms ts

/-- The divided derivative `(1 / v!) ∂^v p / ∂x_j^v`: a term with coefficient `c` and exponent
`e ≥ v` in `x_j` becomes one with coefficient `c · binom(e, v)` and exponent `e - v`. -/
def divDerivIn (j v : Nat) (p : Poly N) : Poly N :=
  MvPoly.ofTerms (p.termsList.filterMap fun (m, c) =>
    let e := m.toArray.getD j 0
    if e < v then none else some (Poly.setExp j (e - v) m, c * (Hex.Nat.binom e v : Int)))

/-- Lazard's evaluation of `p` over the prefix `s` (McCallum, Parusiński and
Paunescu 2019): for nonzero `p`, one exponent per prefix coordinate and the
integer polynomial obtained by applying those divided derivatives, whose
specialization at `s` is the Lazard evaluation and is not identically zero. For each
prefix coordinate `x_j` in turn, `p` is replaced by its lowest-order divided
derivative in `x_j` that does not vanish identically at `x_0 = s₀, …,
x_j = s_j`: dividing by `(x_j - s_j)^v` and substituting `x_j = s_j` is the
`v`-th divided derivative at `s_j`. The exact evaluations run through
`Sample.evalM tick`. -/
def lazardExpsM {m : Type → Type} [Monad m] (tick : m Unit) (s : Array RAN) (p : Poly N) :
    m (List Nat × Poly N) := do
  let mut g := p
  let mut vs : Array Nat := #[]
  for j in [0:s.size] do
    let t := s.extract 0 (j + 1)
    -- Differentiation in `x_j` commutes with grouping by the later exponents.
    let groups := groupAfter j g
    let mut v := 0
    for _ in [0:Poly.degIn j g] do
      tick
      if ← groups.allM (fun q => return (← Sample.evalM tick t (divDerivIn j v q)) == 0) then
        v := v + 1
      else break
    if v > 0 then g := divDerivIn j v g
    vs := vs.push v
  return (vs.toList, g)

/-- `lazardExpsM` without interruption points. -/
def lazardExps (s : Array RAN) (p : Poly N) : List Nat × Poly N :=
  Id.run (lazardExpsM (pure ()) s p)

/-- The divided-derivative polynomial whose specialization at `s` is Lazard's evaluation of `p`
over `s` (`lazardExps`). -/
def lazardEval (s : Array RAN) (p : Poly N) : Poly N := (lazardExps s p).2

/-- Build the stack of `ps` over `s`. Under Lazard's operator a nullified
factor contributes the roots of its Lazard evaluation; its sign is still
zero throughout the cylinder. `tick` runs before each factor's root isolation. -/
def stackOfM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (s : Array RAN) (ps : Array (Poly N))
    (op : Operator := .collins) : m Stack := do
  let per : Array (Option (Array RAN) × Array RAN) ← ps.mapM fun p => do
    tick
    let cs ← specializeM tick s p
    tick
    if cs.all (· == 0) then
      if op = .lazard then
        let g := (← lazardExpsM tick s p).2
        tick
        return (none, ← rootsOverM tick s g)
      else return (none, #[])
    else
      let rs ← rootsWithM tick s p cs
      return (some rs, rs)
  let all := per.foldl (fun acc o => acc ++ o.2) #[]
  let sorted := all.toList.mergeSort fun a b => decide (a ≤ b)
  let es := sorted.foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
  return ⟨es, per.map (·.1.map (·.map (indexIn es)))⟩
where
  /-- Index of `r` in the sorted array `es`, by binary search. -/
  indexIn (es : Array RAN) (r : RAN) : Nat := Id.run do
    let mut lo := 0
    let mut hi := es.size
    for _ in [0:es.size.log2 + 2] do
      if lo + 1 ≥ hi then break
      let mid := (lo + hi) / 2
      if decide (r < es[mid]!) then hi := mid else lo := mid
    return lo

/-- `stackOfM` without interruption points. -/
def stackOf (s : Array RAN) (ps : Array (Poly N)) (op : Operator := .collins) : Stack :=
  Id.run (stackOfM (pure ()) s ps op)

/-- Signs of the stack's factors at the sample `t` of cell `i`, through `nonzeroSignM tick`. -/
def Stack.signsM {m : Type → Type} [Monad m] (tick : m Unit) (st : Stack) (ps : Array (Poly N))
    (i : Nat) (t : Array RAN) : m (Array Int) :=
  ps.mapIdxM fun j p => match st.zeros[j]! with
    | none => pure 0
    | some zs => if i % 2 = 1 && zs.contains (i / 2) then pure 0 else nonzeroSignM tick t p

/-- Signs of the stack's factors at the sample `t` of cell `i`. -/
def Stack.signs (st : Stack) (ps : Array (Poly N)) (i : Nat) (t : Array RAN) : Array Int :=
  Id.run (st.signsM (pure ()) ps i t)

/-- Sorted distinct real roots in `x_k` of the nonzero specializations of `ps` over a prefix
of length `k`. -/
def stackRoots (s : Array RAN) (ps : List (Poly N)) : Array RAN :=
  (stackOf s ps.toArray).roots

/-- Sample of cell `i` of the stack cut at the sorted roots `es`. -/
def cellSample (es : Array RAN) (i : Nat) : RAN :=
  if i % 2 = 1 then es[i / 2]!
  else ratBetween (if i = 0 then none else es[i / 2 - 1]?) es[i / 2]?

/-! # Atoms as products of projection factors -/

/-- An atom whose polynomial is `c · ∏ f^e` over projection factors `f`,
each given by its projection row `l` (zero-based, main variable `x_l`) and its index `j`
there. -/
structure AtomInfo where
  /-- The comparison of the atom's polynomial with zero. -/
  cmp : Cmp
  /-- Sign of the constant `c`. -/
  unit : Int
  /-- `(l, j, e)`. -/
  factors : Array (Nat × Nat × Nat)
  /-- Length of the coordinate prefix needed to evaluate the atom: zero for a constant, and
  one plus the largest coordinate index occurring otherwise. -/
  level : Nat

/-- The matrix with atoms read through the factor table. -/
inductive Matrix where
  | atom (a : AtomInfo)
  | tt | ff
  | not (p : Matrix)
  | and (p q : Matrix)
  | or (p q : Matrix)
  | iff (p q : Matrix)

/-- Express an atom over the factor table, or fail if its factorization
is not a constant times a product of table entries, running `tick` through the
factorization. -/
def AtomInfo.ofAtomM {m : Type → Type} [Monad m] [Coverings.Factorizer m] (tick : m Unit) (P : Projection N)
    (a : Atom N) : OptionT m AtomInfo := do
  if a.p = 0 then return ⟨a.cmp, 0, #[], 0⟩
  let mut q := a.p
  let mut fs : Array (Nat × Nat × Nat) := #[]
  let mut level := 0
  for f in (← (Coverings.Factorizer.factors tick a.p : m _)) do
    let l := Poly.level f - 1
    let some j := (P.level l).findIdx? (· == f) | failure
    let mut e := 0
    for _ in [0:a.p.totalDegree] do
      match MvPoly.divExact? q f with
      | some q' => q := q'; e := e + 1
      | none => break
    if e = 0 then failure
    fs := fs.push (l, j, e)
    level := max level (l + 1)
  let some c := constValue? q | failure
  if c = 0 then failure
  return ⟨a.cmp, if c < 0 then -1 else 1, fs, level⟩

/-- Read every atom through the factor table, or fail, running `tick` through the
atom factorizations. -/
def Matrix.ofQFM {m : Type → Type} [Monad m] [Coverings.Factorizer m] (tick : m Unit) (P : Projection N) :
    QF N → OptionT m Matrix
  | .atom a => return .atom (← AtomInfo.ofAtomM tick P a)
  | .tt => pure .tt | .ff => pure .ff
  | .not p => return .not (← ofQFM tick P p)
  | .and p q => return .and (← ofQFM tick P p) (← ofQFM tick P q)
  | .or p q => return .or (← ofQFM tick P p) (← ofQFM tick P q)
  | .iff p q => return .iff (← ofQFM tick P p) (← ofQFM tick P q)

/-- Sign of an atom from the factor signs `rows` of the levels `1, …, rows.size` (coordinates `x₀`
to `x_{rows.size - 1}`),
or `none` if it depends on a later coordinate. -/
def AtomInfo.sign? (a : AtomInfo) (rows : Array (Array Int)) : Option Int :=
  if a.level > rows.size then none
  else some (a.factors.foldl (fun acc (l, j, e) => acc * rows[l]![j]! ^ e) a.unit)

/-- Three-valued truth from the factor signs `rows` of the levels `1, …, rows.size`. -/
def Matrix.eval (rows : Array (Array Int)) : Matrix → Option Bool
  | .atom a => (a.sign? rows).map a.cmp.holds
  | .tt => some true | .ff => some false
  | .not p => (p.eval rows).map (!·)
  | .and p q => match p.eval rows, q.eval rows with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or p q => match p.eval rows, q.eval rows with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .iff p q => match p.eval rows, q.eval rows with
    | some a, some b => some (a == b)
    | _, _ => none

/-! # Cells and lifting -/

/-- A cell of the decomposition: its index in its stack, its sample
coordinate, the signs of its level's projection factors at the sample, its
truth value and its lifted stack. The truth value is meaningful at bound
levels and at the last free coordinate; earlier free levels store `true` as
a placeholder. A cell that was not lifted has no children. -/
inductive Tree where
  | node (index : Nat) (sample : RAN) (signs : Array Int) (truth : Bool)
      (children : Array Tree)
  deriving Inhabited

namespace Tree

/-- The cell's index in its stack: even for a sector, odd for a root. -/
def index : Tree → Nat | .node i _ _ _ _ => i
/-- The sample of the cell's coordinate. -/
def sample : Tree → RAN | .node _ s _ _ _ => s
/-- The signs of this level's projection factors at the sample prefix ending at this cell. -/
def signs : Tree → Array Int | .node _ _ g _ _ => g
/-- The truth value recorded for the cell (a placeholder `true` at free levels before the
last). -/
def truth : Tree → Bool | .node _ _ _ t _ => t
/-- The cells of the stack lifted over the cell, empty if it was not lifted. -/
def children : Tree → Array Tree | .node _ _ _ _ cs => cs

end Tree

/-- A free cell: a cell of the last free coordinate (or, with no free coordinates, the one cell
with empty sample and signature), with its full sample, its
signature (the signs of the projection factors of the free levels, lowest
level first) and the truth value of the formula on it. -/
structure FreeCell where
  /-- The full sample of the free coordinates. -/
  sample : Array RAN
  /-- The signs of the projection factors of the free levels, lowest level first. -/
  signature : Array Int
  /-- The truth value of the formula on the cell. -/
  truth : Bool
  deriving Inhabited

/-- Whether to lift every cell or only the cells needed for the truth values. -/
inductive Mode where
  | full | «partial»
  deriving DecidableEq, Repr, Inhabited

/-- Decomposition counters. -/
structure Stats where
  /-- Cells constructed at each level (`cells[k]` in coordinate `x_k`). -/
  cells : Array Nat := #[]
  /-- Nonterminal cells whose matrix value was fixed from their prefix, so that their stack was
  skipped in partial mode. -/
  truncated : Nat := 0
  deriving Inhabited, Repr

/-- Total number of cells constructed. -/
def Stats.total (st : Stats) : Nat := st.cells.foldl (· + ·) 0

/-- The input of a lifting run. -/
structure Problem (N : Nat) where
  /-- Number of free coordinates; coordinates `free, …, N - 1` are bound. -/
  free : Nat
  /-- Quantifier of coordinate `free + j`, outermost first. -/
  quantifiers : Array Quantifier
  /-- The quantifier-free matrix over all `N` coordinates. -/
  matrix : QF N
  /-- The matrix over the factor table; `none` falls back to exact
  evaluation of the atoms at the samples. -/
  factored : Option Matrix
  /-- Prepared atoms for the exact partial-evaluation fallback, used when `factored` is
  `none`. -/
  prepared : Thunk (Prepared N)
  /-- The projection factors the cells are sign-invariant for. -/
  projection : Projection N
  /-- Whether every cell is lifted or only those needed for the truth values. -/
  mode : Mode

/-- Truth value at a full sample: from the factor signs `rows` when the factored matrix decides
it, and otherwise by exact evaluation of the matrix through `holdsAtM tick`. -/
def Problem.holdsM {m : Type → Type} [Monad m] (tick : m Unit) (P : Problem N)
    (rows : Array (Array Int)) (t : Array RAN) : m Bool :=
  match P.factored.bind (·.eval rows) with
  | some b => pure b
  | none => holdsAtM tick t P.matrix

/-- Truth value at a partial sample when the atoms available there fix it: through the factored
matrix and the factor signs `rows`, or, without one, by exact evaluation through `evalKM tick`;
`none` when the available atoms leave it undetermined. -/
def Problem.fixedM {m : Type → Type} [Monad m] (tick : m Unit) (P : Problem N)
    (rows : Array (Array Int)) (t : Array RAN) : m (Option Bool) :=
  match P.factored with
  | some m => pure (m.eval rows)
  | none => return match ← evalKM tick t P.prepared.get with
    | .tt _ => some true | .ff _ => some false | .unknown => none

/-- The lifting monad over `m`: errors and counters. -/
abbrev LiftT (m : Type → Type) := ExceptT String (StateT Stats m)

/-- Count a cell of coordinate `x_k` in `Stats.cells[k]`, extending the array with zeros as
needed. -/
def countCell {m : Type → Type} [Monad m] (k : Nat) : LiftT m Unit := do
  let st ← get
  let cells := if st.cells.size ≤ k then st.cells ++ Array.replicate (k + 1 - st.cells.size) 0
    else st.cells
  set { st with cells := cells.modify k (· + 1) }

/-- Lift over the prefix `s` of length `k`, whose factor signs at each level
are `rows`, running `tick` before each cell. Returns the lifted stack and the
fold of its truth values (`true` for free levels, where it is unused). -/
def liftStack {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (P : Problem N) :
    Nat → Array RAN → Array (Array Int) → LiftT m (Array Tree × Bool)
  | 0, _, _ => throw "lifting fuel exhausted"
  | fuel + 1, s, rows => do
    tick
    let k := s.size
    let ps := (P.projection.level k).toArray
    let st ← stackOfM (tick : m Unit) s ps P.projection.operator
    if P.projection.operator = .mcCallum && st.zeros.any (·.isNone) then
      throw operatorRefused
    let bound := k ≥ P.free
    let q := P.quantifiers.getD (k - P.free) .existsReal
    let mut out : Array Tree := #[]
    let mut acc := match q with | .existsReal => false | .forallReal => true
    for i in [0:2 * st.roots.size + 1] do
      tick
      countCell k
      let x := cellSample st.roots i
      let t := s.push x
      let signs ← st.signsM tick ps i t
      let rows' := rows.push signs
      let node ← if t.size = N then
          pure (Tree.node i x signs (← P.holdsM tick rows' t) #[])
        else
          let fixed ← if P.mode = .partial && t.size ≥ P.free then P.fixedM tick rows' t
            else pure none
          match fixed with
          | some b => do
            modify fun st => { st with truncated := st.truncated + 1 }
            pure (Tree.node i x signs b #[])
          | none => do
            let (cs, b) ← liftStack tick P fuel t rows'
            pure (Tree.node i x signs b cs)
      out := out.push node
      if bound then
        acc := match q with
          | .existsReal => acc || node.truth
          | .forallReal => acc && node.truth
        if P.mode = .partial then
          match q, acc with
          | .existsReal, true => break
          | .forallReal, false => break
          | _, _ => pure ()
    return (out, if bound then acc else true)

/-- The cells of the last free coordinate, in stack order, with their full
samples and signatures, running `tick` before each cell visited. A formula without
free coordinates has the single empty cell. -/
def freeCellsM {m : Type → Type} [Monad m] (tick : m Unit) (free : Nat) (root : Array Tree)
    (rootTruth : Bool) : m (Array FreeCell) :=
  if free = 0 then pure #[⟨#[], #[], rootTruth⟩] else go free #[] #[] root
where
  /-- The walk below a prefix `s` of length `free - fuel`. -/
  go : Nat → Array RAN → Array Int → Array Tree → m (Array FreeCell)
    | 0, _, _, _ => pure #[]
    | fuel + 1, s, sig, ts =>
      ts.foldlM (fun acc t => do
        tick
        let s' := s.push t.sample
        let sig' := sig ++ t.signs
        if s'.size = free then return acc.push ⟨s', sig', t.truth⟩
        else return acc ++ (← go fuel s' sig' t.children)) #[]

/-- `freeCellsM` without interruption points. -/
def freeCells (free : Nat) (root : Array Tree) (rootTruth : Bool) : Array FreeCell :=
  Id.run (freeCellsM (pure ()) free root rootTruth)

end Hex.CAD
