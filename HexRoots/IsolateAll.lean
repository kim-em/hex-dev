/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRoots.Refine
public import HexRoots.SimpleRoot
public import HexRoots.Seed

public section

/-!
The end-to-end drivers `isolateAll?`, `ZPoly.isolateComplexRoots?`, and `isolateOne?`, thin
wrappers over the shared refinement loops.

`isolateAll?` globally refines and reglues an arbitrary worklist through
`completenessDepth`, then continues until every component certifies at prec
at least `target` with pairwise disjoint circumscribed discs. It sizes the
fuel from the worklist's coarsest prec so the loop reaches
`stopDepth p target` before giving up. `ZPoly.isolateComplexRoots?` is the all-atoms driver for
polynomials with only simple roots, with
`target := max atom_prec (separationDepth p)`. It first tries the
seeded run `Seed.atoms?` (floating-point estimates, or the exact rational root of a linear
polynomial; none for the NK-only strategy), kept only when the executable check
`Seed.accepts` passes, and otherwise starts the exact driver from
`Component.cauchy` and requires every result to be an atom. The degenerate
inputs are pinned: a nonzero constant to `some #[]`, the zero polynomial to
`none`. `ZPoly.isolateWith?` is the same driver with the estimator as a
parameter.

`isolateOne?` starts its search from a caller-selected square and returns the
first atom found, refined only to the precision needed by `SimpleRoot`. Its
atom certificate says that one region contains exactly one simple root, so it
does not pay for a complete pairwise-disjoint family. The returned atom need
not remain inside the seed: subdivision retains squares whose tests cannot yet
discard them, and certification uses their circumscribed discs.
-/
namespace Hex

/-- Extract an atom from a certified result, failing on clusters. -/
@[expose] def Certified.asAtom? {p : ZPoly} : Certified p →
    Option (DyadicRootIsolation p)
  | .atom iso => some iso
  | .cluster _ => none

/-- Refine every component to precision at least `target` and require the
circumscribed discs of the certified squares to be pairwise disjoint. Before
`completenessDepth`, refinement is global so rootless survivor halos rejoin the
root-bearing component. The fuel is sized from the worklist's coarsest
precision so the loop reaches `stopDepth p target`. `none` means the full
emission condition was not reached within that fuel bound. -/
@[expose] def isolateAll? (p : ZPoly) (target : Int) (worklist : Array Component)
    (strategy : AtomStrategy := .nkThenPellet) :
    Option (Array (Certified p)) :=
  let start := worklist.foldl (fun m c => min m c.prec)
    ((worklist[0]?.map (·.prec)).getD 0)
  isolateLoop p target strategy (fuelFor p target start) worklist

/-- The final check on seeded atoms: exactly `p.natDegree` of them, each at
precision at least `target`, with pairwise disjoint circumscribed discs.
Every atom certifies one root in its disc, so a passing family contains
`p.natDegree` distinct roots, which are all of them. -/
@[expose] def Seed.accepts {p : ZPoly} (target : Int)
    (atoms : Array (DyadicRootIsolation p)) : Bool :=
  atoms.size == p.natDegree && atoms.all (target ≤ ·.square.prec) &&
    pairwiseDisjoint (atoms.map (·.square))

/-- The atom of a linear polynomial `a·x + b`, at precision `target`: the
square of half-width `2^{−target}` centred at `−b/a` rounded down to
`target + 2` bits, kept only when it certifies: by
{name}`Hex.certifyPelletAtom?` for the Pellet-only strategy, and by
{name}`Hex.certifyAtom?` otherwise. The rounding error is below a quarter of
the half-width, so the check passes in one Taylor shift. For a root far from
the origin, subdividing down from the root-bound square would instead take
about `rootBoundExp p + target` levels on integers of that many bits. -/
@[expose] def Seed.linear? (p : ZPoly) (target : Int) (strategy : AtomStrategy) :
    Option (Array (DyadicRootIsolation p)) :=
  let s : DyadicSquare :=
    ⟨(-(p.coeff 0 : Rat) / (p.coeff 1 : Rat)).toDyadic (target + 2), 0, target⟩
  (match strategy with
    | .pellet => certifyPelletAtom? p s
    | .nk | .nkThenPellet => certifyAtom? p s).map (#[·])

/-- Floating-point-seeded isolation: run {name}`Hex.isolateAll?` separately
from each component of the guided coarse worklist {name}`Hex.Seed.work?`
built from `estimate p` down to {name}`Hex.Seed.depth` of the target, and
collect the atoms, giving up as soon as a result
is a cluster or there are more atoms than the degree. Nothing here is
trusted; the caller accepts the result only through
{name}`Hex.Seed.accepts`. A linear polynomial is seeded by
{name}`Hex.Seed.linear?` instead, without the estimator. The NK-only strategy
is not seeded and does not evaluate the estimator. -/
@[expose] def Seed.atoms? (p : ZPoly) (target : Int) (strategy : AtomStrategy)
    (hd : 0 < p.natDegree) (estimate : ZPoly → Array Seed.Approx) :
    Option (Array (DyadicRootIsolation p)) :=
  match strategy with
  | .nk => none
  | .pellet | .nkThenPellet =>
    if p.natDegree = 1 then Seed.linear? p target strategy else do
    let work ← Seed.work? p hd (estimate p) (Seed.depth target)
    work.foldlM (init := #[]) fun acc c => do
      let rs ← isolateAll? p target #[c] strategy
      let atoms := acc ++ (← rs.mapM Certified.asAtom?)
      if atoms.size ≤ p.natDegree then some atoms else none

/-- The exact all-atoms isolation from {name}`Hex.Component.cauchy`. -/
@[expose] def exactAtoms? (p : ZPoly) (target : Int) (strategy : AtomStrategy)
    (hd : 0 < p.natDegree) : Option (Array (DyadicRootIsolation p)) :=
  (isolateAll? p target #[Component.cauchy p hd] strategy).bind fun rs =>
    rs.mapM Certified.asAtom?

/-- All-atoms isolation with a supplied root estimator, with
    `target := max atom_prec (separationDepth p)`. The seeded run
    {name}`Hex.Seed.atoms?` with `estimate` is tried first and kept when it
    passes {name}`Hex.Seed.accepts`; otherwise {name}`Hex.exactAtoms?` runs
    {name}`Hex.isolateAll?` from {name}`Hex.Component.cauchy` and requires
    every result to be an atom. The companion proves soundness and
    completeness for every estimator, so the estimates are never trusted.
    `none` if {name}`Hex.isolateAll?` fails or (impossible for squarefree
    `p`, proven in the companion) some result is a `k ≥ 2` cluster.
    {name}`Hex.HasOnlySimpleRoots` does not force positive degree, so the degenerate
    inputs are pinned here: a nonzero constant returns `some #[]` (no roots to
    isolate), and the zero polynomial returns `none`. -/
@[expose] def ZPoly.isolateWith? (p : ZPoly) (_h : HasOnlySimpleRoots p) (atom_prec : Int)
    (estimate : ZPoly → Array Seed.Approx) (strategy : AtomStrategy := .nkThenPellet) :
    Option (Array (DyadicRootIsolation p)) :=
  if hd : 0 < p.natDegree then
    let target := max atom_prec (separationDepth p : Int)
    match Seed.atoms? p target strategy hd estimate with
    | some atoms => if Seed.accepts target atoms then some atoms
        else exactAtoms? p target strategy hd
    | none => exactAtoms? p target strategy hd
  else if p.size = 0 then none else some #[]

/-- All-atoms output for polynomials with only simple roots:
    {name}`Hex.ZPoly.isolateWith?` seeded by the Aberth estimates
    {name}`Hex.Seed.approx` (a linear polynomial is seeded by its rational root
    instead). Every result is an atom at precision at least
    `max atom_prec (separationDepth p)`; a nonzero constant returns `some #[]`
    and the zero polynomial returns `none`. -/
@[expose] def ZPoly.isolateComplexRoots? (p : ZPoly) (h : HasOnlySimpleRoots p) (atom_prec : Int)
    (strategy : AtomStrategy := .nkThenPellet) :
    Option (Array (DyadicRootIsolation p)) :=
  p.isolateWith? h atom_prec Seed.approx strategy

/-- Start a local search for one simple root from a caller-selected square and
    refine its atom to at
    least `max atomPrec (mahlerPrec p)`. This is a deliberately local search:
    unlike {name}`Hex.ZPoly.isolateComplexRoots?`, it neither certifies every root nor establishes
    pairwise disjointness against roots outside the returned atom. The
    self-contained {name}`Hex.AtomCertificate` is exactly the weaker fact
    needed by {name}`Hex.SimpleRoot.mk`. The returned atom is not promised to
    lie inside `seed`; `seed` selects the initial search region. `none` means
    the search was exhausted or the bounded search did not find an atom. -/
@[expose] def isolateOne? (p : ZPoly) (atomPrec : Int) (seed : DyadicSquare)
    (strategy : AtomStrategy := .nkThenPellet) : Option (RefinedIsolation p) := do
  let target := max atomPrec (mahlerPrec p : Int)
  let iso ← findAtomLoop p target strategy (fuelFor p target seed.prec)
    #[{ squares := #[seed], candidateK := 1 }]
  iso.toRefined?

/-- Refine a refined isolation, staying in the refined type and returning
    the proof that the result isolates the same root. The refinement target
    is floored at `mahlerPrec p` so the subtype re-wrap always succeeds on a
    `some`, and the identity proof comes from the decidable `Intersects`
    re-check via `Quot.sound`. This is the threading-pattern operation the
    `SimpleRoot` module docstring describes: refine once, store the returned
    representative, and substitute it wherever the original was used. -/
@[expose] def RefinedIsolation.refineTo? {p : ZPoly} (r : RefinedIsolation p)
    (target : Int) (strategy : AtomStrategy := .nkThenPellet) :
    Option {r' : RefinedIsolation p // SimpleRoot.mk r' = SimpleRoot.mk r} := do
  let iso' ← r.1.refineTo? (max target (mahlerPrec p : Int)) strategy
  if h : (mahlerPrec p : Int) ≤ iso'.square.prec then
    let r' : RefinedIsolation p := ⟨iso', h⟩
    if hI : Intersects r' r then
      some ⟨r', Quot.sound hI⟩
    else none
  else none

end Hex
