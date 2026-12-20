/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealRoots
public import HexRealRoots.TarskiTests
public meta import HexRealRoots.Isolate
public meta import HexRealRoots.IsolateDescartes
public meta import HexRealRoots.IsolateSturm
public meta import HexRealRoots.Mobius
public meta import HexRealRoots.Prec
public meta import HexRealRoots.Refine
public meta import HexRealRoots.SimpleRealRoot

public section

/-!
Core conformance checks for `HexRealRoots`.

Oracle: core uses Lean-only checks (Sturm counts, exact dyadic evaluation, and
agreement of the Sturm engine's isolation count with the driver's are their own
algebraic oracle); the CI oracle profile uses `python-flint`
(`fmpz_poly.factor()` and `fmpz_poly.complex_roots()`) via
`scripts/oracle/realroots_flint.py`.
Mode: always for core, `if_available` for the `python-flint` oracle profile.

Covered operations:
- `Hex.ZPoly.tarskiQuery`, `Hex.IntTarskiCertificate.certify`, `Hex.IntTarskiCertificate.check`
  and the generic endpoint/query replay APIs, through `HexRealRoots.TarskiTests`.
- `Hex.ZPoly.evalDyadic`
- `Hex.dyadicSign`
- `Hex.signVar`
- `Hex.ZPoly.spem`
- `Hex.ZPoly.sturmChain`
- `Hex.sturmVarAt`, `Hex.sturmVarNegInf`, `Hex.sturmVarPosInf`
- `Hex.ZPoly.sturmCount`, `Hex.ZPoly.rootCount`
- `Hex.mobiusTransform`, `Hex.descartesVar`
- `Hex.twoPow`, `Hex.ceilLog2Nat`, `Hex.ceilLog2Dyadic`
- `Hex.rootBound`, `Hex.sepPrec`, `Hex.isolationDepth`
- `Hex.ZPoly.isolateSturm?`, `Hex.ZPoly.isolateDescartes?`, `Hex.ZPoly.isolateRealRoots?`
- `Hex.RealRootIsolation.refine1`, `Hex.RealRootIsolation.refineTo`
- `Hex.RealRootIsolation.refined`
- `Hex.RefinedRealIsolation.sameRoot` (and the `Overlaps` decidability instance)
- `Hex.ZPoly.squareFreeCore` (the non-square-free fallback the drivers document)

Covered properties:
- Signed queries and literal replay cover zero queries, common factors,
  nonconstant terminal gcds, infinities, noncanonical coefficients and exact
  context binding. Corrupted scales, terminal identities and signs are rejected.
  The independent FLINT query oracle is wired through `EmitFixtures.lean`.
- `evalDyadic` is exact: the sign at a dyadic point matches the hand-computed
  value, hitting `0` exactly at a rational root.
- `signVar` skips zeros: the variation count of `(+, 0, −)` is `1`.
- `ZPoly.sturmCount` is additive across a split point:
  `count (a, c] = count (a, b] + count (b, c]`.
- `ZPoly.rootCount` equals the number of real roots and equals the isolation count of
  `ZPoly.isolateRealRoots?` (completeness certificate).
- Every emitted isolation brackets a genuine sign change of `evalDyadic` (or a
  root exactly at the included upper endpoint), so a real root sits in each
  half-open interval.
- Emitted isolations are ordered and pairwise disjoint (`upperᵢ ≤ lowerᵢ₊₁`).
- The Sturm engine returns `some` and agrees with `ZPoly.isolateRealRoots?` on the isolation
  *count* (the intervals themselves need not coincide, and do not for
  `x³ − x − 1`).
- `mobiusTransform` produces the literal SPEC numerator on committed intervals,
  and `descartesVar` of it discards (`V = 0`) an interval with no roots.
- `spem` is the sign-managed pseudo-remainder (a positive multiple of the
  rational remainder), and `sturmChain` ends in a nonzero constant for a
  square-free positive-degree input.
- `refine1` halves the interval width and preserves the root; `refineTo`
  reaches the requested width and is the identity on an already-satisfied
  target; `refined` packages an isolation below separation precision and
  returns a subinterval of its input; `sameRoot` identifies two isolations of
  the same root and separates isolations of distinct roots.
- The non-square-free input is rejected by both engines while its
  `squareFreeCore` isolates; `squareFreeCore` is the identity on already
  square-free primitive inputs and strips repeated factors otherwise.

Covered edge cases:
- the zero polynomial (`ZPoly.isolateRealRoots? = none`) and a nonzero constant
  (`ZPoly.isolateRealRoots?` is `some` with an empty isolation array).
- a linear polynomial whose single root is captured by the whole initial
  interval without any bisection.
- a dyadic root that a bisection midpoint hits exactly (`2x² − 5x + 2`, and the
  midpoint-root refinement of `2x − 1`).
- adjacent isolations that share the endpoint `0` (`x² − x`).
- polynomials with no real roots (`x² + 1`, the cyclotomic `Φ₅`).
- roots clustering near `±1` (Chebyshev `T₅`).
- a non-square-free input rejected by both engines (`(x − 1)²(x + 1)`).
- a degree-8 fixture with eight integer roots (`∏_{k=1}^{8} (x − k)`).
-/

namespace Hex
namespace RealRootsConformance

open Hex.RealRootIsolation

/-! # Dyadic literals used in the expected interval endpoints. -/

/-- The integer dyadic `n`. -/
private def di (n : Int) : Dyadic := Dyadic.ofInt n
/-- The dyadic `n / 2`. -/
private def half (n : Int) : Dyadic := (Dyadic.ofInt n) >>> (1 : Int)
/-- The dyadic `n / 4`. -/
private def quarter (n : Int) : Dyadic := (Dyadic.ofInt n) >>> (2 : Int)

/-! # Committed fixtures.

Each polynomial is stored once, in ascending-degree coefficient order. The
factored form and real roots are named in the comment so the expectations below
are hand/oracle derivable, not read back off the engine. -/

/-- `x − 5`; single real root at `5`. -/
private def linear : ZPoly := DensePoly.ofCoeffs #[(-5 : Int), 1]
/-- `x² − 1`; real roots `±1`. -/
private def quadPair : ZPoly := DensePoly.ofCoeffs #[(-1 : Int), 0, 1]
/-- `x² + 1`; no real roots. -/
private def quadNone : ZPoly := DensePoly.ofCoeffs #[(1 : Int), 0, 1]
/-- `x³ − x`; real roots `−1, 0, 1`. -/
private def cubicTriple : ZPoly := DensePoly.ofCoeffs #[(0 : Int), -1, 0, 1]
/-- `x³ − x − 1`; one real root near `1.3247`. -/
private def cubicSingle : ZPoly := DensePoly.ofCoeffs #[(-1 : Int), -1, 0, 1]
/-- `(2x − 1)(x − 2) = 2x² − 5x + 2`; real roots `1/2` and `2` (the root `2` is
a bisection midpoint hit exactly). -/
private def dyadicMidpoint : ZPoly := DensePoly.ofCoeffs #[(2 : Int), -5, 2]
/-- `x(x − 1) = x² − x`; real roots `0` and `1`; the two isolations share the
endpoint `0`. -/
private def sharedEndpoint : ZPoly := DensePoly.ofCoeffs #[(0 : Int), -1, 1]
/-- Chebyshev `T₅ = 16x⁵ − 20x³ + 5x`; five real roots clustering in `[−1, 1]`. -/
private def chebyshev5 : ZPoly := DensePoly.ofCoeffs #[(0 : Int), 5, 0, -20, 0, 16]
/-- Cyclotomic `Φ₅ = x⁴ + x³ + x² + x + 1`; no real roots. -/
private def cyclotomic5 : ZPoly := DensePoly.ofCoeffs #[(1 : Int), 1, 1, 1, 1]
/-- `(x − 1)²(x + 1) = x³ − x² − x + 1`; not square-free. -/
private def nonSquareFree : ZPoly := DensePoly.ofCoeffs #[(1 : Int), -1, -1, 1]
/-- `∏_{k=1}^{8} (x − k)`; eight integer roots `1, …, 8`. The coefficients are
the signed elementary symmetric functions of `1, …, 8`. -/
private def deg8 : ZPoly :=
  DensePoly.ofCoeffs #[(40320 : Int), -109584, 118124, -67284, 22449, -4536, 546, -36, 1]
/-- The zero polynomial. -/
private def zeroPoly : ZPoly := DensePoly.ofCoeffs (#[] : Array Int)
/-- The nonzero constant `7`. -/
private def const7 : ZPoly := DensePoly.ofCoeffs #[(7 : Int)]
/-- `x² − 2`; irrational roots `±√2`, used for refinement. -/
private def quadIrr : ZPoly := DensePoly.ofCoeffs #[(-2 : Int), 0, 1]
/-- `2x − 1`; single dyadic root `1/2` at a bisection midpoint. -/
private def dyadicRoot : ZPoly := DensePoly.ofCoeffs #[(-1 : Int), 2]

/-! # Projection and property helpers. -/

/-- The `(lower, upper]` endpoint pairs of an isolation run, so expectations are
`#guard`-comparable (`Dyadic` has `DecidableEq`). -/
private def endpoints {p : ZPoly} (o : Option (RealRootIsolations p)) :
    Option (Array (Dyadic × Dyadic)) :=
  o.map (fun rs => rs.isolations.map (fun iso => (iso.interval.lower, iso.interval.upper)))

/-- The number of emitted isolations. -/
private def isoCount {p : ZPoly} (o : Option (RealRootIsolations p)) : Option Nat :=
  o.map (·.isolations.size)

/-- A half-open interval `(a, b]` brackets a simple real root of `p` iff `p`
changes sign across it or has the root exactly at the included upper endpoint.
The intermediate-value witness that a real root sits in the interval, computed
by exact dyadic evaluation and independent of the counting engines. -/
private def brackets (p : ZPoly) (a b : Dyadic) : Bool :=
  (dyadicSign (p.evalDyadic b) == 0) ||
    (dyadicSign (p.evalDyadic a) * dyadicSign (p.evalDyadic b) < 0)

/-- Every emitted isolation brackets a genuine real root of `p`. Each isolation
is first refined tightly around its own root (`refined`), so the endpoint sign
test is not confused by a neighbouring root sitting on the excluded lower
endpoint of an unrefined interval (as happens for `x³ − x` and `x² − x`, whose
isolations share the endpoint `0`). Vacuously true for a root-free `p`. -/
private def allBracket {p : ZPoly} (o : Option (RealRootIsolations p)) : Bool :=
  match o with
  | none => false
  | some rs => rs.isolations.all fun iso =>
      match iso.refined with
      | some r => brackets p r.1.interval.lower r.1.interval.upper
      | none => false

/-- The endpoint pairs are ordered and pairwise disjoint: each upper endpoint is
at most the next lower endpoint. -/
private def sortedDisjoint (arr : Array (Dyadic × Dyadic)) : Bool :=
  (arr.toList.zip arr.toList.tail).all (fun (x, y) => decide (x.2 ≤ y.1))

/-- Refine two isolations to separation precision and compare them with
`sameRoot`, or `none` if either refinement fails. -/
private def sameRootOf {p : ZPoly} (i j : RealRootIsolation p) : Option Bool :=
  match i.refined, j.refined with
  | some a, some b => some (a.sameRoot b)
  | _, _ => none

/-- The refined interval of an isolation is at most `2^{−sepPrec p}` wide. -/
private def refinedWidthOk {p : ZPoly} (i : RealRootIsolation p) : Option Bool :=
  i.refined.map fun r =>
    decide (r.1.interval.upper - r.1.interval.lower ≤ twoPow (-(sepPrec p : Int)))

/-- The refined interval of an isolation is a subinterval of the original:
bisection only ever shrinks inward, so `lower ≤ lower'` and `upper' ≤ upper`. -/
private def refinedSubinterval {p : ZPoly} (i : RealRootIsolation p) : Option Bool :=
  i.refined.map fun r =>
    decide (i.interval.lower ≤ r.1.interval.lower) &&
      decide (r.1.interval.upper ≤ i.interval.upper)

/-! # Whole-run isolation, per fixture.

For each fixture: the exact interval endpoints of `ZPoly.isolateRealRoots?` (a human-readable
regression pin, cross-checked against `python-flint` in the oracle PR); the
independent teeth that make the pin more than a determinism check — the emitted
count equals the mathematically known real-root count `ZPoly.rootCount`, every
interval brackets a real root, and the intervals are ordered and disjoint; and
the Sturm engine's count agreement.

Separate per-fixture calls of `ZPoly.isolateDescartes?` are not needed: the
default driver checked above is that engine, and the companion theorem
`HexRealRootsTheory.isolateDescartes?_isSome` says it never returns `none` on
nonzero square-free input. The zero / non-square-free `ZPoly.isolateDescartes? =
none` rejections below stay: they test the engine's input-contract
classification, not the termination theorem. -/

/-- Assert the shared per-fixture invariants, given the expected `ZPoly.isolateRealRoots?`
endpoints and the known real-root count `n`. Bundled so each fixture is one
`#guard` block with no copy-pasted body. -/
private def isolatesAs (p : ZPoly) (expected : Array (Dyadic × Dyadic)) (n : Nat) : Bool :=
  -- `ZPoly.isolateRealRoots?` yields the committed endpoints (oracle-verified in the oracle PR).
  (endpoints (ZPoly.isolateRealRoots? p) == some expected) &&
  -- Completeness: one isolation per real root, matching the independent count.
  (isoCount (ZPoly.isolateRealRoots? p) == some n) && (ZPoly.rootCount p == n) &&
  -- Each interval brackets a real root; the whole run is ordered and disjoint.
  allBracket (ZPoly.isolateRealRoots? p) &&
    ((endpoints (ZPoly.isolateRealRoots? p)).elim false sortedDisjoint) &&
  -- Sturm engine: returns `some` and agrees on the isolation count.
  (ZPoly.isolateSturm? p).isSome && (isoCount (ZPoly.isolateSturm? p) == some n)

#guard isolatesAs linear #[(di (-8), di 8)] 1
#guard isolatesAs quadPair #[(di (-4), di 0), (di 0, di 4)] 2
#guard isolatesAs quadNone #[] 0
#guard isolatesAs cubicTriple #[(di (-2), di (-1)), (di (-1), di 0), (di 0, di 4)] 3
#guard isolatesAs cubicSingle #[(di 0, di 4)] 1
#guard isolatesAs dyadicMidpoint #[(di 0, di 1), (di 1, di 2)] 2
#guard isolatesAs sharedEndpoint #[(di (-4), di 0), (di 0, di 4)] 2
#guard isolatesAs chebyshev5
  #[(di (-1), quarter (-3)), (quarter (-3), half (-1)), (half (-1), di 0),
    (half 1, quarter 3), (quarter 3, di 1)] 5
#guard isolatesAs cyclotomic5 #[] 0
#guard isolatesAs deg8
  #[(di 0, di 1), (di 1, di 2), (di 2, di 3), (di 3, di 4),
    (di 4, di 5), (di 5, di 6), (di 6, di 7), (di 7, di 8)] 8

-- The Sturm engine's intervals need NOT coincide with the driver's: for
-- `x³ − x − 1` the Sturm search emits the whole initial interval `(−4, 4]` (the
-- count is already `1`, so it never bisects) while `ZPoly.isolateRealRoots?` (the Descartes engine)
-- narrows to `(0, 4]`. Only the count is invariant across engines.
#guard endpoints (ZPoly.isolateSturm? cubicSingle) = some #[(di (-4), di 4)]
#guard endpoints (ZPoly.isolateRealRoots? cubicSingle) = some #[(di 0, di 4)]

/-! # Edge cases: zero, constant, non-square-free. -/

-- The zero polynomial is rejected by every engine (input-contract classification,
-- independent of the termination theorem).
#guard ZPoly.isolateRealRoots? zeroPoly = none
#guard ZPoly.isolateSturm? zeroPoly = none
#guard ZPoly.isolateDescartes? zeroPoly = none

-- A nonzero constant isolates with zero roots (empty chain, `ZPoly.rootCount = 0`),
-- through the full per-fixture invariant bundle.
#guard isolatesAs const7 #[] 0

-- Non-square-free rejection: both engines and the driver decline (input-contract
-- classification), and the square-free core (`x² − 1`, from `(x − 1)²(x + 1)`)
-- isolates its two roots through the full bundle.
#guard ZPoly.isolateRealRoots? nonSquareFree = none
#guard ZPoly.isolateSturm? nonSquareFree = none
#guard ZPoly.isolateDescartes? nonSquareFree = none
#guard (ZPoly.squareFreeCore nonSquareFree).toArray = #[(-1 : Int), 0, 1]
#guard isolatesAs (ZPoly.squareFreeCore nonSquareFree) #[(di (-4), di 0), (di 0, di 4)] 2

-- `squareFreeCore` contract on more input classes: the identity on an already
-- square-free primitive input (typical), the square-free part of a repeated
-- linear factor times a distinct one, `x²(x − 3) → x(x − 3)` (adversarial:
-- the repeated root `0` and the simple root `3` both survive), and the full
-- collapse of a pure cube, `(x − 1)³ = x³ − 3x² + 3x − 1 → x − 1` (edge).
#guard (ZPoly.squareFreeCore quadPair).toArray = quadPair.toArray
#guard (ZPoly.squareFreeCore (DensePoly.ofCoeffs #[(0 : Int), 0, -3, 1])).toArray
  = #[(0 : Int), -3, 1]
#guard (ZPoly.squareFreeCore (DensePoly.ofCoeffs #[(-1 : Int), 3, -3, 1])).toArray
  = #[(-1 : Int), 1]

/-! # `evalDyadic`: exact Horner evaluation. -/

-- typical: `x² − 1` at `3/2` is `9/4 − 1 = 5/4`.
#guard ZPoly.evalDyadic quadPair (half 3) = quarter 5
-- edge: the zero polynomial evaluates to `0` everywhere.
#guard ZPoly.evalDyadic zeroPoly (di 5) = 0
-- adversarial: `x − 5` hits an exact `0` at its root `5`.
#guard ZPoly.evalDyadic linear (di 5) = 0

-- Sparse monomials preserve signed exponents without materializing 2^exponent.
example : ZPoly.evalDyadic (DensePoly.ofCoeffs #[0, 0, (1 : Int)])
    ((Dyadic.ofInt 1) <<< (1000000000 : Int)) =
      (Dyadic.ofInt 1) <<< (2000000000 : Int) := by decide
example : ZPoly.evalDyadic (DensePoly.ofCoeffs #[0, 0, (1 : Int)])
    ((Dyadic.ofInt 1) >>> (1000000000 : Int)) =
      (Dyadic.ofInt 1) >>> (2000000000 : Int) := by decide
example : ZPoly.evalDyadic (DensePoly.ofCoeffs #[(7 : Int)])
    ((Dyadic.ofInt 1) <<< (1000000000 : Int)) = Dyadic.ofInt 7 := by decide

-- Cancellation resets the accumulator before the remaining coefficients.
example : ZPoly.evalDyadic (DensePoly.ofCoeffs #[(3 : Int), -2, 1])
    (Dyadic.ofInt 2) = Dyadic.ofInt 3 := by decide

-- Every Horner suffix is 2 at 1/2: intermediate powers of two must cancel.
-- Substitution X ↦ -X exercises the same family at the negative endpoint.
#guard #[0, 1, 2, 32, 256].all fun m =>
  let cs := (Array.replicate m (1 : Int)).push 2
  let negCs := cs.mapIdx fun i c => if i % 2 = 0 then c else -c
  ZPoly.evalDyadic (DensePoly.ofCoeffs cs) (half 1) == Dyadic.ofInt 2 &&
    ZPoly.evalDyadic (DensePoly.ofCoeffs negCs) (half (-1)) == Dyadic.ofInt 2

-- Ordinary kernel reduction of the same cancellation family.
example : ZPoly.evalDyadic (DensePoly.ofCoeffs ((Array.replicate 16 (1 : Int)).push 2))
    ((Dyadic.ofInt 1) >>> (1 : Int)) = Dyadic.ofInt 2 := by decide

-- Cancellation also occurs outside (-1,1): (3/2) * 2 - 1 = 2.
#guard ZPoly.evalDyadic (DensePoly.ofCoeffs ((Array.replicate 256 (-1 : Int)).push 2))
  (half 3) == Dyadic.ofInt 2

-- Independent rational evaluation across signs, binary precisions and zeros.
#guard (List.range 7).all fun i => (List.range 9).all fun j =>
  (List.range 9).all fun k =>
    let cs : Array Int := #[(i : Int) - 3, (j : Int) - 4, 0, (k : Int) - 4]
    let p : ZPoly := DensePoly.ofCoeffs cs
    let x := Dyadic.ofIntWithPrec ((j : Int) - 4) ((k : Int) - 4)
    (p.evalDyadic x).toRat == cs.foldr (fun (c : Int) v => (c : Rat) + x.toRat * v) 0

/-! # `dyadicSign`: exact sign of a dyadic. -/

-- typical positive / negative, edge zero.
#guard dyadicSign (quarter 5) = 1
#guard dyadicSign (half (-3)) = -1
#guard dyadicSign (0 : Dyadic) = 0

/-! # `signVar`: zero-skipping sign variations. -/

-- typical, the SPEC's `(+, 0, −)` zero-skip, an alternating adversarial list,
-- and the empty edge.
#guard signVar [1, -1] = 1
#guard signVar [1, 0, -1] = 1
#guard signVar [-1, 1, -1] = 2
#guard signVar [] = 0

/-! # `spem`: sign-managed pseudo-remainder. -/

-- typical with a negative leading coefficient in `g`: `spem (x² + 1) (−2x + 1)`
-- is `4 · (5/4) = 5` (see `Chain.lean`).
#guard (ZPoly.spem quadNone (DensePoly.ofCoeffs #[(1 : Int), -2])).toArray = #[(5 : Int)]
-- edge: `spem f 0 = f` (the loop never starts).
#guard (ZPoly.spem quadNone zeroPoly).toArray = quadNone.toArray
-- adversarial: `g` a nonzero constant divides everything, so the remainder is `0`.
#guard (ZPoly.spem quadNone const7).toArray = (#[] : Array Int)

/-! # `sturmChain`: the signed-remainder chain. -/

-- typical square-free quadratic: `[x² − 1, x, 1]`, ending in a nonzero constant.
#guard (ZPoly.sturmChain quadPair).map (·.toArray)
  = #[#[(-1 : Int), 0, 1], #[(0 : Int), 1], #[(1 : Int)]]
-- adversarial degree-3: `[x³ − x, 3x² − 1, x, 1]`.
#guard (ZPoly.sturmChain cubicTriple).map (·.toArray)
  = #[#[(0 : Int), -1, 0, 1], #[(-1 : Int), 0, 3], #[(0 : Int), 1], #[(1 : Int)]]
-- edge: a constant has the empty chain.
#guard (ZPoly.sturmChain const7).map (·.toArray) = (#[] : Array (Array Int))

/-! # `sturmVarAt`, `sturmVarNegInf`, `sturmVarPosInf`. -/

-- `x² − 1` chain `[x²−1, x, 1]`: at `−2` signs `(+,−,+)` → 2, at `0` `(−,0,+)` → 1,
-- at `2` `(+,+,+)` → 0.
#guard sturmVarAt (ZPoly.sturmChain quadPair) (di (-2)) = 2
#guard sturmVarAt (ZPoly.sturmChain quadPair) (di 0) = 1
#guard sturmVarAt (ZPoly.sturmChain quadPair) (di 2) = 0
-- `±∞` counts read off leading coefficients and degree parities.
-- typical: `x² − 1` (2 real roots, so the gap is 2) and the odd-degree
-- `x³ − x` (3 real roots).
#guard sturmVarNegInf (ZPoly.sturmChain quadPair) = 2
#guard sturmVarPosInf (ZPoly.sturmChain quadPair) = 0
#guard sturmVarNegInf (ZPoly.sturmChain cubicTriple) = 3
#guard sturmVarPosInf (ZPoly.sturmChain cubicTriple) = 0
-- adversarial: `x² + 1` has chain `[x² + 1, x, −1]` with a NEGATIVE terminal
-- constant, so both infinities see one variation and the gap is 0 (no real
-- roots) even though neither count is itself 0.
#guard sturmVarNegInf (ZPoly.sturmChain quadNone) = 1
#guard sturmVarPosInf (ZPoly.sturmChain quadNone) = 1
-- edge: a constant's empty chain has no variations at either infinity.
#guard sturmVarNegInf (ZPoly.sturmChain const7) = 0
#guard sturmVarPosInf (ZPoly.sturmChain const7) = 0

/-! # `ZPoly.sturmCount` and `ZPoly.rootCount`. -/

-- `x² − 1`: `(−4, 4]` counts both roots, `(0, 4]` only `1`, `(1, 2]` excludes
-- the left-endpoint root `1` (half-open) so `0`.
#guard ZPoly.sturmCount quadPair ⟨di (-4), di 4, by decide⟩ = 2
#guard ZPoly.sturmCount quadPair ⟨di 0, di 4, by decide⟩ = 1
#guard ZPoly.sturmCount quadPair ⟨di 1, di 2, by decide⟩ = 0
-- Additivity across the split point `0`.
#guard ZPoly.sturmCount quadPair ⟨di (-4), di 4, by decide⟩
  = ZPoly.sturmCount quadPair ⟨di (-4), di 0, by decide⟩
    + ZPoly.sturmCount quadPair ⟨di 0, di 4, by decide⟩
-- `ZPoly.rootCount` on committed inputs (independently known real-root counts).
#guard ZPoly.rootCount quadPair = 2
#guard ZPoly.rootCount quadNone = 0
#guard ZPoly.rootCount cubicTriple = 3

/-! # `mobiusTransform` and `descartesVar`. -/

-- `mobiusTransform` returns the literal SPEC numerator on committed intervals.
-- `x − 1` on `(0, 2]` is `x − 1`; `x² − 3` on `(1, 2]` is `x² − 2x − 2`;
-- `x − 1` on `(1, 3]` is `2x` (the boundary root at `a = 1` lands at `t = 0`).
#guard (mobiusTransform (DensePoly.ofCoeffs #[(-1 : Int), 1]) ⟨di 0, di 2, by decide⟩).toArray
  = #[(-1 : Int), 1]
#guard (mobiusTransform (DensePoly.ofCoeffs #[(-3 : Int), 0, 1]) ⟨di 1, di 2, by decide⟩).toArray
  = #[(-2 : Int), -2, 1]
#guard (mobiusTransform (DensePoly.ofCoeffs #[(-1 : Int), 1]) ⟨di 1, di 3, by decide⟩).toArray
  = #[(0 : Int), 2]
-- `descartesVar` of a coefficient list (typical, no-root even count, linear).
#guard descartesVar (DensePoly.ofCoeffs #[(2 : Int), -3, 1]) = 2
#guard descartesVar (DensePoly.ofCoeffs #[(1 : Int), 0, 1]) = 0
#guard descartesVar (DensePoly.ofCoeffs #[(-1 : Int), 1]) = 1
-- The discard row of the Descartes engine: `x² + 1` on `(3, 4]`, far from `±i`,
-- has `V = 0` (no roots in the open interval).
#guard descartesVar (mobiusTransform quadNone ⟨di 3, di 4, by decide⟩) = 0

/-! # `twoPow`, `ceilLog2Nat`, `ceilLog2Dyadic`. -/

#guard twoPow 0 = di 1
#guard twoPow 3 = di 8
#guard twoPow (-2) = quarter 1
#guard ceilLog2Nat 1 = 0
#guard ceilLog2Nat 3 = 2
#guard ceilLog2Nat 8 = 3
#guard ceilLog2Dyadic (di 1) = 0
#guard ceilLog2Dyadic (di 5) = 3
#guard ceilLog2Dyadic (quarter 1) = -2

/-! # `rootBound`, `sepPrec`, `isolationDepth`. -/

-- `rootBound`: `x² − 3 → 2³ = 8`, `x − 1 → 2² = 4`, `2x + 1 → 2¹ = 2`.
#guard rootBound (DensePoly.ofCoeffs #[(-3 : Int), 0, 1]) = twoPow 3
#guard rootBound (DensePoly.ofCoeffs #[(-1 : Int), 1]) = twoPow 2
#guard rootBound (DensePoly.ofCoeffs #[(1 : Int), 2]) = twoPow 1
-- `sepPrec` is `0` below degree 2 (vacuous pairwise contract); positive above.
-- The degree-2 value `sepPrec (x² − 1) = 6` is the closed form
-- `((2+2)·1+1)/2 + (2−1)·ceilLog2Nat (ceilSqrt 2) + 3 = 2 + 1 + 3` with
-- `ceilLog2Nat (ceilSqrt 2) = ceilLog2Nat 2 = 1`.
#guard sepPrec const7 = 0
#guard sepPrec linear = 0
#guard sepPrec quadPair = 6
-- `isolationDepth` is the `depthSlack = 8` junk value below degree 1; positive
-- degree adds the separation and bound halvings (`x² − 1 → 17`).
#guard isolationDepth const7 = 8
#guard isolationDepth zeroPoly = 8
#guard isolationDepth quadPair = 17

/-! # `refine1`, `refineTo`, `refined`, `sameRoot`.

Hand-built isolations (`count_one` by `decide`) exercise refinement and the root
identity, which the whole-run fixtures above do not reach directly. -/

/-- `√2 ∈ (1, 2]` for `x² − 2`. -/
private def isoSqrt2 : RealRootIsolation quadIrr := ⟨⟨di 1, di 2, by decide⟩, by decide⟩
/-- `1/2 ∈ (0, 1]` for `2x − 1`, a dyadic root at the bisection midpoint. -/
private def isoHalf : RealRootIsolation dyadicRoot := ⟨⟨di 0, di 1, by decide⟩, by decide⟩
/-- `−1 ∈ (−2, 0]` for `x² − 1`. -/
private def isoNeg1 : RealRootIsolation quadPair := ⟨⟨di (-2), di 0, by decide⟩, by decide⟩
/-- `1 ∈ (0, 2]` for `x² − 1`. -/
private def isoPos1 : RealRootIsolation quadPair := ⟨⟨di 0, di 2, by decide⟩, by decide⟩
/-- `5 ∈ (4, 8]` for `x − 5`, a rational (dyadic) root of a linear polynomial. -/
private def isoLin : RealRootIsolation linear := ⟨⟨di 4, di 8, by decide⟩, by decide⟩

-- `refine1` halves the width: `(1, 2] → (1, 3/2]` for `√2`.
#guard (refine1 isoSqrt2).interval.width = half 1
#guard (refine1 isoSqrt2).interval.lower = di 1
#guard (refine1 isoSqrt2).interval.upper = half 3
-- A dyadic root exactly at the midpoint lands in the left half (half-open):
-- `(0, 1] → (0, 1/2]` for `2x − 1`.
#guard (refine1 isoHalf).interval.lower = di 0
#guard (refine1 isoHalf).interval.upper = half 1
-- `refineTo` reaches the requested width `2^{−3} = 1/8` and still brackets `√2`
-- (typical).
#guard (refineTo isoSqrt2 3).interval.width ≤ twoPow (-3)
#guard brackets quadIrr (refineTo isoSqrt2 3).interval.lower (refineTo isoSqrt2 3).interval.upper
-- `refineTo` on a linear polynomial's integer root (adversarial: the second
-- bisection midpoint hits the root `5` exactly). Hand-traced from `(4, 8]`
-- with target `2`: midpoints `6, 5, 9/2, 19/4` give `(4, 6] → (4, 5] →
-- (9/2, 5] → (19/4, 5]` (the root at the midpoint `5` lands in the LEFT half,
-- half-open), stopping at width `1/4 = 2^{−2}`.
#guard (refineTo isoLin 2).interval.lower = quarter 19
#guard (refineTo isoLin 2).interval.upper = di 5
-- `refineTo` with an already-satisfied target is the identity (edge): the
-- width `4` of `(4, 8]` already meets `2^{2} = 4`.
#guard (refineTo isoLin (-2)).interval.lower = di 4
#guard (refineTo isoLin (-2)).interval.upper = di 8
-- `refined` packages an isolation below separation precision, and only ever
-- shrinks inward (the refined interval is a subinterval of the original).
#guard refinedWidthOk isoNeg1 = some true
#guard refinedWidthOk isoPos1 = some true
#guard refinedSubinterval isoSqrt2 = some true
#guard refinedSubinterval isoNeg1 = some true
#guard refinedSubinterval isoPos1 = some true
-- `sameRoot` identifies the same root and separates distinct roots. `refine1`
-- preserves the root, so a refined isolation and its refinement agree.
#guard sameRootOf isoNeg1 isoNeg1 = some true
#guard sameRootOf isoNeg1 isoPos1 = some false
#guard sameRootOf isoNeg1 (refine1 isoNeg1) = some true

end RealRootsConformance
end Hex
