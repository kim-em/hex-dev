/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRoots
public meta import HexRoots.Basic
public meta import HexRoots.Bisection
public meta import HexRoots.Cauchy
public meta import HexRoots.IsolateAll
public meta import HexRoots.Kantorovich
public meta import HexRoots.MahlerPrec
public meta import HexRoots.Pellet
public meta import HexRoots.Refine
public meta import HexRoots.SimpleRoot
public meta import HexRoots.SoftPellet
public meta import HexRoots.Taylor
-- The `decide +kernel` checks below reduce these modules' definitions.
import all Init.Data.Array.Basic

public section

/-!
Core conformance checks for `HexRoots`, the certified complex-root isolator.

Oracle: python-flint (`fmpz_poly.complex_roots()`; ci tier, wired by a sibling
work unit). Mode: `if_available`.

The checks below assert *independently derived* mathematical facts about the
roots of committed polynomials — the number of roots (fundamental theorem of
algebra), the exact rational roots, roots of unity on the unit circle,
Chebyshev roots on the real axis, the closed-form separation and Cauchy
precisions — never a value obtained by re-running the operation under test.
The one exception is the ticked twin check, which compares
`DyadicRootIsolation.refineToM?` with the pure `refineTo?` it is proved equal to.
Disc containment and geometry are checked in exact `Rat` arithmetic via
`Dyadic.toRat` of the stored centres and radii.

Covered operations:
- `ZPoly.isolateComplexRoots?` — all-atoms driver for squarefree inputs.
- `isolateAll?` — worklist driver returning atoms and clusters.
- `isolateOne?` — local single-atom certification from a selected square.
- `DyadicRootIsolation.refineTo?` — precision refinement of one atom.
- `RefinedIsolation.sameRoot` — root identity up to isolation.
- `witnessCheck` / `witness` — three-radius strong Pellet certificate.
- `nkWitnessCheck` / `nkWitness` — Newton-Kantorovich atom certificate.
- `rootFree` — single-radius `T₀` emptiness certificate.
- `taylor` — exact Gaussian-dyadic Taylor expansion.
- `mahlerPrec` — closed-form separation precision.
- `cauchyExp` — Cauchy root-bound exponent.
- `Component.refine1` — one subdivision + `T₀` discard + gluing round.
- `Component.certify?` — per-component certification.

Covered properties:
- a squarefree degree-`n` polynomial isolates to exactly `n` atoms;
- each known rational root lies in the circumscribed disc of exactly one atom
  (discs are pairwise disjoint at the emitted precision);
- every atom of a cyclotomic polynomial sits on the unit circle, and every
  atom of a Chebyshev polynomial sits on the real axis inside `[−1, 1]`;
- the three atom strategies `nk`, `pellet`, `nkThenPellet` agree on the atom
  count and produce pairwise-matching atoms (each atom of one strategy meets
  exactly one atom of another);
- a non-squarefree input keeps its multiple root as a `k = 2` cluster rather
  than atomizing it;
- `isolateOne?` returns one refined atom from the selected region without a
  complete root family;
- `refineTo?` reaches the requested precision and preserves the root (the old
  and new discs still meet), can emit before the full global prefix when its
  singleton result is already ready, and succeeds for a simple selected root
  with a repeated root elsewhere in the polynomial;
- `sameRoot` is `true` within a root's isolation class and `false` across
  distinct roots;
- both witnesses fire at a simple root and fail off-root or at the wrong count;
- `rootFree` certifies discs far from every root;
- `taylor p 0` is the coefficient cast and a shifted expansion matches the
  hand-computed synthetic division;
- `mahlerPrec` and `cauchyExp` equal their closed forms.

Covered edge cases:
- the zero polynomial (`ZPoly.isolateComplexRoots?` returns `none`);
- a nonzero constant (`ZPoly.isolateComplexRoots?` returns `some #[]`);
- the linear polynomial `x` (one atom at the origin);
- the non-squarefree `(x²+1)(x−5)²` (a `k = 2` cluster survives);
- components far from every root (`refine1` empties them, `certify?` returns
  `none`, `rootFree` is `true`).

The degree-10 Chebyshev fixture `T₁₀` is exercised only on its cheap
operations because full `ZPoly.isolateComplexRoots?` runs far past this module's
elaboration-time budget. The small Mignotte polynomial
`x⁵ − (100x − 1)²` now pins full five-root isolation under every strategy.
-/

namespace Hex
namespace RootsConformance

/-! # Committed polynomial fixtures (coefficients low degree first). -/

/-- `(x − 1)(x − 2)(x + 3) = x³ − 7x + 6`; roots `1, 2, −3`, with
    `mahlerPrec p₁ = 16` and `cauchyExp p₁ = 3`. -/
private def rat1 : ZPoly := DensePoly.ofCoeffs #[6, -7, 0, 1]
/-- `x³ − x`; roots `0, 1, −1`. -/
private def rat2 : ZPoly := DensePoly.ofCoeffs #[0, -1, 0, 1]
/-- The 5th cyclotomic polynomial `Φ₅ = x⁴ + x³ + x² + x + 1`; roots are the
    primitive 5th roots of unity. -/
private def phi5 : ZPoly := DensePoly.ofCoeffs #[1, 1, 1, 1, 1]
/-- The 7th cyclotomic polynomial `Φ₇`; roots are the primitive 7th roots of
    unity. -/
private def phi7 : ZPoly := DensePoly.ofCoeffs #[1, 1, 1, 1, 1, 1, 1]
/-- The 12th cyclotomic polynomial `Φ₁₂ = x⁴ − x² + 1`; roots are the primitive
    12th roots of unity. -/
private def phi12 : ZPoly := DensePoly.ofCoeffs #[1, 0, -1, 0, 1]
/-- The Chebyshev polynomial `T₅ = 16x⁵ − 20x³ + 5x`; roots `cos((2k−1)π/10)`
    lie on the real axis inside `[−1, 1]`. -/
private def cheb5 : ZPoly := DensePoly.ofCoeffs #[0, 5, 0, -20, 0, 16]
/-- The Chebyshev polynomial `T₁₀`; roots `cos((2k−1)π/20)` on the real axis. -/
private def cheb10 : ZPoly :=
  DensePoly.ofCoeffs #[-1, 0, 50, 0, -400, 0, 1120, 0, -1280, 0, 512]
/-- The small Mignotte polynomial `x⁵ − (100x − 1)² = x⁵ − 10000x² + 200x − 1`,
    with a root pair near `1/100`. Squarefree; `p(0) = −1`, `p(1) = −9800`. -/
private def mignotte : ZPoly := DensePoly.ofCoeffs #[-1, 200, -10000, 0, 0, 1]
/-- `(x² + 1)(x − 5)² = x⁴ − 10x³ + 26x² − 10x + 25`; simple roots `±i` and a
    double root at `5`. Not squarefree. -/
private def multiple : ZPoly := DensePoly.ofCoeffs #[25, -10, 26, -10, 1]
/-- `(x − 1)(x − 2)² = x³ − 5x² + 8x − 4`; the selected root `1` is simple,
    while the unrelated root `2` is repeated. -/
private def repeatedAway : ZPoly := DensePoly.ofCoeffs #[-4, 8, -5, 1]
/-- A nonzero constant: degenerate degree-0 input with no roots. -/
private def constant : ZPoly := DensePoly.ofCoeffs #[7]
/-- The linear polynomial `x`: one simple root at the origin. -/
private def linear : ZPoly := DensePoly.ofCoeffs #[0, 1]

/-! # Geometry helpers (exact `Rat` arithmetic on stored squares). -/

/-- The circumscribed disc of `s` (radius `√2·2^{−prec}`, squared `2·4^{−prec}`)
    contains the rational point `(x, y)`: `(x − cᵣ)² + (y − cᵢ)² ≤ 2·hw²` with
    `hw = 2^{−prec}` the half-width. Every certified root lies in its stored
    square's circumscribed disc, so this is the exact membership test. -/
private def discCovers (s : DyadicSquare) (x y : Rat) : Bool :=
  let cre := s.re.toRat
  let cim := s.im.toRat
  let hw := s.halfWidth.toRat
  decide ((x - cre) * (x - cre) + (y - cim) * (y - cim) ≤ 2 * hw * hw)

/-- How many atoms' centres lie within `tol` of the rational point `(x, y)`.
    For reference roots known only to a few decimal digits, the certified
    disc (radius `≪ tol`) cannot contain the reference point; proximity of
    the centre, which approximates the root to within that radius, is the
    right containment test. -/
private def nearCount {p : ZPoly} (x y tol : Rat)
    (atoms : Array (DyadicRootIsolation p)) : Nat :=
  atoms.foldl (fun n i =>
    let dx := i.square.re.toRat - x
    let dy := i.square.im.toRat - y
    if dx * dx + dy * dy ≤ tol * tol then n + 1 else n) 0

/-- How many atoms' circumscribed discs contain the rational point `(x, y)`.
    Because the emitted discs are pairwise disjoint, a genuine root is covered
    exactly once. -/
private def coverCount {p : ZPoly} (x y : Rat)
    (atoms : Array (DyadicRootIsolation p)) : Nat :=
  atoms.foldl (fun n i => if discCovers i.square x y then n + 1 else n) 0

/-- The centre of `s` is within the documented slack of the unit circle:
    `1 − 5·r' ≤ |centre|² ≤ 1 + 5·r'` with `r' = radiusHi` (the dyadic upper
    bound on the circumscribed radius). Any true containment of a unit-modulus
    root implies this. -/
private def onUnitCircle (s : DyadicSquare) : Bool :=
  let ns := s.re.toRat * s.re.toRat + s.im.toRat * s.im.toRat
  let r := s.radiusHi.toRat
  decide (1 - 5 * r ≤ ns ∧ ns ≤ 1 + 5 * r)

/-- The centre of `s` lies on the real axis inside `[−1, 1]` up to the disc
    radius: `|cᵢ| ≤ r'` and `|cᵣ| ≤ 1 + r'` with `r' = radiusHi`. Every atom of
    a Chebyshev polynomial (all of whose roots are real and in `[−1, 1]`)
    satisfies this. -/
private def nearRealAxis (s : DyadicSquare) : Bool :=
  let cre := s.re.toRat
  let cim := s.im.toRat
  let r := s.radiusHi.toRat
  decide (-r ≤ cim ∧ cim ≤ r ∧ -(1 + r) ≤ cre ∧ cre ≤ 1 + r)

/-- Each atom of `a` meets exactly one atom of `b` and vice versa (a
    bijection; one direction plus size equality would not exclude two `a`
    atoms sharing a root while another root goes missing). At the emitted
    precision two atoms meet exactly when they isolate the same root, so
    this is the pairwise strategy-agreement test. -/
private def matchAcross {p : ZPoly} (a b : Array (DyadicRootIsolation p)) : Bool :=
  a.size == b.size &&
    (a.all fun ai =>
      (b.filter fun bi => DyadicSquare.discsMeet ai.square bi.square).size == 1) &&
    (b.all fun bi =>
      (a.filter fun ai => DyadicSquare.discsMeet ai.square bi.square).size == 1)

/-! # Runtime entry points.

`HasOnlySimpleRoots` is discharged at runtime through its compiled `Decidable`
instance (an `if h : …`), not by kernel `decide`: the instance routes through a
rational-gcd computation whose well-founded recursion the kernel cannot unfold. -/

/-- `ZPoly.isolateComplexRoots?` under a chosen strategy, obtaining the squarefreeness hypothesis
    from the runtime decision procedure. -/
private def isoAtoms (p : ZPoly) (prec : Int) (strat : AtomStrategy) :
    Option (Array (DyadicRootIsolation p)) :=
  if h : HasOnlySimpleRoots p then ZPoly.isolateComplexRoots? p h prec strat else none

/-! # `ZPoly.isolateComplexRoots?`: atom count, root coverage, geometry, strategy agreement.

Each squarefree fixture is isolated under all three strategies once; the single
check per fixture asserts the atom count (its degree), the cross-strategy
pairwise match, and the coverage/geometry property of its roots. `cheb5` omits
the `pellet` strategy (Pellet-only subdivision of its real, grid-line roots runs
past budget) and matches `nk` against `nkThenPellet` instead. `phi7` is checked
under `nkThenPellet` alone for the same budget reason. -/

-- `rat1`: three atoms, roots `1, 2, −3` each covered exactly once.
#guard
  (match isoAtoms rat1 32 .nk, isoAtoms rat1 32 .pellet, isoAtoms rat1 32 .nkThenPellet with
    | some an, some ap, some ax =>
        an.size == 3 && matchAcross an ap && matchAcross an ax &&
          coverCount 1 0 ax == 1 && coverCount 2 0 ax == 1 && coverCount (-3) 0 ax == 1
    | _, _, _ => false)

-- `rat2 = x³ − x`: three atoms, roots `0, 1, −1` each covered exactly once.
#guard
  (match isoAtoms rat2 32 .nk, isoAtoms rat2 32 .pellet, isoAtoms rat2 32 .nkThenPellet with
    | some an, some ap, some ax =>
        an.size == 3 && matchAcross an ap && matchAcross an ax &&
          coverCount 0 0 ax == 1 && coverCount 1 0 ax == 1 && coverCount (-1) 0 ax == 1
    | _, _, _ => false)

-- `Φ₅`: four atoms, all on the unit circle.
#guard
  (match isoAtoms phi5 32 .nk, isoAtoms phi5 32 .pellet, isoAtoms phi5 32 .nkThenPellet with
    | some an, some ap, some ax =>
        an.size == 4 && matchAcross an ap && matchAcross an ax &&
          ax.all fun i => onUnitCircle i.square
    | _, _, _ => false)

-- `Φ₁₂`: four atoms, all on the unit circle.
#guard
  (match isoAtoms phi12 32 .nk, isoAtoms phi12 32 .pellet, isoAtoms phi12 32 .nkThenPellet with
    | some an, some ap, some ax =>
        an.size == 4 && matchAcross an ap && matchAcross an ax &&
          ax.all fun i => onUnitCircle i.square
    | _, _, _ => false)

-- `T₅`: five atoms, all on the real axis in `[−1, 1]`. `nk` and `nkThenPellet`
-- agree; the `pellet`-only run is omitted for elaboration time.
#guard
  (match isoAtoms cheb5 32 .nk, isoAtoms cheb5 32 .nkThenPellet with
    | some an, some ax =>
        an.size == 5 && matchAcross an ax && ax.all fun i => nearRealAxis i.square
    | _, _ => false)

-- `Φ₇`: six atoms, all on the unit circle (single-strategy for budget).
#guard
  (match isoAtoms phi7 32 .nkThenPellet with
    | some ax => ax.size == 6 && ax.all fun i => onUnitCircle i.square
    | none => false)

/-! # `ZPoly.isolateComplexRoots?`: degenerate inputs.

`HasOnlySimpleRoots 0` holds (the gcd of `0` and its derivative is `0`, whose
stored size is `0 ≤ 1`), so the zero polynomial reaches `ZPoly.isolateComplexRoots?`, which pins it
to `none`; a nonzero constant yields `some #[]`; the linear `x` yields a single
atom whose disc covers the origin. -/

#guard (if h : HasOnlySimpleRoots (0 : ZPoly) then
    (ZPoly.isolateComplexRoots? (0 : ZPoly) h 8).isSome else true) == false
#guard (isoAtoms constant 8 .nkThenPellet).map (·.size) == some 0
#guard
  (match isoAtoms linear 8 .nkThenPellet with
    | some a => a.size == 1 && coverCount 0 0 a == 1
    | none => false)

/-! # Floating-point seeding: untrusted estimates.

`ZPoly.isolateWith?` takes the root estimator as a parameter. The estimates
only guide the coarse subdivision; the seeded atoms are kept only when they
pass `Seed.accepts`, and otherwise the exact pipeline runs. Each fixture is
run with deliberately wrong estimates: random points, the true estimates
shifted off the roots, one root's estimate replaced by another's (right
count, one root missing), and one estimate dropped. Every run must still
return exactly the roots found by the unseeded NK-only strategy, and the
seeded result must have been rejected. With the real Aberth estimates the
seeded result is accepted. -/

/-- A deterministic pseudo-random estimate per root, in `[−4, 4]²`. -/
private def randomEstimates (p : ZPoly) : Array Seed.Approx :=
  (Array.range p.natDegree).map fun i =>
    let u := (i * 7919 + 104729) % 997
    let v := (i * 6271 + 15485863) % 991
    { re := Float.ofNat u / 997 * 8 - 4, im := Float.ofNat v / 991 * 8 - 4, err := 0 }

/-- The real estimates moved off the roots. -/
private def shiftedEstimates (p : ZPoly) : Array Seed.Approx :=
  (Seed.approx p).map fun a => { a with re := a.re + 0.37, im := a.im + 0.21 }

/-- The real estimates with the first replaced by the second: the count is
right but one root has no estimate. -/
private def duplicatedEstimates (p : ZPoly) : Array Seed.Approx :=
  let a := Seed.approx p
  a.set! 0 a[1]!

/-- The real estimates with the last one dropped. -/
private def droppedEstimates (p : ZPoly) : Array Seed.Approx :=
  (Seed.approx p).pop

/-- Whether the seeded branch alone produced an accepted family. -/
private def seedAccepted (p : ZPoly) (prec : Int) (estimate : ZPoly → Array Seed.Approx) : Bool :=
  if hd : 0 < p.natDegree then
    let target := max prec (separationDepth p : Int)
    match Seed.atoms? p target .nkThenPellet hd estimate with
    | some atoms => Seed.accepts target atoms
    | none => false
  else false

/-- A wrongly seeded run returns the same roots as the NK-only strategy, and
its seeded result was rejected. -/
private def fallsBack (p : ZPoly) (estimate : ZPoly → Array Seed.Approx) : Bool :=
  !seedAccepted p 32 estimate &&
    if h : HasOnlySimpleRoots p then
      match p.isolateWith? h 32 estimate, isoAtoms p 32 .nk with
      | some a, some b => a.size == p.natDegree && matchAcross a b
      | _, _ => false
    else false

#guard [rat1, rat2, phi5, phi12, cheb10, mignotte].all fun p =>
  seedAccepted p 32 Seed.approx

/-! Seeding stays finite for large degree and root bound. Aberth starts on the
circle of radius `2^(rootBoundExp p − 1)`, where the leading term of `p′` has
modulus `n·|lc p|·2^((n − 1)·(rootBoundExp p − 1))`; these fixtures put
`(n − 1)·(rootBoundExp p − 1)` above 511, so its square exceeds the binary64
range. -/

/-- `x²⁰ − 2⁶⁰⁰`: twenty roots of modulus `2³⁰`, root bound exponent 31, so
`(n − 1)·(rootBoundExp − 1) = 570`. -/
private def wideRoots : ZPoly :=
  DensePoly.ofCoeffs (#[-(2 ^ 600 : Int)] ++ Array.replicate 19 0 ++ #[1])

#guard rootBoundExp wideRoots = 31

-- A full set of finite estimates, each of modulus `2³⁰` within relative error `10⁻⁹`.
#guard
  let rs := Seed.approx wideRoots
  rs.size == 20 && rs.all fun a =>
    (Float.sqrt (a.re * a.re + a.im * a.im) / Float.scaleB 1 30 - 1).abs < 1e-9

/-- A degree-78 squarefree core from a number-field eliminant, coefficients up
to 137 bits, root bound exponent 10 (`(n − 1)·(rootBoundExp − 1) = 693`). -/
private def eliminantCore : ZPoly := DensePoly.ofCoeffs #[
  20282409603651670423947251286016, -507060240091291760598681282150400,
  5207508665737566381348456767684608, -25550765498200191816567549807558656,
  33965430182515178583702665684844544, 246866080840246078335672472324538368,
  -1130276968472908980807594943432359936, -19904015899483543947600485379211264,
  10688827167366904828432723247236120576, -14086267365330734216161899107414179840,
  -95036204551876451340317656130032500736, 362299932902844814864534510371965239296,
  2978856520975385124753684493267632128, -3195943686539745317450654211804734947328,
  9976691547948985862265999465843949305856, -13122228137684992892318773276023873077248,
  -1054412855830349793045705219871223054336, 30131657143586851513221506150661760221184,
  -35112142367540867298186862002839035576320, -23283504337698613435664250357127804092416,
  104787946340258466648994573346259565805568, -95707874565861089913888610147434458251264,
  -38790569117465475005632018467848355577856, 153807421770836968565346338176888054218752,
  -88269197167718223497817073253166471970816, -92250002675723900837247779543782476742656,
  160078362908249126611518060758080774209536, -41097148880274300449383718010711548362752,
  -92796805183902816422885196997372197994496, 84964664083547079574789969795681676689408,
  8806903257270179149226652896632305090560, -52169915907155954808620176437216771309568,
  25277282227038916792886506646405338103808, -823996611793525630261443094904832000000,
  9319666450069923336512698843639987568640, -17039328094990000279684544811354933952512,
  901457878978754614344240916050518999040, 20630096953069999063430497386800867180544,
  -24340252716281305010334460360735840010240, 11771426801505795180341838347047224213504,
  1513714841676571092310556760236881870848, -6594499573492457957339479939258916012032,
  5252767208178053767955244565345914060800, -2426557737385601406717482267553854128128,
  666650622865507546041785296081490280448, -47384913703761124003064483102513430528,
  -61392779606958740423771406158740324352, 50388173714425549566286103374712537088,
  -31856246365849514473315644926949588992, 17844787173558054627829590283184504832,
  -7932888437517767616432968278801907712, 2401237345359029454037345746693390336,
  -253299841802931934339936350860476416, -209541299428897747015845912950865920,
  162278684717631326385434113798569984, -69503723243539011307403433505456128,
  21912358070142868219106783764938752, -5468301287675862472773146867924992,
  1109317748160920915907657705979904, -184448339272956629519821197803520,
  25067622968131076201622473277440, -2753456352878517724153701728256,
  240770989714179159108886724608, -16950193906281987271869595648, 1152477682236259947979472896,
  -118816696567301191961149440, 16989397274450501836865536, -2171141228762020191928320,
  216750756364908805029888, -16761830649469301293056, 1010650697593389563904,
  -47556583489727004672, 1733719280474145024, -48169041508447488, 991842207519168,
  -14465516020416, 138429751680, -751103280, 1594323]

#guard eliminantCore.natDegree = 78 && rootBoundExp eliminantCore = 10

-- As many finite estimates as the degree.
#guard (Seed.approx eliminantCore).size == 78

/-- `x·(2⁵¹x − 1)·(x − 3·2⁴⁹⁸)`: root bound exponent 500, so the two small
roots are `2⁻⁵⁵¹` apart in the scaled iteration, where the square of their
difference underflows. -/
private def spreadRoots : ZPoly :=
  let a : Int := 3 * 2 ^ 498
  let b : Int := 2 ^ 51
  DensePoly.ofCoeffs #[0, a, -(1 + a * b), b]

#guard rootBoundExp spreadRoots = 500

-- As many finite estimates as the degree.
#guard (Seed.approx spreadRoots).size == 3

#guard [rat1, rat2, phi5, phi12, cheb10, mignotte].all fun p =>
  fallsBack p randomEstimates && fallsBack p shiftedEstimates &&
    fallsBack p duplicatedEstimates && fallsBack p droppedEstimates

/-- Estimates at `1, 2, 2` for `rat1`, whose roots are `1, 2, −3`. -/
private def missingThird (_ : ZPoly) : Array Seed.Approx :=
  #[{ re := 1, im := 0, err := 0 }, { re := 2, im := 0, err := 0 },
    { re := 2, im := 0, err := 0 }]

-- The seeded run itself succeeds with the two atoms at `1` and `2`; only the
-- count check rejects it, and the fallback recovers all three roots.
#guard
  (if hd : 0 < rat1.natDegree then
    let target := max 32 (separationDepth rat1 : Int)
    match Seed.atoms? rat1 target .nkThenPellet hd missingThird with
    | some atoms =>
        atoms.size == 2 && coverCount 1 0 atoms == 1 && coverCount 2 0 atoms == 1 &&
          !Seed.accepts target atoms
    | none => false
  else false)
#guard fallsBack rat1 missingThird

-- A degree-sized family at the target precision that repeats one atom passes
-- the count and precision checks and is rejected by disjointness alone.
#guard
  (match isoAtoms rat1 32 .nkThenPellet with
    | some a =>
        let target := max 32 (separationDepth rat1 : Int)
        if h : 2 ≤ a.size then
          a.size == 3 && Seed.accepts target a &&
            !Seed.accepts target #[a[0], a[0], a[1]]
        else false
    | none => false)

/-! # `isolateAll?`: clusters and direct atom output.

The multiple-root input keeps its double root as a `k = 2` cluster whose
enclosing disc covers `(5, 0)`, alongside the two simple atoms at `±i`; the
squarefree fixtures return all atoms. -/

-- `(x²+1)(x−5)²`: three certified results, exactly one `k = 2` cluster whose
-- enclosing disc covers `(5, 0)`, and two atoms covering `±i`.
#guard
  (match (if h : 0 < multiple.natDegree then
            isolateAll? multiple 4 #[Component.cauchy multiple h] else none) with
    | some rs =>
        rs.size == 3 &&
          (rs.filter fun c => match c with | .cluster _ => true | .atom _ => false).size == 1 &&
          (rs.all fun c => match c with
            | .cluster cl => cl.k == 2 && discCovers (encSquare cl.squares) 5 0
            | .atom iso => discCovers iso.square 0 1 || discCovers iso.square 0 (-1))
    | none => false)

-- `rat1` from the Cauchy start: three results, all atoms.
#guard
  (match (if h : 0 < rat1.natDegree then
            isolateAll? rat1 32 #[Component.cauchy rat1 h] else none) with
    | some rs => rs.size == 3 && rs.all fun c => match c with | .atom _ => true | .cluster _ => false
    | none => false)

-- Linear `x` from the Cauchy start: a single atom.
#guard
  (match (if h : 0 < linear.natDegree then
            isolateAll? linear 8 #[Component.cauchy linear h] else none) with
    | some rs => rs.size == 1
    | none => false)

/-! # `isolateOne?`: local single-root certification. -/

-- A coarse square around the root `1` is certified and refined to the
-- requested precision without constructing the atoms at `2` and `-3`.
#guard
  (match isolateOne? rat1 32 ⟨1, 0, 4⟩ with
    | some r => 32 ≤ r.1.square.prec && discCovers r.1.square 1 0
    | none => false)

-- The requested target is floored at Mahler precision, as required by
-- `RefinedIsolation`, even when the caller asks for less.
#guard
  (match isolateOne? rat1 4 ⟨1, 0, 4⟩ with
    | some r => mahlerPrec rat1 ≤ r.1.square.prec
    | none => false)

-- A region far from every root is exhausted without producing a certificate.
#guard (isolateOne? rat1 32 ⟨100, 100, 4⟩).isNone

/-! # `refineTo?` and `sameRoot`.

A coarse atom is built by hand at an exact integer root of `rat1` (its centre is
the root, so both witnesses certify) — `ZPoly.isolateComplexRoots?` itself always overshoots to a
much finer precision via speculative Newton, so a hand-built coarse atom is the
only way to exercise the refinement path. Its `atomWitness` is discharged by
kernel `decide` (degree 3), and the `RefinedIsolation` precision side-condition
`mahlerPrec rat1 = 16 ≤ prec` likewise. -/

/-- A coarse atom of `rat1` at the real root `re`, half-width `2^{−prec}`. -/
private def rootAtom (re prec : Int) (h : atomWitness rat1 ⟨re, 0, prec⟩) :
    DyadicRootIsolation rat1 := ⟨⟨re, 0, prec⟩, .ofWitness h⟩

private def atom1_20 : DyadicRootIsolation rat1 := rootAtom 1 20 (Or.inl (by decide))
private def atom1_22 : DyadicRootIsolation rat1 := rootAtom 1 22 (Or.inl (by decide))
private def atom2_20 : DyadicRootIsolation rat1 := rootAtom 2 20 (Or.inl (by decide))

-- `refineTo?` reaches at least the target precision and preserves the root (the
-- old and refined discs still meet), under both atom strategies; refining to a
-- precision no finer than the current one returns the atom unchanged.
#guard
  (match atom1_20.refineTo? 64 .nk with
    | some r => 64 ≤ r.square.prec && DyadicSquare.discsMeet atom1_20.square r.square
    | none => false)
#guard
  (match atom1_20.refineTo? 64 .pellet with
    | some r => 64 ≤ r.square.prec && DyadicSquare.discsMeet atom1_20.square r.square
    | none => false)
-- Local atom refinement takes its first successful Newton jump. In particular,
-- it does not first subdivide to the full driver's `completenessDepth rat1 24 =
-- 31`, which would make the same jump overshoot to precision 59. From the
-- doubled stored square, precision 19, one round reaches 35. The coarsest start
-- that also needs one round is `mahlerPrec rat1 = 16`, which lands at
-- `2·16 − 3 = 29`.
#guard fastStart rat1 .nk 20 24 == 16
#guard (atom1_20.refineTo? 24 .nk).map (·.square.prec) == some 29
#guard (atom1_20.refineTo? 20 .nkThenPellet).map (·.square.prec) == some 20
-- For target 119 from precision 40, the doubled square needs two rounds
-- (75, 145). Start 33 also needs two (63, 121). The Pellet chain, `2c − 4` then
-- `a ↦ 2a − 6`, needs two from 39 (74, 142) and from 34 (64, 122).
#guard fastStart rat1 .nk 40 119 == 33
#guard fastStart rat1 .pellet 40 119 == 34
-- From precision 20 the doubled square already lands at 125 after three rounds,
-- and no coarser start does so in three. The start is never coarser than
-- `mahlerPrec` unless the doubled stored square already is.
#guard fastStart rat1 .nk 20 119 == 19
#guard (atom1_20.refineTo? 119 .nk).map (·.square.prec) == some 125
#guard fastStart rat1 .nk 17 119 == 16
-- The complete driver, which `refineTo?` runs when the local pass fails, still
-- refines the atom from its doubled stored square.
#guard
  (match refineAtom? atom1_20 64 .nkThenPellet with
    | some r => 64 ≤ r.square.prec && DyadicSquare.discsMeet atom1_20.square r.square
    | none => false)

/-! Atoms with a large `|c₂/c₁|`. Near a simple root the Newton step leaves
error about `|c₂/c₁|·e²`, so the atom target is `max (prec + 2) (2·prec − max 0 (L − 2))`
with `L` an upper bound on `log₂ |c₂/c₁|`.
For `√2·2^{-50}` (`2^{100}X² − 2`) and `1 + √2·2^{-50}` that ratio is about
`2^{48}`; for `√2·2^{-200}` it is about `2^{198}`. -/

private def sqrt2Small : ZPoly := DensePoly.ofCoeffs #[-2, 0, 2 ^ 100]
private def onePlusSmall : ZPoly := DensePoly.ofCoeffs #[2 ^ 100 - 2, -(2 ^ 101), 2 ^ 100]
private def sqrt2Tiny : ZPoly := DensePoly.ofCoeffs #[-2, 0, 2 ^ 400]

/-- The isolated atom of `p` with the largest real centre. -/
private def rightAtom (p : ZPoly) : Option (DyadicRootIsolation p) :=
  (isoAtoms p 1 .nkThenPellet).bind fun isos =>
    isos.foldl (fun acc i => match acc with
      | none => some i
      | some j => if j.square.re < i.square.re then some i else some j) none

/-- The lineage-local loop from the concentric square at precision `start`
reaches `target` with one atom within `fuel` rounds, and that atom meets the
stored one. -/
private def fastReaches (p : ZPoly) (start target : Int) (fuel : Nat) : Bool :=
  match rightAtom p with
  | none => false
  | some iso =>
    match refineFastLoop p target .nkThenPellet fuel
        #[⟨#[{ iso.square with prec := start }], 1⟩] with
    | some #[.atom r] => target ≤ r.square.prec && DyadicSquare.discsMeet iso.square r.square
    | _ => false

-- Two hundred bits above the stored precision take at most four refinement rounds,
-- not one round per bit.
#guard (rightAtom sqrt2Small).any fun iso =>
  fastReaches sqrt2Small (iso.square.prec - 1) (iso.square.prec + 200) 4
#guard (rightAtom onePlusSmall).any fun iso =>
  fastReaches onePlusSmall (iso.square.prec - 1) (iso.square.prec + 200) 4
-- At the stored centre for `2^{400}X² − 2` the bound is `L = 199`. At precision
-- 198, `2·prec − (L − 2) = 199` is below the clamp, so the atom step requests
-- `prec + 2 = 200`. From precision 199 the certifying test and subdivision still
-- reach precision 600.
#guard (rightAtom sqrt2Tiny).any fun iso =>
  (newtonSquare sqrt2Tiny { iso.square with prec := 198 } 1).prec == 200
#guard fastReaches sqrt2Tiny 199 600 64
#guard
  (match rightAtom sqrt2Tiny with
    | some iso => match iso.refineTo? (iso.square.prec + 1000) with
      | some r => iso.square.prec + 1000 ≤ r.square.prec &&
          DyadicSquare.discsMeet iso.square r.square
      | none => false
    | none => false)

private def repeatedAwayAtom : DyadicRootIsolation repeatedAway :=
  ⟨⟨1, 0, 32⟩, .nk (by decide)⟩

-- Mixed refinement needs only local simplicity of the selected root; the
-- repeated root at `2` does not prevent total refinement of the atom at `1`.
#guard
  (match repeatedAwayAtom.refineTo? 64 .nkThenPellet with
    | some r => 64 ≤ r.square.prec &&
        DyadicSquare.discsMeet repeatedAwayAtom.square r.square
    | none => false)

private def refined1_20 : RefinedIsolation rat1 := ⟨atom1_20, by decide⟩
private def refined1_22 : RefinedIsolation rat1 := ⟨atom1_22, by decide⟩
private def refined2_20 : RefinedIsolation rat1 := ⟨atom2_20, by decide⟩

-- `sameRoot` is `true` for two isolations of the root `1` and `false` across
-- the distinct roots `1` and `2`.
#guard RefinedIsolation.sameRoot refined1_20 refined1_22
#guard RefinedIsolation.sameRoot refined1_20 refined1_20
#guard !RefinedIsolation.sameRoot refined1_20 refined2_20

/-! # Witnesses `witness` / `nkWitness` at degree 3.

At degree 3 both witnesses are dischargeable by kernel `decide` (the `@[expose]`
list-fold witness bodies reduce), which is exercised here on the square
`⟨1, 0, 4⟩` centred at the root `1`; the Boolean checkers additionally pin
success at each root and failure off-root or at the wrong root count. -/

example : nkWitness rat1 ⟨1, 0, 4⟩ := by decide
example : witness rat1 ⟨1, 0, 4⟩ 1 := by decide

-- `witnessCheck`: `k = 1` fires at the roots `1` and `2`, but `k = 2` fails (the
-- disc holds a single simple root).
#guard witnessCheck rat1 ⟨1, 0, 4⟩ 1
#guard witnessCheck rat1 ⟨2, 0, 4⟩ 1
#guard !witnessCheck rat1 ⟨1, 0, 4⟩ 2

-- `nkWitnessCheck`: fires at the roots `1` and `2`, fails far from every root.
#guard nkWitnessCheck rat1 ⟨1, 0, 4⟩
#guard nkWitnessCheck rat1 ⟨2, 0, 4⟩
#guard !nkWitnessCheck rat1 ⟨10, 10, 4⟩

/-! # `rootFree`: `T₀` emptiness certificate.

Certifies a disc holds no root far from the roots, and (correctly) fails to
certify a disc centred on a root. -/

#guard rootFree rat1 ⟨10, 10, 4⟩
#guard !rootFree rat1 ⟨1, 0, 4⟩
#guard !rootFree rat1 ⟨-3, 0, 4⟩
#guard rootFree cheb10 ⟨10, 10, 4⟩
-- Exercise the bounded-precision Graeffe `T₀` kernel directly even though
-- the public small-degree route above intentionally keeps the exact fast path.
#guard softRootFree cheb10 ⟨10, 10, 4⟩

-- `(2^512 X - 2)^2` has its double root outside this disc. Graeffe
-- resolves the exclusion even though the level-zero exact test cannot.
private def deepPair : ZPoly := DensePoly.ofCoeffs #[4, -(2 ^ 514), 2 ^ 1024]

#guard !exactRootFree deepPair ⟨0, 0, 512⟩
#guard softRootFree deepPair ⟨0, 0, 512⟩

-- Cancellation beyond the rounded precision ladder must fall back to the
-- exact check: this disc is much narrower than its distance from the root 1.
private def nearRootSquare : DyadicSquare :=
  ⟨Dyadic.ofIntWithPrec (2 ^ 512 + 1) 512, 0, 1078⟩

-- The rounded constant ball contains zero although the polynomial does not
-- vanish anywhere in this disc. The soft filter is inconclusive, not unsound.
-- These failure guards deliberately pin the exact-fallback route; a stronger
-- soft filter may require different fallback fixtures.
#guard
  let c := softTaylorCoeff rat1 nearRootSquare.center 1 64 0
  0 < c.radius && decide (CoeffBall.normOne c.center ≤ c.radius)
#guard !softRootFree rat1 nearRootSquare
#guard exactRootFree rat1 nearRootSquare
#guard rootFree rat1 nearRootSquare

-- Exercise the public large-degree route and its exact fallback at depth.
private def deepUnity : ZPoly :=
  DensePoly.ofCoeffs (#[-1] ++ Array.replicate 31 0 ++ #[1])

private def deepUnitySquare : DyadicSquare :=
  ⟨Dyadic.ofIntWithPrec (2 ^ 7376 + 3) 7376, 0, 7376⟩

#guard !softRootFree deepUnity deepUnitySquare
#guard exactRootFree deepUnity deepUnitySquare
#guard rootFree deepUnity deepUnitySquare

/-! # `taylor`: exact Gaussian-dyadic expansion.

`taylor p 0` casts the coefficients (`p(X + 0) = p(X)`); a shift by the root `1`
of `rat1` gives `p(X + 1) = X³ + 3X² − 4X`, hand-computed by synthetic division.
The `mignotte` and `cheb10` expansions at `0` re-derive their committed
coefficient arrays. -/

#guard taylor rat1 (0, 0) == #[((6 : Dyadic), (0 : Dyadic)), (-7, 0), (0, 0), (1, 0)]
#guard taylor rat1 (1, 0) == #[((0 : Dyadic), (0 : Dyadic)), (-4, 0), (3, 0), (1, 0)]
#guard taylor mignotte (0, 0) ==
  #[((-1 : Dyadic), (0 : Dyadic)), (200, 0), (-10000, 0), (0, 0), (0, 0), (1, 0)]
#guard taylor cheb10 (0, 0) ==
  #[((-1 : Dyadic), (0 : Dyadic)), (0, 0), (50, 0), (0, 0), (-400, 0), (0, 0),
    (1120, 0), (0, 0), (-1280, 0), (0, 0), (512, 0)]

/-! # `mahlerPrec` and `cauchyExp`: closed forms.

Each value is the hand-evaluated closed form of the module docstrings, not a
value read back from the function. -/

-- `mahlerPrec = 3 + ⌈T/2⌉` with `T = (n+2)⌈lg n⌉ + (n−1)⌈lg(n+1)⌉ + 2(n−1)⌈lg A⌉`.
#guard mahlerPrec rat1 == 16              -- n = 3, A = 7
#guard mahlerPrec mignotte == 76          -- n = 5, A = 10000
#guard mahlerPrec cheb10 == 144           -- n = 10, A = 1280
#guard mahlerPrec linear == 3             -- degenerate n = 1

-- `cauchyExp = ⌈lg ⌈(L + M)/L⌉⌉` for leading magnitude `L`, max non-leading `M`.
#guard cauchyExp rat1 == 3                -- L = 1, M = 7
#guard cauchyExp mignotte == 14           -- L = 1, M = 10000
#guard cauchyExp cheb10 == 2              -- L = 512, M = 1280
#guard cauchyExp constant == 0            -- degenerate degree 0

/-! # `Component.refine1`: subdivision, `T₀` discard, gluing.

One round splits each square into four children one bit finer, discards children
whose discs certifiably hold no root, and glues the survivors. Far from every
root all four children are discarded and the component dies; the Cauchy square of
`rat1` keeps all four survivors (a connected `2×2` block) at one finer level; a
second round reaches two levels finer, with `candidateK` preserved throughout. -/

/-- The Cauchy start component of `rat1` (a single square at `prec = −3`). -/
private def cauchyRat1 : Component :=
  if h : 0 < rat1.natDegree then Component.cauchy rat1 h else ⟨#[], 0⟩

#guard (Component.refine1 rat1 ⟨#[⟨100, 100, 4⟩], 1⟩).isEmpty
#guard
  (match Component.refine1 rat1 cauchyRat1 with
    | #[c] =>
        c.squares.size == 4 && c.candidateK == cauchyRat1.candidateK &&
          c.squares.all fun s => s.prec == -(cauchyExp rat1 : Int) + 1
    | _ => false)
#guard
  ((Component.refine1 rat1 cauchyRat1).flatMap (Component.refine1 rat1)).all fun c =>
    c.candidateK == cauchyRat1.candidateK &&
      c.squares.all fun s => s.prec == -(cauchyExp rat1 : Int) + 2

/-- A rational-complex conjugate pair chosen so that one root is within
`0.0005` leaf units of a grid corner at `separationDepth = 40`. The four
corner squares survive `T₀` and glue. Their exact level-zero Pellet checks
remain inconclusive; the public Graeffe witness may now succeed before gluing,
but the overlapping squares still cannot emit separately. -/
private def cornerPair : ZPoly :=
  DensePoly.ofCoeffs #[1458, -265410, 24157225]

private def cornerSquare (i j : Int) : DyadicSquare :=
  ⟨Dyadic.ofIntWithPrec (6040043530 + i) 40,
    Dyadic.ofIntWithPrec (6040043530 + j) 40, 40⟩

private def cornerSurvivors : Array DyadicSquare :=
  #[cornerSquare (-1) (-1), cornerSquare (-1) 1,
    cornerSquare 1 (-1), cornerSquare 1 1]

#guard separationDepth cornerPair == 40
#guard cornerSurvivors.all fun s =>
  !rootFree cornerPair s &&
    !TaylorShift.witnessCheck s (TaylorShift.compute cornerPair s.center) 1
-- Graeffe resolves at least one singleton that the exact level-zero check
-- above cannot; overlapping discs still force the squares through gluing.
#guard cornerSurvivors.any fun s => softWitnessCheck cornerPair s 1
#guard cornerSurvivors.any fun s => softCandidate? cornerPair s [1, 2] == some 1
#guard
  (match glueCovered cornerSurvivors with
    | #[squares] =>
        witnessCheck cornerPair (encSquare squares) 1 &&
          (Component.certify? cornerPair .nk ⟨squares, 1⟩).isSome &&
          (Component.certify? cornerPair .nkThenPellet ⟨squares, 1⟩).isSome
    | _ => false)

/-- Two translated four-cycles remain distinct maximal components. -/
private def twoCornerComponents : Array DyadicSquare :=
  cornerSurvivors ++
    #[cornerSquare 99 99, cornerSquare 99 101,
      cornerSquare 101 99, cornerSquare 101 101]

#guard
  let components := glueCovered twoCornerComponents
  components.size == 2 && components.all fun squares => squares.size == 4

/-! # `Component.certify?`: per-component certification.

A tight component at a simple root certifies as an atom; a component far from
every root certifies as nothing; a component around the double root of the
non-squarefree input certifies as a `k = 2` cluster. -/

#guard
  (match Component.certify? rat1 .nkThenPellet ⟨#[⟨1, 0, 20⟩], 1⟩ with
    | some (.atom _) => true
    | _ => false)
#guard (Component.certify? rat1 .nkThenPellet ⟨#[⟨100, 100, 20⟩], 1⟩).isNone
#guard
  (match Component.certify? multiple .nkThenPellet ⟨#[⟨5, 0, 4⟩], 2⟩ with
    | some (.cluster cl) => cl.k == 2
    | _ => false)

/-! # `mignotte` (squarefree): the adversarial close-pair fixture.

The runtime squarefreeness decision confirms `mignotte` has only simple
roots, and its coefficient array is re-derived by `taylor` at `0` above.
`ZPoly.isolateComplexRoots?` must find all five roots: the close real pair straddling `1/100`
(separation about `2^{−16.4}`), the real root near `21.5377`, and the
complex pair near `−10.78 ± 18.66i`. It checks that worklist re-entry retains
only squares covering the certified disc and that all three large-magnitude
roots are preserved under every atom strategy. -/

#guard (if HasOnlySimpleRoots mignotte then true else false)

#guard (if h : HasOnlySimpleRoots mignotte then
    match ZPoly.isolateComplexRoots? mignotte h 8 with
    | some ax =>
        ax.size == 5 &&
          -- the close pair: exactly two atom centres within 10⁻³ of 1/100
          nearCount (1/100) 0 (1/1000) ax == 2 &&
          -- the three large-magnitude roots (reference values to 5 decimal
          -- digits, far coarser than the certified radii, so proximity of
          -- the centre is the right test), each matched exactly once
          nearCount (215377/10000) 0 (1/1000) ax == 1 &&
          nearCount (-107788/10000) (186580/10000) (1/1000) ax == 1 &&
          nearCount (-107788/10000) (-186580/10000) (1/1000) ax == 1
    | none => false
  else false)

#guard (if h : HasOnlySimpleRoots mignotte then
    match ZPoly.isolateComplexRoots? mignotte h 8 .nk,
        ZPoly.isolateComplexRoots? mignotte h 8 .pellet with
    | some a, some b => a.size == 5 && b.size == 5
    | _, _ => false
  else false)

/-! # Reflection equivariance of the soft Pellet check.

`AtomCertificate.neg` and `.conj` transport a certificate to the reflected
square without re-running a checker, and callers such as `rcf` later re-decide
`atomWitness` on the transported square, so every atom check must give the
same answer on a square and on its reflection. The soft Graeffe check rounds ball
centres, and that rounding must be an odd function for this to hold. Each
instance below sits within a few units of the soft check's acceptance threshold
at the 256-bit tier: the exact Pellet check rejects it, and so does the
Newton-Kantorovich check in the negation instance. With direction-dependent
centre rounding, the reflected check rejects; the kernel checks the reflected
side. -/

/-- Monic cubic with roots `-3`, `-3 - β` and `-3 - β - 2^257 - 12345`, where
the local root ratio `β·2^{-260}` lies just above the soft acceptance threshold
for the square of half-width `2^{260}` centred at `-3`. -/
private def negThreshold : ZPoly := DensePoly.ofCoeffs
  #[338194883439624061979871656604449510102735571492596751245794891808320774911499951509784079974280167738825360916448104679081237397005931502076106203882056836254,
    112731627813208020659957218868149836700911857164198917081931630602773591637166714212140508513312150788870250595021113037617765473807679216366813704189282933211,
    21236293049507295142736420598985401692714863562113824122905224926100965087995934, 1]

private def negSquare : DyadicSquare := ⟨Dyadic.ofInt (-3), 0, -260⟩

#guard !nkWitnessCheck negThreshold negSquare
#guard !TaylorShift.witnessCheck negSquare (TaylorShift.compute negThreshold negSquare.center) 1

#guard witnessCheck negThreshold negSquare 1

set_option maxRecDepth 100000 in
private theorem negThreshold_neg_atom :
    atomWitness negThreshold.negRoots negSquare.neg := by decide +kernel

/-- Quartic with roots `3 ± n·i` and `3 + β ± n·i`, `n = 40·2^{260} + 7`, where
`β` puts the square of half-width `2^{260}` centred at `3 + n·i` just above the
soft Pellet acceptance threshold. -/
private def conjThreshold : ZPoly := DensePoly.ofCoeffs
  #[30768018442023321690193988361694808282984135921588642878379751301099002111570547999461024724180857410309716166343345590863660886080532976000088550191854315361120826086455944354138872910225984726017554267964021059707707371633726941067373575466885573573414630246382289722537080986296629296946600327587635440759959598431524,
    -115543378137115553850326665391785876691905870900736982306286259843852749464165465508881101795489405288457998529850173464579603913983702755479938341148150844297895550845904244965247569369879434855638644219864019894624436826632435926579200000,
    11094337277627477688579354536900759694300438533204153753517669887272076416773939771970630361295965286740141168654401071520091041900989970262413006052695371704400,
    -21039108480969638710478117042658656442085955411816596693854969186888404769536000, 1]

private def conjSquare : DyadicSquare :=
  ⟨Dyadic.ofInt 3,
    Dyadic.ofInt 74106937111882365071085430405560261026092790186009960985252853765064402969559047,
    -260⟩

#guard !TaylorShift.witnessCheck conjSquare (TaylorShift.compute conjThreshold conjSquare.center) 1

#guard witnessCheck conjThreshold conjSquare 1

set_option maxRecDepth 100000 in
private theorem conjThreshold_conj_witness :
    witness conjThreshold conjSquare.conj 1 := by decide +kernel


/-! The ticked refinement returns the pure refinement: counting ticks in `StateM Nat`, every
root of the isolation reaches `target`, agrees with `refineTo?`, and ticks more than twice. -/

/-- Every root's `refineToM?` agrees with `refineTo?`, reaches `target`, and ticks at least
three times. -/
private def refineTicks (p : ZPoly) (target : Int) : Bool :=
  if h : HasOnlySimpleRoots p then
    match ZPoly.isolateComplexRoots? p h 0 with
    | some isos => isos.size == p.natDegree && isos.all fun iso =>
      let (r, n) := (iso.refineToM? (modify (· + 1) : StateM Nat Unit) target).run 0
      r.1.map (·.square) == (iso.refineTo? target).map (·.square) &&
        r.1.any (fun i => decide (target ≤ i.square.prec)) && decide (2 < n)
    | none => false
  else false

#guard refineTicks phi5 2000 && refineTicks phi12 2000

end RootsConformance
end Hex
