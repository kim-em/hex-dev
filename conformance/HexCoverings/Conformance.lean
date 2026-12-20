/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus
import HexResultant

/-!
Oracle: none (core); pinned Z3 4.15.4.0 and cvc5 1.5.0 verdicts and model checks through
`scripts/oracle/coverings_z3.py` and `scripts/oracle/coverings_cvc5.py`, python-flint 0.9.0
univariate residues and their signs at the model sample through
`scripts/oracle/coverings_flint.py`, and python-flint 0.9.0 checks of the exported refutation
certificates (root counts, cells, coverage, atom signs and factorizations, and McCallum's or
Collins' projection with its product identities) through `scripts/oracle/coverings_refutation_flint.py`
(CI).
Mode: always (core); `if_available` (CI), with Z3 and python-flint required under
`HEX_REQUIRE_ORACLES=1` and cvc5 `if_available` even then.
Covered operations:
- Recursive views: `Poly.level`, `coeffsIn`, `reductaIn`, `derivIn`, `normalize`, `factors`.
- Projection: the Laplace determinant `SubresultantMinor.det` behind `Poly.detSquare`, the compiled
  `Poly.pscAt`, the kernel specification `Poly.psc`, `collinsRaw`, `project` (reusing
  `HexResultant.Collins`).
- Resultant certificates: `Chain.produce`, `Chain.check`, `Chain.Kron.check`, `Chain.certify`,
  the tick of `Chain.certifyM` and of its fallback `Chain.laplaceM` through Brown's sequence,
  `Chain.resultant`, `Chain.checkFor`, `Chain.linearRes`, `Chain.subst`.
- Lifting: `specialize`, `rootsOver`, `nullified`, `ratBetween`, `simplestBetween`.
- Search: `search`, `holdsAt`, the covering tree and its cell data, and the tick of `searchWithStatsM`.
- Guards: `denseSize` and `denseDecline?` on the input, `Poly.denseSize` and
  `projectionDecline?` on projection outputs, and the search's projection-coefficients decline
  (`Budget.projectionSize`).
- Models: `presentation` and its read-off `trivialEntries?`, `exportSample` and the tick of
  `exportSampleM`, `signWitness` and its enclosure `Enclose.sign`, `modelCert` and the tick of
  `modelCertM`, `checkModel` and the tick of `checkModelM`, `solve`, and the compiled
  entry point `solveEIO` with its tick.
- Refutations: `solve` certifies with `Covering.checkRefutationWith`; `Cert.refutation` and
  `Cert.checkRefutation`, over one and two variables, with mutations.
Covered properties:
- `psc 0` is the hand-derived resultant of two univariate polynomials, with its sign.
- Produced chain certificates are accepted, in packed monomials and at an integer point, and
  return the Laplace `psc 0`; `Chain.checkFor` returns hand-derived signed resultants,
  also when it reads its certificate for the reversed pair; narrowed points reject;
  `Chain.subst` returns both components, also for an empty list and `b = 0`; `Chain.resultant`
  returns it with or without a certificate, in either argument order; with a linear input it
  is the substitution, with no certificate.
- Projection contains the leading coefficient (also a nonconstant one, as a member by itself
  before factoring), discriminant and resultant factors; `psc` reads the fixed degree bounds,
  not the specialized degrees; the Laplace determinant of an equal pair is the closed form
  `selfPscs`, so an equal pair adds no projection factor.
- Determinants are the product of the diagonal of a triangular matrix and the sign of a
  permutation, up to size 8, `Hex.CAD.Cert.replayDetSize`.
- `specialize` evaluates every coefficient in the next coordinate exactly; `rootsOver`
  returns the distinct roots in increasing order, over rational and irrational prefixes.
- Every `sat` model satisfies the formula exactly; committed verdicts are fixed; `holdsAt`
  is false at hand-chosen points, including one where a strict comparison fails by equality.
- The forced covering of `(x - y)² < 0` is the section `x = 0` and its two sectors, each
  split into the section `y = x` and its two sectors.
- Rational sample points lie strictly inside their gaps.
- Every `unsat` covering's top-level cells cover the real line.
- Exported model certificates check; mutated signs, scales, coordinates,
  denominators, intervals, formulas and arities reject, and so do a
  well-formed sample of the wrong conjugate and a zero sign claimed for a
  nonzero value; the enclosure never certifies a zero sign, settles a sign by bisection where
  the Taylor bound on the whole interval fails, and returns `0` at a root of even multiplicity.
  `exportSample` and `modelCert` on hand-chosen rational and algebraic tuples denote their
  coordinates, and a coordinate degree above `exportDegree`, or an irrational sample at
  `exportFuel = 0`, is refused with the limit named.
- `denseSize` and `Poly.denseSize` are the hand-counted dense array sizes, and the guards
  decline exactly above their limits; the search declines a raw projection one coefficient past
  `Budget.projectionSize` and decides at the limit.
Covered edge cases:
- Constant formulas, nullified specializations, repeated roots (`(x - y)²`),
  algebraic samples of degree four, eight and twelve, atoms of degree four, eight and twelve
  (four and twelve in a projected coordinate), equal
  pairs, a nonconstant leading coefficient, gaps in the reducta, a constant and
  an absent coordinate under normalization and reducta, three-variable
  instances, a formula of constants under the dense-coefficients guard, and a sparse term of
  degree `10¹²` that it measures without allocating.

Sizes: determinants reach size 8, the top of the `core` range. The seeded formulas of
`Corpus.random` keep total degree 2 and coefficients in `[-3, 3]`, for the reason given
there; larger degrees and coefficients are in the named cases. Atoms reach degree 8 in `x₀`,
whose family is never projected (`octic`), and degree 12, the top of the range, in a projected
coordinate (`fibre-dodecic`). The compiled projection reads every principal subresultant
coefficient of a pair off one Brown subresultant sequence (`collinsRaw_eq_impl`), in
`O((m + 1) (n + 1))` coefficient operations for degrees `m` and `n`, so it expands no
determinant of size `2d - 1` for a member of degree `d`.
-/

open Hex Hex.RealFormula Hex.Coverings

private def x : RealFormula.Poly 2 := MvPoly.X 0
private def y : RealFormula.Poly 2 := MvPoly.X 1
private def c (k : Int) : RealFormula.Poly 2 := MvPoly.C k

/-! # Recursive views -/

/-- `x y² + 2y - x`, quadratic in `y`. -/
private def quad : RealFormula.Poly 2 := x * y * y + c 2 * y - x
/-- `x y³ + y - 1`, with a gap in its degrees in `y`. -/
private def gappy : RealFormula.Poly 2 := x * y * y * y + y - c 1
/-- `x² - 1`, free of `y`. -/
private def yFree : RealFormula.Poly 2 := x * x - c 1
/-- `x y`, vanishing identically in `y` over `x = 0`. -/
private def xy : RealFormula.Poly 2 := x * y
/-- `x y - x`, squarefree and primitive. -/
private def xyMinusX : RealFormula.Poly 2 := x * y - x

#guard Poly.level (c 3) == 0 && Poly.level x == 1 && Poly.level xy == 2
#guard Poly.level (y * y - 1) == 2
#guard (Poly.coeffsIn 1 quad).toList == [-x, c 2, x]
-- The interior zero coefficient of `y²` in `x y³ + y - 1` is kept.
#guard (Poly.coeffsIn 1 gappy).toList == [c (-1), c 1, 0, x]
#guard Poly.reductaIn 1 quad == [quad, c 2 * y - x, -x]
#guard Poly.reductaIn 1 (0 : RealFormula.Poly 2) == []
-- A gap in the degrees: the reductum of `x y³ + y - 1` drops straight to degree one.
#guard Poly.reductaIn 1 gappy == [gappy, y - c 1, c (-1)]
-- In a coordinate the polynomial does not use, it is its own only reductum.
#guard Poly.reductaIn 1 yFree == [yFree]
#guard (Poly.coeffsIn 0 quad).toList == [c 2 * y, y * y - c 1]
#guard (Poly.coeffsIn 1 yFree).toList == [yFree]
#guard Poly.derivIn 1 quad == c 2 * x * y + c 2
#guard Poly.derivIn 0 quad == y * y - c 1
#guard Poly.derivIn 1 yFree == 0
#guard Poly.normalize (c (-6) * x * y + c 4) == c 3 * x * y - c 2
-- Zero stays zero, and a constant normalizes to `1` whatever its sign.
#guard Poly.normalize (0 : RealFormula.Poly 2) == 0 && Poly.normalize (c (-7)) == 1
-- The leading term is the lexicographically largest, `x` most significant: in `4x - 2y²`
-- it is `4x`, not the term of higher degree, so the sign is kept.
#guard Poly.normalize (c 4 * x - c 2 * y * y) == c 2 * x - y * y
-- `5 (x - y)²` has the one factor `x - y`, normalized: its lexicographically leading term
-- `x` has a positive coefficient. The coarse fallback, which need not split the square, may
-- keep the normalized `(x - y)²` instead; either way the content `5` is dropped.
#guard
  let root := x - y
  let fs := Poly.factors (root * root * c 5)
  fs == [root] || fs == [root * root]
#guard Poly.factors (c 7) == []
-- Only the product of the factors is checked, so they need not be irreducible: for the
-- squarefree, primitive `x y - x` with positive leading coefficient their product is the
-- input, and each is nonconstant and normalized.
#guard let fs := Poly.factors xyMinusX
  fs.foldl (· * ·) 1 == xyMinusX && fs.all fun f => !Poly.isConst f && Poly.normalize f == f

/-! # Projection -/

/-- `f = y² - 2`, dense in `y`. -/
private def resF : DensePoly (RealFormula.Poly 2) := Poly.toDense 1 (y * y - c 2)
/-- `g = y³ - y + 1`, dense in `y`. -/
private def resG : DensePoly (RealFormula.Poly 2) := Poly.toDense 1 (y * y * y - y + c 1)
/-- `Res(f, g) = ∏_{f(α) = 0} g(α)` for monic `f`: `g ≡ y + 1 (mod f)`, so
`Res(f, g) = (√2 + 1)(1 - √2) = -1`. -/
private def resFG : RealFormula.Poly 2 := c (-1)

-- `psc₀` of two univariate polynomials is their resultant.
#guard Poly.pscAt resF resG 0 == resFG

-- The Laplace determinant of `Poly.detSquare`, a kernel specification without a compiled body:
-- a determinant needing a pivot swap, a polynomial determinant, and the empty one.
#guard SubresultantMinor.det (R := RealFormula.Poly 2) (n := 2) (fun i j => if i = j then 0 else c 1) == c (-1)
#guard SubresultantMinor.det (n := 2) (fun i j => #[#[x, y], #[c 1, c 1]][i]![j]!) == x - y
#guard SubresultantMinor.det (R := RealFormula.Poly 2) (n := 0) (fun _ _ => 0) == 1
-- Size 8: an upper-triangular matrix is the product of its diagonal, whatever lies above it;
-- size 6: the matrix of the cycle `i ↦ i + 1 mod 6`, an odd permutation, scaled by `y`.
#guard
  let diag := #[x, y, x, y, x + c 1, y - c 1, c 2, c (-1)]
  SubresultantMinor.det (R := RealFormula.Poly 2) (n := 8) (fun i j =>
    if j.val < i.val then 0
    else if i = j then diag[i.val]!
    else x * y + c ((i.val + j.val : Nat) : Int)) == diag.foldl (· * ·) (c 1)
#guard SubresultantMinor.det (R := RealFormula.Poly 2) (n := 6) (fun i j =>
    if j.val = (i.val + 1) % 6 then y else 0) == -(y * y * y * y * y * y)

-- Equal pairs: on a reductum and itself the Laplace determinant gives the closed form
-- `selfPscs`, zero below the degree (two equal columns) and the empty determinant `1` at it.
#guard [y * y - x, y * y * y - x * y + c 1].all fun f =>
  let v := Poly.toDense 1 f
  DensePoly.Subresultant.pscsWith SubresultantMinor.det v v == DensePoly.selfPscs v &&
    DensePoly.selfPscs v == List.replicate v.natDegree 0 ++ [1]

-- Chain certificates return the Laplace resultant, over one base variable.
private def chainAgrees (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  match Chain.check 1 (Chain.coeffLists v) (Chain.coeffLists w) (Chain.produce v w) with
  | some r =>
    MvPoly.Kernel.beq r (MvPoly.Kernel.toList (Poly.pscAt v w 0))
  | none => false

private def chainRejects (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  (Chain.check 1 (Chain.coeffLists v) (Chain.coeffLists w) (Chain.produce v w)).isNone

private def b : RealFormula.Poly 1 := MvPoly.X 0

/-! Dense inputs over `ℤ[b]` in the main variable `X`, coefficients constant first. -/
private def qb : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [-1, b, 1]
private def qa : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b, 0, 1]
private def cubic : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b * b - 1, 0, b, 1]
private def constB : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b]
private def qc : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, b, 1]
private def linX : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [0, 1]
private def linB : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b, -1]
private def linC : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b + 2, b * b - 3]
private def linA : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b, 1]
private def cubicB : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b, 1, b, 1]
private def cubeTwo : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [2, 0, 0, 1]
private def linHuge : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, b ^ 32768]
private def palin : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, b + 1, b + 1, 1]
private def cubicC : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, 2, b, 5]
private def quart : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, 2, 3, 4, 5]
private def linE : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, 2 * b]
private def cube : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [0, 0, 0, 1]
private def linD : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [-b, 1]
private def sqDiff : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [-(b * b), 0, 1]
/-- `1 - 16 b³`, the resultant of `X³ + 2` and `2b X + 1`, as a kernel list. -/
private def cubeRes : KPoly := [([3], -16), ([0], 1)]

#guard chainAgrees qa qb
#guard chainAgrees cubic qb
#guard chainAgrees cubic qa
#guard chainAgrees quart linB
#guard chainAgrees cubicB qc
#guard chainAgrees palin qc
-- Outside the packing bounds the certificate is rejected, not mis-checked: `Res(X³, y^32768 X + 1)`
-- is `1`, but its first scale `y^65536` does not fit.
#guard chainRejects cube linHuge
-- A constant second argument is outside the checker's domain.
#guard chainRejects linA constB

-- The same certificates checked at an integer point (`Chain.Kron.check`), at the point
-- `pointFor` chooses, and rejected at points too narrow for the identities.
private def kronAt (v w : DensePoly (RealFormula.Poly 1))
    (pt : Chain.Kron.Point → Chain.Kron.Point := id) : Option KPoly :=
  let f := Chain.coeffLists v
  let g := Chain.coeffLists w
  let c := Chain.produce v w
  Chain.Kron.check 1 (pt (Chain.Kron.pointFor 1 f g c)) f g c

private def kronAgrees (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  match kronAt v w with
  | some r =>
    MvPoly.Kernel.beq r (MvPoly.Kernel.toList (Poly.pscAt v w 0))
  | none => false

#guard kronAgrees qa qb
#guard kronAgrees cubic qb
#guard kronAgrees cubic qa
#guard kronAgrees quart linB
#guard kronAgrees cubicB qc
#guard kronAgrees palin qc
-- Degrees beyond the packing bounds only widen the point.
#guard kronAgrees cube linHuge
#guard (kronAt cubic qb
  fun pt => { pt with W := 2 }).isNone
#guard (kronAt cubic qb
  fun pt => { pt with vars := pt.vars.map fun vb => (vb.1, 2) }).isNone
#guard (kronAt cubic qb
  fun pt => { pt with vars := [] }).isNone
#guard (kronAt cubic qb
  fun pt => { pt with vars := pt.vars ++ pt.vars }).isNone
#guard (kronAt linA constB).isNone

-- Two base variables with unequal radices: both representations return the Laplace resultant,
-- in either order of the listed variables, and halving one radix rejects.
private def u0 : RealFormula.Poly 2 := MvPoly.X 0
private def u1 : RealFormula.Poly 2 := MvPoly.X 1
private def v2 : DensePoly (RealFormula.Poly 2) := DensePoly.ofList [u0 * u0 * u1 - 1, u1, 0, 1]
private def w2 : DensePoly (RealFormula.Poly 2) := DensePoly.ofList [u0, u1 * u1 * u1 + u0, 1]
private def kronAt2 (pt : Chain.Kron.Point → Chain.Kron.Point) : Option KPoly :=
  let f := Chain.coeffLists v2
  let g := Chain.coeffLists w2
  let c := Chain.produce v2 w2
  Chain.Kron.check 2 (pt (Chain.Kron.pointFor 2 f g c)) f g c

#guard (Chain.Kron.pointFor 2 (Chain.coeffLists v2) (Chain.coeffLists w2)
  (Chain.produce v2 w2)).vars.map Prod.fst == [1, 0]
#guard match kronAt2 id, kronAt2 fun pt => { pt with vars := pt.vars.reverse },
    Chain.check 2 (Chain.coeffLists v2) (Chain.coeffLists w2) (Chain.produce v2 w2) with
  | some a, some b, some c =>
    let r := Chain.laplace v2 w2
    MvPoly.Kernel.beq a r && MvPoly.Kernel.beq b r && MvPoly.Kernel.beq c r
  | _, _, _ => false
#guard (kronAt2 fun pt => { pt with
  vars := pt.vars.map fun vb => if vb.1 = 1 then (1, vb.2 / 2) else vb }).isNone

-- `Kron.check` accepts other points within `Kron.maxBits`, so the tactics decline a certificate
-- whose witness has another point than `pointFor`'s (`Chain.Witness.canonical` is their test)
-- before building the proof term. `certify`'s point is `pointFor`'s; a wider or permuted one is declined, and a
-- packed witness has no point to compare.
#guard match (Chain.certify cubic qb).1, (Chain.certify v2 w2).1 with
  | some w, some w2' => w.point.isSome && w.canonical 1 && w2'.canonical 2 &&
    !({ w with point := w.point.map fun pt => { pt with W := pt.W + 1 } } :
      Chain.Witness).canonical 1 &&
    !({ w with point := w.point.map fun pt =>
      { pt with vars := pt.vars.map fun vb => (vb.1, 2 * vb.2) } } : Chain.Witness).canonical 1 &&
    !({ w2' with point := w2'.point.map fun pt =>
      { pt with vars := pt.vars.reverse } } : Chain.Witness).canonical 2 &&
    ({ w with point := none } : Chain.Witness).canonical 1
  | _, _ => false

/-- The points of the resultant witnesses of a covering and the coverings below it. -/
private partial def points : Covering.Cover → Nat
  | .mk _ _ _ children _ certs =>
    (certs.map fun rc => (rc.args.filter fun w => w.any (·.point.isSome)).length +
        (rc.prim.flatten.flatten.filter fun w => w.any (·.point.isSome)).length).sum +
      (children.map fun
        | .conflict .. => 0
        | .split _ _ _ c => points c).sum

/-- The McCallum certificates exported for the named and fallback cases. -/
private def mcCorpus : List Covering.Cover :=
  (Corpus.named ++ Corpus.fallback).filterMap fun case =>
    match search case.formula with
    | .unsat cover => (Covering.refutation case.formula cover {} .mcCallum).toOption
    | _ => none

/-- Every point of a covering's witnesses widened to about `2^30` bits. -/
private partial def widen : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    let w (x : Option Chain.Witness) := x.map fun w => { w with point := w.point.map fun pt =>
      { pt with W := 2 ^ 30 / (pt.vars.map Prod.snd).foldl (· * ·) 1 } }
    .mk fam req chain (children.map fun
        | .split c m p sub => .split c m p (widen sub)
        | n => n) assign
      (certs.map fun rc => { args := rc.args.map w, prim := rc.prim.map (·.map (·.map w)) })

-- Every point of every McCallum certificate exported for the named and fallback cases is
-- `pointFor`'s (the certificates of the kernel modules `KernelRefutations`), and they have some.
-- With every point widened to `2^30` bits `Cover.canonical`, the tactics' pre-check, rejects
-- them by comparing the points alone, without evaluating them; a check at such a point can take minutes (97 s for
-- `Res(x¹⁶ + y·x + z, (y + z + 1)·x² + x + 1)`).
#guard mcCorpus.all (·.canonical 0) && 0 < (mcCorpus.map points).sum &&
  (mcCorpus.filter (0 < points ·)).all fun c => !(widen c).canonical 0

/-- The coefficient lists and certificate of `Res(x¹⁶ + y·x + z, (y + z + 1)·x² + x + 1)`, with a
point of about `2^24` bits. -/
private def wideInputs : List KPoly × List KPoly × Chain.Cert × Chain.Kron.Point :=
  let y : RealFormula.Poly 2 := MvPoly.X 0
  let z : RealFormula.Poly 2 := MvPoly.X 1
  let f : DensePoly (RealFormula.Poly 2) := DensePoly.ofList ([z, y] ++ List.replicate 14 0 ++ [1])
  let g : DensePoly (RealFormula.Poly 2) := DensePoly.ofList [1, 1, y + z + 1]
  let cf := Chain.coeffLists f
  let cg := Chain.coeffLists g
  let c := Chain.produce f g
  let pt := Chain.Kron.pointFor 2 cf cg c
  (cf, cg, c, { pt with W := 2 ^ 24 / (pt.vars.map Prod.snd).foldl (· * ·) 1 })

/-- The check at the wide point (`point = true`) or packed, with a tick that counts its calls and
throws at the `j`-th (never, for `j = 0`): the verdict or the error, and the number of calls. -/
private def ticked (point : Bool) (j : Nat) : Except String (Option KPoly) × Nat :=
  let (cf, cg, c, pt) := wideInputs
  let tick : ExceptT String (StateM Nat) Unit := do
    modify (· + 1)
    if j == (← get) then throw "stop"
  Id.run (ExceptT.run (if point then Chain.Kron.checkM tick 2 pt cf cg c
    else Chain.checkM tick 2 cf cg c) |>.run 0)

-- Both checks accept after more than 100 ticks, and a tick that throws at its `j`-th call stops
-- the check there, for `j` near the start, in the middle and at the last call.
#guard [true, false].all fun point =>
  match ticked point 0 with
  | (.ok (some _), n) =>
    100 < n && [2, n / 2, n].all fun j => match ticked point j with
      | (.error "stop", used) => used == j
      | _ => false
  | _ => false

/-- `Chain.resultant` on the coefficient lists of dense inputs in one base variable. -/
private def resL (w : Option Chain.Witness) (v u : DensePoly (RealFormula.Poly 1)) : KPoly :=
  Chain.resultant 1 w (Chain.coeffLists v) (Chain.coeffLists u)

/-- `Chain.checkFor` on the coefficient lists of dense inputs in one base variable. -/
private def checkL (w : Chain.Witness) (v u : DensePoly (RealFormula.Poly 1)) : Option KPoly :=
  Chain.checkFor 1 w (Chain.coeffLists v) (Chain.coeffLists u)

/-- `Chain.linearRes` on the coefficient lists of dense inputs in one base variable. -/
private def linearL (v u : DensePoly (RealFormula.Poly 1)) : Option KPoly :=
  Chain.linearRes 1 (Chain.coeffLists v) (Chain.coeffLists u)

-- `Chain.resultant` is the Laplace resultant whatever certificate it is given: the inputs'
-- own (read for `(g, f)` when `deg f < deg g`, here with the sign `(-1)^(3·5)`), none, or
-- another pair's, which `check` rejects.
private def resultantAgrees (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  let r := Chain.laplace v w
  (Chain.certify v w).1.isSome && MvPoly.Kernel.beq (Chain.certify v w).2 r &&
    MvPoly.Kernel.beq (resL (Chain.certify v w).1 v w) r &&
    MvPoly.Kernel.beq (resL none v w) r &&
    MvPoly.Kernel.beq (resL (Chain.certify w qa).1 v w) r

/-- The witness of `certify` with its first scale replaced, which `check` rejects although the
inputs match. -/
private def corrupt (v w : DensePoly (RealFormula.Poly 1)) : Option Chain.Witness :=
  (Chain.certify v w).1.map fun c => { c with cert := { c.cert with h₂ := [([0], 2)] } }

-- `certify` checks small pairs at a point; the same certificate is accepted in packed monomials.
#guard match (Chain.certify qb qa).1 with
  | some c => c.point.isSome &&
      (checkL c qb qa).isSome &&
      (checkL { c with point := none } qb
        qa).isSome
  | none => false
-- `checkFor` returns the signed resultant. `Res(X² + bX - 1, X² + b) = (b + 1)² + b³`: the
-- product of `X² + bX - 1` over the roots `±√(-b)` of the monic `X² + b`, with the sign
-- `(-1)^(2·2) = 1` of exchanging them. `Res(X³ - b, X⁵ + 1) = b⁵ + 1`: at a root `α` of
-- `X³ - b`, `α⁵ + 1 = b α² + 1`, and the `α²` are the roots of `X³ - b²`; the certificate is
-- read for the reversed pair, with the sign `(-1)^(3·5) = -1`.
private def cubeB : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [-b, 0, 0, 1]
private def quintic : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, 0, 0, 0, 0, 1]
#guard match (Chain.certify qb qa).1 with
  | some c => (checkL c qb qa).any
      (MvPoly.Kernel.beq · (MvPoly.Kernel.toList (b * b * b + b * b + MvPoly.C 2 * b + 1)))
  | none => false
#guard match (Chain.certify cubeB quintic).1 with
  | some c => (checkL c cubeB quintic).any (MvPoly.Kernel.beq · (MvPoly.Kernel.toList (b ^ 5 + 1)))
  | none => false
#guard match corrupt qb qa with
  | some c =>
    (checkL c qb qa).isNone &&
      MvPoly.Kernel.beq
        (resL (some c) qb qa)
        (Chain.laplace qb qa)
  | none => false
#guard resultantAgrees cubic
  (DensePoly.ofList [1, 2, b, 5, 0, 1])
#guard resultantAgrees qb cubic
#guard resultantAgrees cubic qa

-- With a linear input the resultant is the substitution (`linearRes`), with no certificate,
-- whatever witness is supplied: `g = x` (the constant coefficient up to sign), a nontrivial
-- `a·x + b`, both orders (the sign `(-1)^(deg g)` when `f` is linear), and both linear.
private def linearAgrees (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  let r := Chain.laplace v w
  let other := (Chain.certify qb qa).1
  (linearL v w).isSome && (Chain.certify v w).1.isNone && other.isSome &&
    MvPoly.Kernel.beq (Chain.certify v w).2 r &&
    MvPoly.Kernel.beq (resL none v w) r &&
    MvPoly.Kernel.beq (resL other v w) r

#guard linearAgrees cubic linX
#guard linearAgrees linX cubic
#guard linearAgrees cubicC linC
#guard linearAgrees linC cubicC
#guard linearAgrees linC qa
#guard linearAgrees linB (DensePoly.ofList [2, b + 1])
#guard linearAgrees sqDiff linD
#guard (resL none sqDiff linD).isEmpty

/-! Heartbeats reach Brown's sequence. `Chain.produceM` ticks before each Brown step,
coefficient product and exact division other than sign changes, so producing the certificate of
`Res(x²⁵⁶ + y·x + z, (y + z + 1)·x² + x + 1)` in `x` under 1000 heartbeats stops with the
heartbeat error named after the tick. -/

/-- `x²⁵⁶ + y·x + z`, with `y = x₀` and `z = x₁`. -/
private def brownF : DensePoly (RealFormula.Poly 2) :=
  DensePoly.ofList ([MvPoly.X 1, MvPoly.X 0] ++ List.replicate 254 0 ++ [1])

/-- `(y + z + 1)·x² + x + 1`. -/
private def brownG : DensePoly (RealFormula.Poly 2) :=
  DensePoly.ofList [1, 1, MvPoly.X 0 + MvPoly.X 1 + 1]

/--
info: (deterministic) timeout at `«resultant certificate»`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_meta do
  let init ← IO.getNumHeartbeats
  Lean.tryCatchRuntimeEx (do
    let _ ← withTheReader Lean.Core.Context
        (fun c => { c with maxHeartbeats := 1000 * 1000, initHeartbeats := init }) <|
      Chain.produceM (Lean.Core.checkSystem "resultant certificate") brownF brownG
    Lean.logInfo "completed") fun e => do Lean.logInfo e.toMessageData

/-! `Chain.certifyM` passes its tick to `Chain.produceM`. On
`Res(x¹⁶ + y·x + z, (y + z + 1)·x² + x + 1)`, accepted at its point, it ticks once first,
through `produceM` (`P` ticks), once before the point check and through the check (`K` ticks),
so at least `P + K + 2` times; producing the certificate without the tick would give `K + 2`. -/

/-- `x¹⁶ + y·x + z`. -/
private def brownF16 : DensePoly (RealFormula.Poly 2) :=
  DensePoly.ofList ([MvPoly.X 1, MvPoly.X 0] ++ List.replicate 14 0 ++ [1])

/-- A tick that counts. -/
private def countTick : StateM Nat Unit := modify (· + 1)

#guard
  let ((w, _), n) := (Chain.certifyM countTick brownF16 brownG).run 0
  let p := ((Chain.produceM countTick brownF16 brownG).run 0).2
  match w with
  | some w =>
    let k := ((Chain.checkForM countTick 2 w (Chain.coeffLists brownF16)
      (Chain.coeffLists brownG)).run 0).2
    w.point.isSome && 0 < p && p + k + 2 ≤ n
  | none => false

/-! The fallback `Chain.laplaceM`, which `certifyM` runs when it rejects its certificate, computes
the same resultant by `Poly.pscM`'s Brown's sequence. It ticks once before the sequence, so a
second tick is one inside it. -/

/--
info: (deterministic) timeout at `«resultant fallback»`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
info: ticked inside Brown's sequence: true
-/
#guard_msgs in
run_meta do
  let ticks ← IO.mkRef (0 : Nat)
  let init ← IO.getNumHeartbeats
  Lean.tryCatchRuntimeEx (do
    let _ ← withTheReader Lean.Core.Context
        (fun c => { c with maxHeartbeats := 1000 * 1000, initHeartbeats := init }) <|
      Chain.laplaceM (do ticks.modify (· + 1); Lean.Core.checkSystem "resultant fallback")
        brownF brownG
    Lean.logInfo "completed") fun e => do Lean.logInfo e.toMessageData
  Lean.logInfo m!"ticked inside Brown's sequence: {decide (1 < (← ticks.get))}"

-- The kernel reduces the substitution: `Res(x³ + 2, 2b·x + 1) = 1 - 16b³`, on coefficient lists
-- and from the dense inputs.
example : (Chain.subst 1 (Chain.coeffLists linE)[1]! (Chain.coeffLists linE)[0]!
    (Chain.coeffLists cubeTwo)).1 = cubeRes := by decide +kernel
-- Its power component is `(-a)^(n + 1) = (-2b)⁴ = 16 b⁴`; the empty list gives `(0, 1)`; with
-- `b = 0` only the constant coefficient survives, `2 · (-2b)³ = -16 b³`.
#guard
  let l := Chain.coeffLists linE
  let a := l[1]!
  let p := MvPoly.Kernel.toList (MvPoly.C 16 * b ^ 4)
  (Chain.subst 1 a l[0]! (Chain.coeffLists cubeTwo)).2 == p &&
    Chain.subst 1 a l[0]! [] == ([], MvPoly.Kernel.toList (1 : RealFormula.Poly 1)) &&
    Chain.subst 1 a [] (Chain.coeffLists cubeTwo) ==
      (MvPoly.Kernel.toList (MvPoly.C (-16) * b ^ 3), p)
example : resL none cubeTwo linE =
    cubeRes := by decide +kernel
#guard MvPoly.Kernel.beq
  (Chain.laplace cubeTwo linE)
    cubeRes
-- A constant input is left to the Laplace determinant.
#guard (linearL constB linX).isNone
#guard (linearL linX constB).isNone

-- The projection of the unit circle contains `x² - 1` (discriminant factors).
#guard
  let p := project 1 [Corpus.circle]
  p.contains (x - c 1) && p.contains (x + c 1)

-- Resultant of two circles: the common `x = 1/2` appears.
#guard (project 1 [Corpus.circle, Corpus.shiftedCircle]).contains
  (c 2 * x - c 1)

/-- `x y² + y - 1`, with the nonconstant leading coefficient `x`. -/
private def lcPoly : RealFormula.Poly 2 := x * y * y + y - c 1

-- A nonconstant leading coefficient: `x y² + y - 1` projects to its leading coefficient
-- `x` and its discriminant `1 + 4x`. Before factoring, the coefficient `x` is a member by
-- itself, apart from `Res(f, ∂f) = -x (1 + 4x)`, normalized `4x² + x`.
#guard
  let p := project 1 [lcPoly]
  p.contains x && p.contains (c 4 * x + c 1)
#guard
  let r := collinsRaw 1 [lcPoly]
  r.contains x && r.contains (c 4 * x * x + x)
-- The coefficient slice of the unnormalized projection, ahead of the subresultant
-- coefficients: the coefficients of each reductum `0, -1, y - 1, x y² + y - 1` in turn, the
-- leading coefficient `x` last.
#guard (DensePoly.collinsProjectionWith SubresultantMinor.det
    [Poly.toDense 1 lcPoly]).take 7 ==
  [c 0, c (-1), c (-1), c 1, c (-1), c 1, x]

-- The fixed degree bound: at the formal degrees `(2, 1)` the principal subresultant
-- coefficient `psc₀` of `x y² + y - 2` and its derivative is `Res = -x (1 + 8x)`, zero at
-- `x = 0`, where the degree drops; at the specialized degrees `(1, 0)` that of `y - 2` and
-- `1` is the unit `1`, and at the formal degrees `(2, 1)` the same pair has `psc₀ = 0`, since
-- both padded leading coefficients vanish and the first row of the matrix is zero. The
-- formal-degree `Poly.psc` has no compiled body; the kernel checks it.
#guard
  let v := Poly.toDense 1 (x * y * y + y - c 2)
  let w := Poly.toDense 1 (y - c 2)
  Poly.pscAt v v.derivative 0 == -(c 8 * x * x + x) && Poly.pscAt w w.derivative 0 == 1
example : Poly.psc (Poly.toDense 1 (y - c 2)) (Poly.toDense 1 (y - c 2)).derivative 2 1 0 = 0 := by
  decide +kernel
-- At the formal degrees `(2, 3)` of `f = y² - 2` and `g = y³ - y + 1`: `psc₀` is their
-- resultant `resFG`, through the `5 × 5` Laplace determinant. `psc₁` is the
-- determinant of the `3 × 3` matrix of `coeffMatrixAt 2 3 1 1`, with two `f`-columns and one
-- `g`-column, rows `[f₂, f₃, g₃]`, `[f₁, f₂, g₂]` and, at `l = 1`, `[f₀, f₁, g₁]`:
-- `det [[1, 0, 1], [0, 1, 0], [-2, 0, -1]] = -1 + 2 = 1`.
example : Poly.psc resF resG 2 3 0 = resFG := by decide +kernel
-- A degree-zero operand at formal degrees `(2, 0)`: `Res(f, 3) = 3²`, the value `3` at each of
-- the two roots of the monic `f`; the matrix is `3` times the `2 × 2` identity.
example : Poly.psc resF (Poly.toDense 1 (c 3)) 2 0 0 = c 9 := by decide +kernel
example : Poly.psc resF resG 2 3 1 = c 1 := by decide +kernel

-- `(x - y)²` projects to `x` alone: its coefficients `1, -2x, x²` factor into `x`, and its
-- discriminant vanishes.
#guard project 1 [(x - y) * (x - y)] == [x]

-- The raw Collins projection, before factoring: for `y² - x` it contains `x`
-- (the trailing coefficient `-x` and the discriminant both normalize to it), and
-- with `y - 1` the resultant, normalized to `x - 1`; a family with constant
-- coefficients and discriminant projects to nothing.
#guard (collinsRaw 1 [y * y - x]).contains x
#guard let r := collinsRaw 1 [y * y - x, y - c 1]
  r.contains x && r.contains (x - c 1)
#guard collinsRaw 1 [y * y - c 2] == []

/-! # Lifting -/

/-- The real roots `-√2, √2` of `t² - 2`. -/
private def sqrt2Roots : Array RAN := ZPoly.realAlgebraicRoots (DensePoly.ofList [-2, 0, 1])
private def sqrt2 : RAN := sqrt2Roots[1]!
private def half : RAN := RealAlgebraicNumber.ofRat (1 / 2)

-- `specialize` returns the coefficients in the next coordinate: at `x = 1/2` the circle is
-- `y² - 3/4`; at `x = 0`, `x y` keeps both (zero) coefficients; at `x = √2`, `x² y - y + x²`
-- is `y + 2`, rational from an irrational coordinate, and `x y + 1` is `√2 y + 1`.
#guard (specialize #[half] Corpus.circle).toList.map
  (·.toRat?) == [some (-3 / 4), some 0, some 1]
#guard (specialize #[0] xy).toList.map (·.toRat?) == [some 0, some 0]
#guard (specialize #[sqrt2] (x * x * y - y + x * x)).toList.map (·.toRat?) == [some 2, some 1]
#guard match (specialize #[sqrt2] (x * y + c 1)).toList with
  | [a, b] => a.toRat? == some 1 && b == sqrt2 && b.toRat?.isNone
  | _ => false

/-- The real roots `-√3/2, √3/2` of `4t² - 3`. -/
private def sqrt3Half : Array RAN := ZPoly.realAlgebraicRoots (DensePoly.ofList [-3, 0, 4])

-- `rootsOver` returns the distinct real roots in increasing order: `±√3/2` for the circle over
-- `x = 1/2`, `±√2` for `y² - x²` over the irrational `x = √2`, and the double root `1` of
-- `(y - x - 1)²` over `x = 0` once.
#guard rootsOver #[half] Corpus.circle == sqrt3Half
#guard rootsOver #[sqrt2] (y * y - x * x) == sqrt2Roots
#guard rootsOver #[0] ((y - x - c 1) * (y - x - c 1)) == #[1]
#guard (rootsOver #[RealAlgebraicNumber.ofRat 2] Corpus.circle).size == 0
#guard nullified #[0] xy && !nullified #[1] xy
-- Nullified at an irrational coordinate: `x² y - 2y` over `x = √2`.
#guard nullified #[sqrt2] (x * x * y - c 2 * y) && !nullified #[sqrt2] (x * x * y - y)
#guard (rootsOver #[0] xy).size == 0
#guard simplestBetween (some (1 / 3)) (some (1 / 2)) == 2 / 5
#guard simplestBetween (some (-5 / 2)) (some (-2)) == -7 / 3
#guard simplestBetween none (some (-7 / 2)) == -4
#guard simplestBetween (some 0) none == 1
#guard
  let r := sqrt2Roots
  let m := ratBetween (some r[0]!) (some r[1]!)
  m == 0 && r[0]! < m && m < r[1]!
#guard
  let r := sqrt2Roots
  let m := ratBetween (some r[1]!) none
  r[1]! < m
-- Both ends unbounded give `0`; close ends, one irrational, give a rational strictly between.
#guard ratBetween none none == 0
#guard
  let h := RealAlgebraicNumber.ofRat (3 / 2)
  let m := ratBetween (some sqrt2) (some h)
  sqrt2 < m && m < h && m.toRat?.isSome

/-! # Search -/

-- The named, fallback and biconditional cases have the verdicts they record (`Corpus.Case.sat`); every model
-- satisfies its formula exactly and every top-level covering covers the line.
#guard (Corpus.named ++ Corpus.fallback ++ Corpus.biconditionals).all fun case =>
  match case.sat, search case.formula with
  | some true, .sat m => m.size == case.arity && holdsAt m case.formula
  | some false, .unsat cover => case.arity == 0 || (uncovered (cover.map (·.info.cell))).isNone
  | _, _ => false

/-- The forced `(x - y)² < 0` (`square-negative`): unsatisfiable, since a square is never
negative. -/
private def forced : QF 2 := Corpus.squareNegative

/-- The section at `r` (`0`), the sector below it (`1`) and the sector above it (`2`). -/
private def around (r : RAN) : Hex.Coverings.Cell → Option Nat
  | .section s => if s == r then some 0 else none
  | .sector none (some h) => if h == r then some 1 else none
  | .sector (some l) none => if l == r then some 2 else none
  | _ => none

/-- Cells that are exactly the section at `r` and the two sectors it bounds, once each, with
each sample in its cell. -/
private def aroundOnce (r : RAN) (cells : List (CellInfo 2)) : Bool :=
  cells.all (fun i => i.cell.contains i.sample) &&
    (cells.filterMap fun i => around r i.cell).mergeSort (· ≤ ·) == [0, 1, 2]

/-- A fibre covering of `(x - y)² < 0` over `x = r`: three conflicts, the section `y = r` and
the two sectors it bounds. -/
private def fibre (r : RAN) (cells : List (Tree 2)) : Bool :=
  cells.length == 3 && cells.all (fun t => match t with | .conflict _ => true | _ => false) &&
    aroundOnce r (cells.map (·.info))

-- The forced `(x - y)² < 0`: its projection is `x` (see § Projection), so the covering of
-- `x` is the section `x = 0` and the two sectors it bounds, each split and its sample in its
-- cell, and over each sample `r` the fibre is covered by `y = r` and the sectors around it.
#guard match search forced with
  | .unsat cover =>
    cover.length == 3 && aroundOnce 0 (cover.map (·.info)) && cover.all (fun t => match t with
      | .split i children => fibre i.sample children
      | .conflict _ => false)
  | _ => false

-- One conflict sample covers the line for `false ∨ false`.
#guard match search (.or .ff .ff : QF 1) with
  | .unsat _ => true
  | _ => false

-- The search runs its tick on every level and sample: a counting tick sees the
-- covering of the forced `(x - y)² < 0` one call at a time, and a throwing tick
-- stops the search at its first call.
/-- A tick that counts its calls. -/
private def count : StateM Nat Unit := modify (· + 1)

private def ticks : Nat :=
  ((searchWithStatsM (m := StateM Nat) count
    forced).run 0).2

#guard ticks ≥ 3

/-- The error a throwing tick raises, which must reach the caller unchanged. -/
private def stopError : String := "stop"

#guard match searchWithStatsM (m := Except String) (throw stopError) forced with
  | .error e => e == stopError
  | _ => false

/-- The satisfiable `x > 0`. -/
private def positive : QF 1 := .atom ⟨MvPoly.X 0, .gt⟩

-- On `x > 0` the counting tick runs at least once, on entering the first level, and the
-- search finds a model; a throwing tick stops that search too.
#guard
  let (r, k) := (searchWithStatsM (m := StateM Nat) count positive).run 0
  k ≥ 1 && match r.1 with | .sat _ => true | _ => false
#guard match searchWithStatsM (m := Except String) (throw stopError) positive with
  | .error e => e == stopError
  | _ => false

-- A ticked entry point at a caller's own monad needs only `Monad`: the default
-- `Factorizer` instance supplies the factorization, and the outcome is the pure one's.
#guard
  let (o, k) := (solveM (m := StateT Nat Id) (modify (· + 1)) positive).run 0
  k ≥ 1 && match o, solve positive with
    | .sat _, .sat _ => true
    | _, _ => false
-- `true` over one variable has a model at the first sample, and the counting tick
-- runs on entering the first level.
#guard
  let (r, k) := (searchWithStatsM (m := StateM Nat) count (.tt : QF 1)).run 0
  k ≥ 1 && match r.1 with | .sat _ => true | _ => false

/-! # The dense-coefficients and projection-coefficients guards

`denseSize` is the largest dense coefficient array `Poly.coeffsIn` allocates for an atom of the
formula, the exponent plus one maximized over terms and coordinates, with `0` for a formula of
constants; `denseDecline?` declines exactly when it exceeds the limit. `Poly.denseSize` and
`projectionDecline?` measure a list of projection outputs the same way, and the search applies
them to every raw projection before it factors it. -/

/-- `x₀ ^ e + x₁ < 0`, with a sparse term of degree `e`. -/
private def sparse (e : Nat) : QF 2 :=
  .atom ⟨MvPoly.ofTerms [(⟨#[e, 0], rfl⟩, 1), (⟨#[0, 1], rfl⟩, 1)], .lt⟩

/-- `¬ (x² y³ - 1 = 0) ∨ y - x < 0`: the term `x² y³` allocates `4` coefficients in `y`. -/
private def mixed : QF 2 := .or (.not (.atom ⟨x * x * y * y * y - c 1, .eq⟩)) (.atom ⟨y - x, .lt⟩)

#guard denseSize mixed == 4
#guard denseSize (.atom ⟨x, .lt⟩ : QF 2) == 2
#guard denseSize (.atom ⟨c 5, .lt⟩ : QF 2) == 0
-- A degree of `10¹²` is measured from the sparse term, with nothing allocated.
#guard denseSize (sparse (10 ^ 12)) == 10 ^ 12 + 1
#guard denseDecline? 4 "r" mixed == none
#guard denseDecline? 3 "r" mixed ==
  some s!"{denseName} exceeded: limit 3, requested 4; r"
#guard denseDecline? 0 "r" (.atom ⟨c 5, .lt⟩ : QF 2) == none
#guard denseDecline? (10 ^ 12) "r" (sparse (10 ^ 12)) ==
  some s!"{denseName} exceeded: limit {10 ^ 12}, requested {10 ^ 12 + 1}; r"

#guard Poly.denseSize (c 7) == 0
#guard Poly.denseSize (x * y * y) == 3
#guard projectionDecline? 0 "r" ([] : List (RealFormula.Poly 2)) == none
#guard projectionDecline? 4 "r" [x, y * y * y, c 2] == none
#guard projectionDecline? 3 "r" [x, y * y * y, c 2] ==
  some s!"{projectionName} exceeded: limit 3, requested 4; r"

/-- `y² = 3 ∧ y = x⁴`, satisfied at `(3^(1/8), √3)`. Its inputs allocate at most `5`
coefficients, but projecting `y` yields `Res_y(y² - 3, y - x⁴) = x⁸ - 3`, with `9`; the other
members are the leading coefficients `1`, the constant discriminant `12` of `y² - 3` and
coefficients of degree at most `4` in `x`. -/
private def eighthRoot : QF 2 := .and (.atom ⟨y * y - c 3, .eq⟩) (.atom ⟨y - x * x * x * x, .eq⟩)

#guard denseSize eighthRoot == 5
-- With the projection limit at `8` the search declines on that projection; at `9` it finds the
-- model, as under the default limit.
#guard match search eighthRoot { projectionSize := 8 } with
  | .unknown r => r == s!"{projectionName} exceeded: limit 8, requested 9; " ++
      "a larger `Budget.projectionSize` raises it"
  | _ => false
#guard match search eighthRoot { projectionSize := 9 }, search eighthRoot with
  | .sat _, .sat _ => true
  | _, _ => false

/-! # Model certificates -/

private def twoCircles : QF 2 := Corpus.twoCirclesModel

/-- `x² = 2 ∧ y > x`. -/
private def aboveRoot : QF 2 := .and (.atom ⟨x * x - c 2, .eq⟩) (.atom ⟨y - x, .gt⟩)

-- `holdsAt` at points chosen by hand, false as well as true: `(1/2, ±√3/2)` lie on both
-- circles, and only the upper one has `y > 0`; at `(√2, √2)` the equation holds and the
-- strict `y > x` fails by equality, while `(√2, 2)` satisfies both.
#guard
  holdsAt #[half, sqrt3Half[1]!] twoCircles && !holdsAt #[half, sqrt3Half[0]!] twoCircles
#guard !holdsAt #[sqrt2, sqrt2] aboveRoot &&
  holdsAt #[sqrt2, RealAlgebraicNumber.ofRat 2] aboveRoot

/-- `x² = 2 ↔ y > x`. -/
private def rootIffAbove : QF 2 := .iff (.atom ⟨x * x - c 2, .eq⟩) (.atom ⟨y - x, .gt⟩)

-- `holdsAtM` agrees with `holdsAt` on an `iff`, and both are right by hand: at `(√2, √2)` the
-- equation holds and `y > x` fails, at `(√2, 2)` both hold, and at `(0, 0)` both fail.
#guard
  let pts := #[#[sqrt2, sqrt2], #[sqrt2, RealAlgebraicNumber.ofRat 2],
    #[RealAlgebraicNumber.ofRat 0, RealAlgebraicNumber.ofRat 0]]
  pts.map (fun t => Id.run (holdsAtM (pure ()) t rootIffAbove)) == #[false, true, true] &&
    pts.map (holdsAt · rootIffAbove) == #[false, true, true]

private def twoCirclesCert : Option ModelCert := match solve twoCircles with
  | .sat cert => some cert
  | _ => none

-- The exported model `(1/2, √3/2)` checks: a degree-two sample with a rational
-- first coordinate and a sign witness per atom.
#guard match twoCirclesCert with
  | some cert => checkModel 2 twoCircles.kernelBody cert &&
      cert.sample.m.natDegree == 2 && cert.signs.map (·.sign) == [0, 0, 1]
  | none => false

-- A search model that does not satisfy the formula exports, and its certificate is rejected:
-- `(1/2, -√3/2)` lies on both circles, with `y < 0`.
/-- info: internal error: exported model rejected -/
#guard_msgs in
#eval match certify twoCircles {} (.sat #[half, sqrt3Half[0]!]) with
  | .unknown r => IO.println r
  | _ => IO.println "certified"

-- Rational models use `m = t` on `(-1, 1)` with constant coordinates.
#guard match solve (.and (.atom ⟨x - c 3, .gt⟩) (.atom ⟨y + x, .lt⟩) : QF 2) with
  | .sat cert => cert.sample.m.natDegree == 1 &&
      cert.sample.coords.all (fun (a, _) => a.natDegree == 0)
  | _ => false

-- Negative mutations reject.
#guard match twoCirclesCert with
  | none => false
  | some cert =>
    let φ := twoCircles.kernelBody
    let flip := { cert with signs := cert.signs.map fun w => { w with sign := -w.sign } }
    let drop := { cert with signs := cert.signs.drop 1 }
    let negScale := { cert with signs := cert.signs.map fun w => { w with scale := -w.scale } }
    let coord := { cert with sample := { cert.sample with
      coords := cert.sample.coords.map fun (a, d) => (a, d + 1) } }
    let wide := { cert with sample := { cert.sample with
      lo := Dyadic.ofIntWithPrec (-4) 0, hi := Dyadic.ofIntWithPrec 4 0 } }
    let zeroDen := { cert with sample := { cert.sample with
      coords := cert.sample.coords.map fun (a, _) => (a, 0) } }
    -- A zero sign claimed for a nonconstant remainder, here that of `y = √3/2`.
    let zeroSign := { cert with signs := cert.signs.map fun w =>
      if w.remainder.size > 1 then { w with sign := 0 } else w }
    cert.signs.any (·.remainder.size > 1) && !checkModel 2 φ zeroSign &&
    !checkModel 2 φ flip && !checkModel 2 φ drop && !checkModel 2 φ negScale &&
      !checkModel 2 φ coord && !checkModel 2 φ wide && !checkModel 2 φ zeroDen &&
      !checkModel 2 (QF.not twoCircles).kernelBody cert && !checkModel 3 φ cert

/-- `x² = 2 ∧ x ⋈ 0 ∧ 2y = 1`. -/
private def rootHalfWith (r : Cmp) : QF 2 :=
  .and (.atom ⟨x * x - c 2, .eq⟩) (.and (.atom ⟨x, r⟩) (.atom ⟨c 2 * y - c 1, .eq⟩))
/-- `x² = 2 ∧ x > 0 ∧ 2y = 1`, holding at `(√2, 1/2)` only. -/
private def rootHalf : QF 2 := rootHalfWith .gt
/-- `x² = 2 ∧ x < 0 ∧ 2y = 1`, holding at `(-√2, 1/2)` only. -/
private def rootHalfNeg : QF 2 := rootHalfWith .lt

-- `exportSample` and `modelCert` on hand-chosen tuples. A rational tuple has a degree-one `m`
-- and the coordinates `num / den` as constants. The algebraic tuple `(√2, 1/2)` denotes its
-- coordinates, as the sign witnesses of `rootHalf` show, and `(-√2, 1/2)` does not satisfy it.
-- A coordinate degree above `exportDegree` is refused, naming the limit. The rational model
-- `(1/2, -3)` of `2x = 1 ∧ y + 3 = 0` certifies directly. The certificate at `(-√2, 1/2)`
-- denotes that point: it checks for `x² = 2 ∧ x < 0 ∧ 2y = 1`.
/-- The rational tuple `(1/2, -3)`. -/
private def halfMinusThree : Array RAN := #[half, RealAlgebraicNumber.ofRat (-3)]
/-- `2x = 1 ∧ y + 3 = 0`, holding at `(1/2, -3)` only. -/
private def halfMinusThreeEqs : QF 2 := .and (.atom ⟨c 2 * x - c 1, .eq⟩) (.atom ⟨y + c 3, .eq⟩)
#guard match exportSample halfMinusThree with
  | .ok s => s.m.natDegree == 1 &&
      s.coords.map (fun (a, d) => (a.natDegree, a.coeff 0, d)) == [(0, 1, 2), (0, -3, 1)]
  | .error _ => false
#guard match modelCert rootHalf.kernelBody #[sqrt2, half] with
  | .ok cert => checkModel 2 rootHalf.kernelBody cert
  | .error _ => false
#guard match modelCert rootHalf.kernelBody #[sqrt2Roots[0]!, half] with
  | .ok cert => !checkModel 2 rootHalf.kernelBody cert && checkModel 2 rootHalfNeg.kernelBody cert
  | .error _ => false
#guard match modelCert halfMinusThreeEqs.kernelBody halfMinusThree with
  | .ok cert => checkModel 2 halfMinusThreeEqs.kernelBody cert
  | .error _ => false
#guard match exportSample #[sqrt2] (degree := 1) with
  | .error e => (e.splitOn "exportDegree = 1").length > 1
  | .ok _ => false
-- With `exportFuel = 0` no isolation refinement is allowed, so an irrational sample is refused,
-- naming the guard; a rational sample needs no refinement and still exports.
#guard match exportSample #[sqrt2] (fuel := 0) with
  | .error e => (e.splitOn s!"{exportFuelName} exportFuel = 0").length > 1
  | .ok _ => false
#guard match exportSample halfMinusThree (fuel := 0) with
  | .ok s => s.m.natDegree == 1
  | .error _ => false

-- `presentation` reads off the coordinates of a tuple whose coordinates are the largest one or
-- rational (`trivialEntries?`). They are the coordinates `QAdjoin.ofAlgebraics?` recovers through
-- the power table: on the empty tuple, on tuples with repeats, zero and negative and non-integer
-- rationals, at real generators of degree two and three (each real root of a cubic), at a
-- rational generator and at a nonreal generator (a root of `x² + 1`). A tuple with two
-- independent irrationals has none.
/-- The three real roots of `x³ - 3x + 1`. -/
private def cubicRoots : Array RAN := ZPoly.realAlgebraicRoots (DensePoly.ofList [1, -3, 0, 1])
/-- The real cube root of two. -/
private def cbrt2 : RAN := (ZPoly.realAlgebraicRoots (DensePoly.ofList [-2, 0, 0, 1]))[0]!
/-- `√3`. -/
private def sqrt3 : RAN := (ZPoly.realAlgebraicRoots (DensePoly.ofList [-3, 0, 1]))[1]!
-- `exportDegree` bounds the field export works in. `(√2, 1 + √2)` has degree product 4 but lies
-- in `ℚ(√2)`, so it exports at `exportDegree = 3`; `(√2, √3)` lies in no field of one coordinate
-- and is declined there by the product. `(2^(1/17), 2^(2/17))` has product 289: its largest
-- degree, 17, is above `towerDegree`, so the recovery is not tried and the product declines it at
-- the default 64. `(2^(1/17), 2^(1/17))` is read off, so only its degree, 17, is bounded.
/-- `1 + √2`. -/
private def onePlusSqrt2 : RAN := (ZPoly.realAlgebraicRoots (DensePoly.ofList [-1, -2, 1]))[1]!
/-- The real roots `2^(1/17)` and `2^(2/17)`. -/
private def root17 : RAN := (ZPoly.realAlgebraicRoots
  (DensePoly.ofList ((-2) :: List.replicate 16 0 ++ [1])))[0]!
private def root17sq : RAN := (ZPoly.realAlgebraicRoots
  (DensePoly.ofList ((-4) :: List.replicate 16 0 ++ [1])))[0]!
#guard match exportSample #[sqrt2, onePlusSqrt2] (degree := 3) with
  | .ok s => s.m.natDegree == 2
  | .error _ => false
#guard match exportSample #[sqrt2, sqrt3] (degree := 3) with
  | .error e => e == degreeDecline 3
      "no sample coordinate's field contains the others, and their degrees have product 4"
  | .ok _ => false
#guard match exportSample #[root17, root17sq] with
  | .error e => (e.splitOn s!"towerDegree = {towerDegree}").length > 1
  | .ok _ => false
#guard match exportSample #[root17, root17] with
  | .ok s => s.m.natDegree == 17
  | .error _ => false
/-- `trivialEntries?` at the largest coordinate agrees with `QAdjoin.ofAlgebraics?` there. -/
private def trivialAgrees (bs : Array AlgebraicNumber) : Bool :=
  match trivialEntries? (largest bs) bs with
  | some e => some e == (QAdjoin.ofAlgebraics? (largest bs) bs).mapM id &&
      (presentation bs).generator == largest bs
  | none => false
private def r (q : Rat) : AlgebraicNumber := (RealAlgebraicNumber.ofRat q).toAlgebraic
/-- A root of `x² + 1`, a nonreal generator. -/
private def imag : AlgebraicNumber := (ZPoly.algebraicRoots (DensePoly.ofList [1, 0, 1]))[0]!
#guard trivialAgrees #[]
#guard trivialAgrees #[sqrt2.toAlgebraic]
#guard trivialAgrees #[sqrt2Roots[0]!.toAlgebraic, half.toAlgebraic]
#guard trivialAgrees #[half.toAlgebraic, sqrt2.toAlgebraic, r 0, sqrt2.toAlgebraic, r (-3)]
#guard trivialAgrees #[cbrt2.toAlgebraic, r (-7 / 4), cbrt2.toAlgebraic]
#guard cubicRoots.size == 3 && cubicRoots.all fun γ => trivialAgrees #[r 5, γ.toAlgebraic, r 0]
#guard trivialAgrees #[r (-2 / 3), r 0, r 5]
#guard !imag.isReal && trivialAgrees #[r 1, imag, r (-1 / 2)]
#guard (trivialEntries? (largest #[sqrt2.toAlgebraic, sqrt3.toAlgebraic])
  #[sqrt2.toAlgebraic, sqrt3.toAlgebraic]).isNone

-- Wrong conjugate: the model's `m` is even, so `(-hi, -lo)` with its own root
-- count is a well-formed sample of the conjugate point `(1/2, -√3/2)`. The
-- witnesses of `(1/2, √3/2)` reject there, and the witnesses computed at the
-- conjugate give `y < 0`, which falsifies the formula.
#guard match twoCirclesCert with
  | none => false
  | some cert =>
    let s := cert.sample
    let φ := twoCircles.kernelBody
    if h : -s.hi < -s.lo then
      match IntTarskiCertificate.certify s.m (LiteralSample.constZ 1) ⟨-s.hi, -s.lo, h⟩ with
      | some count =>
        let conj := { s with lo := -s.hi, hi := -s.lo, count }
        conj.check && !checkModel 2 φ { cert with sample := conj } &&
          ((Kernel.atomPolys φ).mapM (signWitness conj)).any fun signs =>
            signs.map (·.sign) == [0, 0, -1] && !checkModel 2 φ { sample := conj, signs }
      | none => false
    else false

/-! # Refutation certificates -/

private def sumSquares : QF 2 := Corpus.sumSquares

/-- The refutation of `sumSquares` in the `Cert` format, which checks the
Collins projection of each whole family. -/
private def sumSquaresCert : Option Cert.RefutationCert := match search sumSquares with
  | .unsat c => Cert.refutation sumSquares c
  | _ => none

private def circleParabola : QF 2 := Corpus.circleParabola

/-- The `Cert` refutation of a refuted formula, exported and checked. -/
private def certRefutes (φ : QF n) : Bool := match search φ with
  | .unsat c => (Cert.refutation φ c).any (Cert.checkRefutation n φ.kernelBody)
  | _ => false

-- `Cert.refutation` exports refutations that `Cert.checkRefutation` accepts: over two
-- variables, with algebraic boundary points (circle–parabola), and over one variable with
-- no chain point at all (`x² + 1 < 0`).
#guard certRefutes sumSquares && certRefutes circleParabola &&
  certRefutes (.atom ⟨MvPoly.X 0 * MvPoly.X 0 + MvPoly.C 1, .lt⟩ : QF 1)

-- `solve` exports and self-checks refutations; the circle–parabola system
-- needs algebraic boundary points.
#guard sumSquaresCert.isSome
#guard match solve sumSquares with
  | .unsat _ _ => true | _ => false
#guard match solve circleParabola with
  | .unsat _ _ => true | _ => false

-- The covering characterization refutes and certifies.
#guard match search sumSquares { characterization := .covering } with
  | .unsat _ => true | _ => false
#guard match solve sumSquares { characterization := .covering } with
  | .unsat _ _ => true | _ => false
-- Several boundary polynomials and chain points: the circle–parabola system.
#guard match search circleParabola { characterization := .covering } with
  | .unsat _ => true | _ => false

-- The covering of `x₀` stores no projection. Negative mutations reject:
-- another formula, a dropped child, a dropped chain boundary, a wrong
-- assignment, a dropped or wrong projection identity one level down, a
-- shifted root index and a conflict without atom signs.
#guard match sumSquaresCert with
  | none => false
  | some cert =>
    let ok (c : Cert.Cover) (ψ : QF 2 := sumSquares) := Cert.checkRefutation 2 ψ.kernelBody c
    let .mk fam proj chain children assign := cert
    let shift : Cert.Node → Cert.Node
      | .conflict (.sector lo hi) m p a =>
        .conflict (.sector (lo.map fun (k, i) => (k, i + 1)) hi) m p a
      | .split (.sector lo hi) m p s => .split (.sector (lo.map fun (k, i) => (k, i + 1)) hi) m p s
      | n => n
    let forget : Cert.Node → Cert.Node
      | .split c m p (.mk f q ch cs a) => .split c m p (.mk f q ch (cs.map fun
          | .conflict c' m' p' as => .conflict c' m' p' (as.map fun _ => none)
          | n => n) a)
      | n => n
    let nested (g : List Cert.Prod → List Cert.Prod) : Cert.Node → Cert.Node
      | .split c m p (.mk f q ch cs a) => .split c m p (.mk f (g q) ch cs a)
      | n => n
    ok cert && proj.isEmpty && !ok cert (.atom ⟨x * x + y * y, .le⟩) &&
      !ok (.mk fam proj chain children.dropLast assign) &&
      !ok (.mk fam proj chain.dropLast children assign) &&
      !ok (.mk fam proj chain children (assign.map fun _ => children.length)) &&
      !ok (.mk fam proj chain (children.map (nested List.dropLast)) assign) &&
      !ok (.mk fam proj chain
        (children.map (nested (·.map fun p => { p with d := p.d + 1 }))) assign) &&
      !ok (.mk fam proj chain (children.map shift) assign) &&
      !ok (.mk fam proj chain (children.map forget) assign)

-- Regressions: a derivative at the head's scale (`2x² = 1`, `(y + x²)² < 0`),
-- a zero atom, and a closed formula.
#guard match solve Corpus.derivativeScale with
  | .unsat _ _ => true | _ => false
#guard match solve (.atom ⟨0, .gt⟩ : QF 1) with | .unsat _ _ => true | _ => false
#guard match solve (.ff : QF 0) with | .unsat _ _ => true | _ => false
#guard match solve (.not (.atom ⟨MvPoly.C 1, .gt⟩) : QF 0) with | .unsat _ _ => true | _ => false

/-! # Zero signs from an enclosure

The enclosure never certifies a zero sign. At the root `1` of `t - 1` in `(0, 2)` the
remainder `t - 1` vanishes; the bisection gives up, since its first midpoint is that root,
so a zero sign needs a Tarski certificate. The sample's own certificate, of `TaQ(m, 1) = 1`,
does not certify it, and one of `TaQ(m, t - 1) = 0` does. -/

private def rootOne : Option LiteralSample :=
  let m : ZPoly := DensePoly.ofList [-1, 1]
  let lo := Dyadic.ofIntWithPrec 0 0
  let hi := Dyadic.ofIntWithPrec 2 0
  if h : lo < hi then
    (IntTarskiCertificate.certify m (LiteralSample.constZ 1) ⟨lo, hi, h⟩).map fun count =>
      { m, lo, hi, coords := [(DensePoly.ofList [0, 1], 1)], count }
  else none

#guard match rootOne with
  | none => false
  | some s => match s.interval? with
    | none => false
    | some I =>
      s.check && Enclose.sign s.m s.m I == 0 && !s.remainderOK s.m 0 s.count &&
        (IntTarskiCertificate.certify s.m s.m I).any (s.remainderOK s.m 0)

/-! A sign settled only after bisection: `3t - 4` at the root `√2` of `t² - 2` in `(1, 2)` is
positive, since `(3√2)² = 18 > 16`. On `(1, 2)` itself the Taylor bound fails: at the midpoint
`3/2`, with `Y = 2t - 3 ∈ [-1, 1]`, `2 (3t - 4) = 1 + 3Y` and `|1| ≤ 3 · 1`.
Bisecting by the sign of `t² - 2` settles it on `[11/8, 3/2]`.

A root of even multiplicity: `m = (t - 1)²` is positive at both ends of `(0, 2)`, so there is
no sign change to bisect, and the enclosure returns the failure value `0`, here for `t + 1`,
which is positive on the whole interval. -/

private def unitTwo : DyadicInterval :=
  ⟨Dyadic.ofIntWithPrec 1 0, Dyadic.ofIntWithPrec 2 0, by decide⟩
private def zeroTwo : DyadicInterval :=
  ⟨Dyadic.ofIntWithPrec 0 0, Dyadic.ofIntWithPrec 2 0, by decide⟩

/-- Whether the Taylor bound on all of `(1, 2)` gives the remainder with coefficients `cs` the
value `first` (`0` when it fails), and `Enclose.sign` at the root `√2` of `t² - 2` there the
sign `sign`. -/
private def sqrtTwoSign (cs : List Int) (first sign : Int) : Bool :=
  Enclose.signOn cs 1 2 0 == first &&
    Enclose.sign (DensePoly.ofList [-2, 0, 1]) (DensePoly.ofList cs) unitTwo == sign

-- At `√2`, on `(1, 2)` itself: `2 (t + 1) = 5 + Y` and `|5| > 1` settles `1`; `2 (1 - t) =
-- -1 - Y` and `|-1| ≤ 1` does not, and bisection gives `-1` (`1 < √2`).
#guard sqrtTwoSign [1, 1] 1 1
#guard sqrtTwoSign [1, -1] 0 (-1)
#guard sqrtTwoSign [-4, 3] 0 1
#guard Enclose.sign (DensePoly.ofList [1, -2, 1]) (DensePoly.ofList [1, 1]) zeroTwo == 0

/-! # The compiled entry point

`solveEIO` at `IO`: it refutes `x² + y² < 0` with a certificate that checks, after calling
its tick, finds a model of the two circles that checks, and stops when its tick throws. -/

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let ticks ← IO.mkRef (0 : Nat)
  let r ← solveEIO (ε := IO.Error) (ticks.modify (· + 1)) sumSquares
  let n ← ticks.get
  let m ← solveEIO (ε := IO.Error) (pure ()) twoCircles
  let e ← (solveEIO (ε := String) (throw stopError) sumSquares).toBaseIO
  return n > 0 &&
    (match r with
      | .unsat op cert => Covering.checkRefutationWith op 2 sumSquares.kernelBody cert
      | _ => false) &&
    (match m with
      | .sat cert => checkModel 2 twoCircles.kernelBody cert
      | _ => false) &&
    (match e with
      | .error e => e == stopError
      | _ => false)

/-! `solveEIO` refutes `s₆(x) = 0 ∧ x > 8`, where `s₆ = (x - 1)(x - 2)⋯(x - 6) - 1` is
irreducible: each irrational refutation point is a single root `γ` of `s₆`, and its exported
sample is read off in `ℚ(γ)` (`trivialEntries?`) without a power table of degree-36
resultants. -/

/-- `(x - 1)(x - 2)⋯(x - d) - 1` in one variable. -/
private def schur (d : Nat) : RealFormula.Poly 1 :=
  (List.range d).foldl (fun acc (i : Nat) => acc * (MvPoly.X 0 - MvPoly.C (Int.ofNat i + 1))) 1 - 1
/-- `schur d = 0 ∧ x > d + 2`, unsatisfiable. -/
private def schurAbove (d : Nat) : QF 1 :=
  .and (.atom ⟨schur d, .eq⟩) (.atom ⟨MvPoly.X 0 - MvPoly.C (Int.ofNat d + 2), .gt⟩)

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let r ← solveEIO (ε := IO.Error) (pure ()) (schurAbove 6)
  return match r with
    | .unsat op cert => Covering.checkRefutationWith op 1 (schurAbove 6).kernelBody cert
    | _ => false

/-! `exportSampleM` ticks, for an irrational sample, before the presentation's coordinate
recovery and primitive-element search (not when the coordinates are read off), before each
isolation refinement and before each coordinate; a rational sample does not tick. A tick that
throws at its `j`-th call stops the export, for every `j` up to the number of ticks. -/

/-- A tick counting its calls and throwing at the `j`-th (never for `j = 0`). -/
private def throwTick (j : Nat) : StateT Nat (Except String) Unit := do
  modify (· + 1)
  if (← get) == j then throw stopError
/-- The number of ticks a run of `x` makes with `throwTick 0`, if it succeeds. -/
private def ticksOf {α : Type} (x : StateT Nat (Except String) α) : Option Nat :=
  match x.run 0 with
  | .ok (_, n) => some n
  | .error _ => none
/-- Whether `x` stops with `stopError` for a tick throwing at each call `1, …, n`. -/
private def stopsEach {α : Type} (x : Nat → StateT Nat (Except String) α) (n : Nat) : Bool :=
  (List.range n).all fun j => match (x (j + 1)).run 0 with
    | .error e => e == stopError
    | .ok _ => false
/-- `exportSampleM` with `throwTick j`, as a state computation. -/
private def exportRun (s : Array RAN) (j : Nat) : StateT Nat (Except String) Unit := do
  match ← (exportSampleM (throwTick j) s).run with
  | .ok _ => pure ()
  | .error e => throw s!"export failed: {e}"
#guard ticksOf (exportRun #[half, RealAlgebraicNumber.ofRat (-3)] 0) == some 0
/-- The least fuel with which `isolate` succeeds at the generator of `s`'s presentation: the
number of isolation refinements, independent of any tick. -/
private def refinements (s : Array RAN) : Option Nat := do
  let g := (presentation (s.map RealAlgebraicNumber.toAlgebraic)).generator
  let γ ← RealAlgebraicNumber.ofAlgebraic? g
  (List.range 13).find? fun k => (isolate g.p γ k 8).isSome
-- `(√2, 1/2)`: read off, so one tick per isolation refinement and one per coordinate.
#guard match refinements #[sqrt2, half], ticksOf (exportRun #[sqrt2, half] 0) with
  | some k, some n => 0 < k && n == k + 2 && stopsEach (exportRun #[sqrt2, half]) n
  | _, _ => false
-- `(√2, √3)`: `√3 ∉ ℚ(√2)`, so the presentation ticks through the recovery in `ℚ(√2)` and the
-- primitive-element search, then the export ticks once per refinement and per coordinate.
#guard match
    ticksOf (presentationWithinM (throwTick 0) 64 #[sqrt2.toAlgebraic, sqrt3.toAlgebraic]).run,
    refinements #[sqrt2, sqrt3], ticksOf (exportRun #[sqrt2, sqrt3] 0) with
  | some p, some k, some n =>
    2 < p && 0 < k && n == p + k + 2 && stopsEach (exportRun #[sqrt2, sqrt3]) n
  | _, _, _ => false

/-! `modelCertM` ticks through the sample export and before each atom's sign witness, and
`checkModelM` before the sample check and before each atom's sign check. A certificate that
fails the arity check is rejected before any tick. -/

/-- `modelCertM` for `φ` at `s` with `throwTick j`. -/
private def certRun (φ : QF 2) (s : Array RAN) (j : Nat) :
    StateT Nat (Except String) ModelCert := do
  match ← modelCertM (throwTick j) φ.kernelBody s with
  | .ok cert => pure cert
  | .error e => throw s!"export failed: {e}"
/-- The result and tick count of a run of `x`, if it succeeds. -/
private def outcome {α : Type} (x : StateT Nat (Except String) α) : Option (α × Nat) :=
  match x.run 0 with
  | .ok r => some r
  | .error _ => none
/-- `checkModelM` for `φ` at arity `n` with `throwTick j`. -/
private def checkRun (φ : QF 2) (n : Nat) (cert : ModelCert) (j : Nat) :
    StateT Nat (Except String) Bool :=
  checkModelM (throwTick j) n φ.kernelBody cert

/-- Whether `modelCertM` for `φ` at `s` ticks `exportTicks + atoms` times and stops at each
tick, and its certificate passes `checkModelM` after `1 + atoms` ticks, stopping at each, and
is rejected at arity three before any tick. -/
private def ticksAgree (φ : QF 2) (s : Array RAN) (exportTicks atoms : Nat) : Bool :=
  match outcome (certRun φ s 0) with
  | some (cert, n) =>
    n == exportTicks + atoms && stopsEach (certRun φ s) n &&
      outcome (checkRun φ 2 cert 0) == some (true, 1 + atoms) &&
      stopsEach (checkRun φ 2 cert) (1 + atoms) &&
      outcome (checkRun φ 3 cert 0) == some (false, 0)
  | none => false

-- `rootHalf` at `(√2, 1/2)`: the export's ticks and one per each of its three atoms. A rational
-- sample exports with no tick: `2x = 1 ∧ y + 3 = 0` at `(1/2, -3)`, two atoms.
#guard let s := #[sqrt2, half]
  match ticksOf (exportRun s 0) with
  | some e => ticksAgree rootHalf s e 3
  | none => false
#guard ticksAgree halfMinusThreeEqs halfMinusThree 0 2

/-! Laplace work estimate: minors reached through nonzero entries and monomial products. -/

/-- A `n × n` matrix of term counts from its rows. -/
private def counts (rows : List (List Nat)) : Array (Array Nat) := (rows.map List.toArray).toArray

-- A full `3 × 3` matrix reaches `1 + 3 + 6 + 6` column sets; its expansion has `3!` products.
#guard let w := LaplaceWork.ofCounts "" 3 (counts [[1, 1, 1], [1, 1, 1], [1, 1, 1]])
  w.nodes == 16 && w.products == 6 && w.dets == 1 && w.size == 3
-- A full `4 × 4` matrix: `1 + 4 + 12 + 24 + 24` sets and `4!` products.
#guard let w := LaplaceWork.ofCounts "" 4 (counts (List.replicate 4 [1, 1, 1, 1]))
  w.nodes == 65 && w.products == 24
-- The minor of a zero entry is not expanded.
#guard let w := LaplaceWork.ofCounts "" 3 (counts [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
  w.nodes == 4 && w.products == 1
#guard (LaplaceWork.ofCounts "" 2 (counts [[0, 0], [0, 0]])).nodes == 1
-- Products are weighted by term counts: `2 · 3 + 1 · 1`.
#guard (LaplaceWork.ofCounts "" 2 (counts [[2, 1], [1, 3]])).products == 7
-- Cost weighs each node by the size plus the cube of the mean term count, rounded up:
-- `16 · (3 + 1)`, and `5 · (2 + ⌈(7 / 4)³⌉)`.
#guard (LaplaceWork.ofCounts "" 3 (counts (List.replicate 3 [1, 1, 1]))).cost == 64
#guard (LaplaceWork.ofCounts "" 2 (counts [[2, 1], [1, 3]])).cost == 40
-- A full `4 × 4` matrix is not reported; a saturated matrix is.
#guard (LaplaceWork.report?
  (LaplaceWork.ofCounts "" 4 (counts (List.replicate 4 [1, 1, 1, 1])))).isNone
-- Sums keep the determinant with the most nodes.
#guard let w := LaplaceWork.ofCounts "a" 3 (counts (List.replicate 3 [1, 1, 1])) +
    LaplaceWork.ofCounts "b" 4 (counts (List.replicate 4 [1, 1, 1, 1]))
  w.nodes == 81 && w.site == "b" && w.size == 4 && w.maxNodes == 65 && w.dets == 2
-- A dense `20 × 20` matrix saturates instead of visiting its `2 ^ 20` column sets.
#guard let w := LaplaceWork.ofCounts "" 20 (counts (List.replicate 20 (List.replicate 20 1)))
  w.saturated && w.nodes == LaplaceWork.stateCap &&
    (LaplaceWork.report? w).isSome
-- A sum stops once past `budget`, and marks the result as a lower bound: at `budget` it goes on.
#guard let w : LaplaceWork.Work := { cost := LaplaceWork.budget }
  let t := LaplaceWork.sum (List.replicate 5 ()) fun _ => w
  t.cost == 2 * LaplaceWork.budget && t.saturated
#guard let w : LaplaceWork.Work := { cost := LaplaceWork.budget }
  !(LaplaceWork.sum [()] fun _ => w).saturated
-- A Laplace resultant left by a missing chain certificate is counted; a linear input is not.
#guard (LaplaceWork.resultant "" 0 none [[([], 1)], [([], 2)], [([], 1)]]
    [[([], 3)], [([], 1)], [([], 5)]]).dets == 1
#guard (LaplaceWork.resultant "" 0 none [[([], 1)], [([], 2)], [([], 1)]]
    [[([], 3)], [([], 1)]]).nodes == 0
