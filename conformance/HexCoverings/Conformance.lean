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
`scripts/oracle/coverings_z3.py` and `scripts/oracle/coverings_cvc5.py`, and python-flint 0.9.0
univariate residues and their signs at the model sample through
`scripts/oracle/coverings_flint.py` (CI).
Mode: always (core); `if_available` (CI), with Z3 and python-flint required under
`HEX_REQUIRE_ORACLES=1` and cvc5 `if_available` even then.
Covered operations:
- Recursive views: `Poly.level`, `coeffsIn`, `reductaIn`, `derivIn`, `normalize`, `factors`.
- Projection: `Poly.detSquare`, `Poly.psc`, `collinsRaw`, `project` (reusing `HexResultant.Collins`).
- Resultant certificates: `Chain.produce`, `Chain.check`, `Chain.Kron.check`, `Chain.certify`,
  `Chain.resultant`, `Chain.linearRes`.
- Lifting: `specialize`, `rootsOver`, `nullified`, `ratBetween`, `simplestBetween`.
- Search: `search`, `holdsAt`, the covering tree and its cell data, and the tick of `searchWithStatsM`.
- Models: `exportSample`, `signWitness`, `modelCert`, `checkModel`, `solve`.
- Refutations: `solve` certifies with `Covering.checkRefutationWith`; `Cert.refutation` and
  `Cert.checkRefutation`, with mutations.
Covered properties:
- `psc 0` agrees with `HexResultant` resultants after specialization to integers.
- Produced chain certificates are accepted, in packed monomials and at an integer point, and
  return the Laplace `psc 0`; narrowed points reject; `Chain.resultant`
  returns it with or without a certificate, in either argument order; with a linear input it
  is the substitution, with no certificate.
- Projection contains the leading coefficient, discriminant and resultant factors.
- Every `sat` model satisfies the formula exactly; committed verdicts are fixed.
- Rational sample points lie strictly inside their gaps.
- Every `unsat` covering's top-level cells cover the real line.
- Exported model certificates check; mutated signs, scales, coordinates,
  denominators, intervals, formulas and arities reject, and so does a
  well-formed sample of the wrong conjugate.
Covered edge cases:
- Constant formulas, nullified specializations, repeated roots (`(x - y)²`),
  algebraic samples of degree four, equal pairs and three-variable instances.
-/

open Hex Hex.RealFormula Hex.Coverings

private def x : RealFormula.Poly 2 := MvPoly.X 0
private def y : RealFormula.Poly 2 := MvPoly.X 1
private def c (k : Int) : RealFormula.Poly 2 := MvPoly.C k

private def verdict {n : Nat} : SearchOutcome n → String
  | .sat _ => "sat" | .unsat _ => "unsat" | .unknown _ => "unknown"

/-! # Recursive views -/

#guard Poly.level (c 3) == 0 && Poly.level x == 1 && Poly.level (x * y) == 2
#guard Poly.level (y * y - 1) == 2
#guard (Poly.coeffsIn 1 (x * y * y + c 2 * y - x)).toList == [-x, c 2, x]
#guard Poly.reductaIn 1 (x * y * y + c 2 * y - x) == [x * y * y + c 2 * y - x, c 2 * y - x, -x]
#guard Poly.reductaIn 1 (0 : RealFormula.Poly 2) == []
#guard (Poly.coeffsIn 0 (x * y * y + c 2 * y - x)).toList == [c 2 * y, y * y - c 1]
#guard (Poly.coeffsIn 1 (x * x - c 1)).toList == [x * x - c 1]
#guard Poly.derivIn 1 (x * y * y + c 2 * y - x) == c 2 * x * y + c 2
#guard Poly.derivIn 0 (x * y * y + c 2 * y - x) == y * y - c 1
#guard Poly.derivIn 1 (x * x - c 1) == 0
#guard Poly.normalize (c (-6) * x * y + c 4) == c 3 * x * y - c 2
#guard Poly.factors ((x - y) * (x - y) * c 5) == [x - y] ||
  Poly.factors ((x - y) * (x - y) * c 5) == [y - x]
#guard Poly.factors (c 7) == []

/-! # Projection -/

-- `psc₀` of two univariate polynomials is their resultant (up to sign).
#guard
  let f : RealFormula.Poly 2 := y * y - c 2
  let g : RealFormula.Poly 2 := y * y * y - y + c 1
  let r := (Poly.psc (Poly.toDense 1 f) (Poly.toDense 1 g) 2 3 0)
  let rf : DensePoly Int := DensePoly.ofList [-2, 0, 1]
  let rg : DensePoly Int := DensePoly.ofList [1, -1, 0, 1]
  let res := DensePoly.resultant rf rg
  r == c res || r == c (-res)

-- A determinant needing a pivot swap, a polynomial determinant, and the empty one.
#guard Poly.detSquare (n := 2) (size := 2) (fun i j => if i = j then 0 else c 1) == c (-1)
#guard Poly.detSquare (size := 2) (fun i j => #[#[x, y], #[c 1, c 1]][i]![j]!) == x - y
#guard Poly.detSquare (n := 2) (size := 0) (fun _ _ => 0) == 1

-- Chain certificates return the Laplace resultant, over one base variable.
private def chainAgrees (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  match Chain.check 1 (Chain.coeffLists v) (Chain.coeffLists w) (Chain.produce v w) with
  | some r =>
    MvPoly.Kernel.beq r (MvPoly.Kernel.toList (Poly.psc v w v.natDegree w.natDegree 0))
  | none => false

private def chainRejects (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  (Chain.check 1 (Chain.coeffLists v) (Chain.coeffLists w) (Chain.produce v w)).isNone

private def b : RealFormula.Poly 1 := MvPoly.X 0

#guard chainAgrees (DensePoly.ofList [b, 0, 1]) (DensePoly.ofList [-1, b, 1])
#guard chainAgrees (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [-1, b, 1])
#guard chainAgrees (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [b, 0, 1])
#guard chainAgrees (DensePoly.ofList [1, 2, 3, 4, 5]) (DensePoly.ofList [b, -1])
#guard chainAgrees (DensePoly.ofList [b, 1, b, 1]) (DensePoly.ofList [1, b, 1])
#guard chainAgrees (DensePoly.ofList [1, b + 1, b + 1, 1]) (DensePoly.ofList [1, b, 1])
-- Outside the packing bounds the certificate is rejected, not mis-checked: `Res(X³, y^32768 X + 1)`
-- is `1`, but its first scale `y^65536` does not fit.
#guard chainRejects (DensePoly.ofList [0, 0, 0, 1]) (DensePoly.ofList [1, b ^ 32768])
-- A constant second argument is outside the checker's domain.
#guard chainRejects (DensePoly.ofList [b, 1]) (DensePoly.ofList [b])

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
    MvPoly.Kernel.beq r (MvPoly.Kernel.toList (Poly.psc v w v.natDegree w.natDegree 0))
  | none => false

#guard kronAgrees (DensePoly.ofList [b, 0, 1]) (DensePoly.ofList [-1, b, 1])
#guard kronAgrees (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [-1, b, 1])
#guard kronAgrees (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [b, 0, 1])
#guard kronAgrees (DensePoly.ofList [1, 2, 3, 4, 5]) (DensePoly.ofList [b, -1])
#guard kronAgrees (DensePoly.ofList [b, 1, b, 1]) (DensePoly.ofList [1, b, 1])
#guard kronAgrees (DensePoly.ofList [1, b + 1, b + 1, 1]) (DensePoly.ofList [1, b, 1])
-- Degrees beyond the packing bounds only widen the point.
#guard kronAgrees (DensePoly.ofList [0, 0, 0, 1]) (DensePoly.ofList [1, b ^ 32768])
#guard (kronAt (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [-1, b, 1])
  fun pt => { pt with W := 2 }).isNone
#guard (kronAt (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [-1, b, 1])
  fun pt => { pt with vars := pt.vars.map fun vb => (vb.1, 2) }).isNone
#guard (kronAt (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [-1, b, 1])
  fun pt => { pt with vars := [] }).isNone
#guard (kronAt (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [-1, b, 1])
  fun pt => { pt with vars := pt.vars ++ pt.vars }).isNone
#guard (kronAt (DensePoly.ofList [b, 1]) (DensePoly.ofList [b])).isNone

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
    MvPoly.Kernel.beq (resL (Chain.certify w (DensePoly.ofList [b, 0, 1])).1 v w) r

/-- The witness of `certify` with its first scale replaced, which `check` rejects although the
inputs match. -/
private def corrupt (v w : DensePoly (RealFormula.Poly 1)) : Option Chain.Witness :=
  (Chain.certify v w).1.map fun c => { c with cert := { c.cert with h₂ := [([0], 2)] } }

-- `certify` checks small pairs at a point; the same certificate is accepted in packed monomials.
#guard match (Chain.certify (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b, 0, 1])).1 with
  | some c => c.point.isSome &&
      (checkL c (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b, 0, 1])).isSome &&
      (checkL { c with point := none } (DensePoly.ofList [-1, b, 1])
        (DensePoly.ofList [b, 0, 1])).isSome
  | none => false
#guard match corrupt (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b, 0, 1]) with
  | some c =>
    (checkL c (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b, 0, 1])).isNone &&
      MvPoly.Kernel.beq
        (resL (some c) (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b, 0, 1]))
        (Chain.laplace (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b, 0, 1]))
  | none => false
#guard resultantAgrees (DensePoly.ofList [b * b - 1, 0, b, 1])
  (DensePoly.ofList [1, 2, b, 5, 0, 1])
#guard resultantAgrees (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b * b - 1, 0, b, 1])
#guard resultantAgrees (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [b, 0, 1])

-- With a linear input the resultant is the substitution (`linearRes`), with no certificate,
-- whatever witness is supplied: `g = x` (the constant coefficient up to sign), a nontrivial
-- `a·x + b`, both orders (the sign `(-1)^(deg g)` when `f` is linear), and both linear.
private def linearAgrees (v w : DensePoly (RealFormula.Poly 1)) : Bool :=
  let r := Chain.laplace v w
  let other := (Chain.certify (DensePoly.ofList [-1, b, 1]) (DensePoly.ofList [b, 0, 1])).1
  (linearL v w).isSome && (Chain.certify v w).1.isNone && other.isSome &&
    MvPoly.Kernel.beq (Chain.certify v w).2 r &&
    MvPoly.Kernel.beq (resL none v w) r &&
    MvPoly.Kernel.beq (resL other v w) r

#guard linearAgrees (DensePoly.ofList [b * b - 1, 0, b, 1]) (DensePoly.ofList [0, 1])
#guard linearAgrees (DensePoly.ofList [0, 1]) (DensePoly.ofList [b * b - 1, 0, b, 1])
#guard linearAgrees (DensePoly.ofList [1, 2, b, 5]) (DensePoly.ofList [b + 2, b * b - 3])
#guard linearAgrees (DensePoly.ofList [b + 2, b * b - 3]) (DensePoly.ofList [1, 2, b, 5])
#guard linearAgrees (DensePoly.ofList [b + 2, b * b - 3]) (DensePoly.ofList [b, 0, 1])
#guard linearAgrees (DensePoly.ofList [b, -1]) (DensePoly.ofList [2, b + 1])
#guard linearAgrees (DensePoly.ofList [-(b * b), 0, 1]) (DensePoly.ofList [-b, 1])
#guard (resL none (DensePoly.ofList [-(b * b), 0, 1]) (DensePoly.ofList [-b, 1])).isEmpty
-- The kernel reduces the substitution: `Res(x³ + 2, 2b·x + 1) = 1 - 16b³`, on coefficient lists
-- and from the dense inputs.
example : (Chain.subst 1 [([1], 2)] [([0], 1)] [[([0], 2)], [], [], [([0], 1)]]).1 =
    [([3], -16), ([0], 1)] := by decide +kernel
example : resL none (DensePoly.ofList [2, 0, 0, 1]) (DensePoly.ofList [1, 2 * b]) =
    [([3], -16), ([0], 1)] := by decide +kernel
#guard MvPoly.Kernel.beq
  (Chain.laplace (DensePoly.ofList [2, 0, 0, 1]) (DensePoly.ofList [1, 2 * b]))
    [([3], -16), ([0], 1)]
-- A constant input is left to the Laplace determinant.
#guard (linearL (DensePoly.ofList [b]) (DensePoly.ofList [0, 1])).isNone
#guard (linearL (DensePoly.ofList [0, 1]) (DensePoly.ofList [b])).isNone

-- The projection of the unit circle contains `x² - 1` (discriminant factors).
#guard
  let p := project 1 [x * x + y * y - c 1]
  p.contains (x - c 1) && p.contains (x + c 1)

-- Resultant of two circles: the common `x = 1/2` appears.
#guard (project 1 [x * x + y * y - c 1, (x - c 1) * (x - c 1) + y * y - c 1]).contains
  (c 2 * x - c 1)

-- `(x - y)²` projects to constants only (its coefficients `1, -2x, x²`).
#guard project 1 [(x - y) * (x - y)] == [x]

-- The raw Collins projection, before factoring: for `y² - x` it contains `x`
-- (the trailing coefficient `-x` and the discriminant both normalize to it), and
-- with `y - 1` the resultant, normalized to `x - 1`; a family with constant
-- coefficients and discriminant projects to nothing.
#guard (collinsRaw 1 [y * y - x]).contains x
#guard (collinsRaw 1 [y * y - x, y - c 1]).contains x &&
  (collinsRaw 1 [y * y - x, y - c 1]).contains (x - c 1)
#guard collinsRaw 1 [y * y - c 2] == []

/-! # Lifting -/

#guard (rootsOver #[RealAlgebraicNumber.ofRat (1 / 2)] (x * x + y * y - c 1)).size == 2
#guard (rootsOver #[RealAlgebraicNumber.ofRat 2] (x * x + y * y - c 1)).size == 0
#guard nullified #[0] (x * y) && !nullified #[1] (x * y)
#guard (rootsOver #[0] (x * y)).size == 0
#guard simplestBetween (some (1 / 3)) (some (1 / 2)) == 2 / 5
#guard simplestBetween (some (-5 / 2)) (some (-2)) == -7 / 3
#guard simplestBetween none (some (-7 / 2)) == -4
#guard simplestBetween (some 0) none == 1
#guard
  let r := ZPoly.realAlgebraicRoots (DensePoly.ofList [-2, 0, 1])
  let m := ratBetween (some r[0]!) (some r[1]!)
  m == 0 && r[0]! < m && m < r[1]!
#guard
  let r := ZPoly.realAlgebraicRoots (DensePoly.ofList [-2, 0, 1])
  let m := ratBetween (some r[1]!) none
  r[1]! < m

/-! # Search -/

-- Committed verdicts for the named corpus; every model satisfies its formula
-- exactly and every top-level covering covers the line.
#guard
  let checks := Corpus.named.map fun case =>
    let r := search case.formula
    let ok := match r with
      | .sat m => m.size == case.arity && holdsAt m case.formula
      | .unsat cover => case.arity == 0 || (uncovered (cover.map (·.info.cell))).isNone
      | .unknown _ => false
    (case.name, verdict r, ok)
  checks.all (·.2.2) && checks.map (fun t => (t.1, t.2.1)) == [
    ("square-negative", "unsat"), ("sum-squares-negative", "unsat"),
    ("hyperbola-quadrant", "unsat"), ("nlsat-example5", "sat"),
    ("circle-parabola", "unsat"), ("circle-parabola-model", "sat"),
    ("two-circles", "unsat"), ("two-circles-model", "sat"),
    ("kahan-specialization", "unsat"), ("kahan-specialization-model", "sat"),
    ("tower4", "unsat"), ("tower4-model", "sat"), ("tower8", "unsat"),
    ("disjunction", "sat"), ("negated-implication", "unsat"),
    ("sphere-section", "sat"), ("sphere-product", "unsat"),
    ("constant-false", "unsat"), ("constant-true", "sat"),
    ("lower-factor", "sat"), ("narrow-gap", "sat")]

-- The forced `(x - y)² < 0` covering splits the base and covers each fibre.
#guard match search (.atom ⟨(x - y) * (x - y), .lt⟩ : QF 2) with
  | .unsat cover => cover.length ≥ 1 && Tree.size cover ≥ 3
  | _ => false

-- A covering completed by the last sample a level allows is a refutation:
-- one conflict sample covers the line for `false ∨ false`.
#guard match search (.or .ff .ff : QF 1) { samplesPerLevel := 1 } with
  | .unsat _ => true
  | _ => false

-- The search runs its tick on every level and sample: a counting tick sees the
-- covering of the forced `(x - y)² < 0` one call at a time, and a throwing tick
-- stops the search at its first call.
private def ticks : Nat :=
  ((searchWithStatsM (m := StateM Nat) (modify (· + 1))
    (.atom ⟨(x - y) * (x - y), .lt⟩ : QF 2)).run 0).2

#guard ticks ≥ 3

#guard match searchWithStatsM (m := Except String) (throw "stop")
    (.atom ⟨(x - y) * (x - y), .lt⟩ : QF 2) with
  | .error "stop" => true
  | _ => false

/-! # Model certificates -/

private def twoCircles : QF 2 :=
  .and (.atom ⟨x * x + y * y - c 1, .eq⟩)
    (.and (.atom ⟨(x - c 1) * (x - c 1) + y * y - c 1, .eq⟩) (.atom ⟨y, .gt⟩))

private def twoCirclesCert : Option ModelCert := match solve twoCircles with
  | .sat cert => some cert
  | _ => none

-- The exported model `(1/2, √3/2)` checks: a degree-two sample with a rational
-- first coordinate and a sign witness per atom.
#guard match twoCirclesCert with
  | some cert => checkModel 2 twoCircles.kernelBody cert &&
      cert.sample.m.natDegree == 2 && cert.signs.map (·.sign) == [0, 0, 1]
  | none => false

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
    !checkModel 2 φ flip && !checkModel 2 φ drop && !checkModel 2 φ negScale &&
      !checkModel 2 φ coord && !checkModel 2 φ wide && !checkModel 2 φ zeroDen &&
      !checkModel 2 (QF.not twoCircles).kernelBody cert && !checkModel 3 φ cert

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

private def sumSquares : QF 2 := .atom ⟨x * x + y * y, .lt⟩

/-- The refutation of `sumSquares` in the `Cert` format, which checks the
Collins projection of each whole family. -/
private def sumSquaresCert : Option Cert.RefutationCert := match search sumSquares with
  | .unsat c => Cert.refutation sumSquares c
  | _ => none

-- `solve` exports and self-checks refutations; the circle–parabola system
-- needs algebraic boundary points.
#guard sumSquaresCert.isSome
#guard match solve sumSquares with
  | .unsat _ _ => true | _ => false
#guard match solve (.and (.atom ⟨x * x + y * y - c 1, .eq⟩)
    (.and (.atom ⟨y - x * x, .eq⟩) (.and (.atom ⟨x, .gt⟩) (.atom ⟨y - x, .ge⟩))) : QF 2) with
  | .unsat _ _ => true | _ => false

-- The covering characterization refutes and certifies.
#guard match search sumSquares { characterization := .covering } with
  | .unsat _ => true | _ => false
#guard match solve sumSquares { characterization := .covering } with
  | .unsat _ _ => true | _ => false
-- Several boundary polynomials and chain points: the circle–parabola system.
#guard match search (.and (.atom ⟨x * x + y * y - c 1, .eq⟩)
    (.and (.atom ⟨y - x * x, .eq⟩) (.and (.atom ⟨x, .gt⟩) (.atom ⟨y - x, .ge⟩))) : QF 2)
    { characterization := .covering } with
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
#guard match solve (.and (.atom ⟨c 2 * x * x - c 1, .eq⟩)
    (.atom ⟨(y + x * x) * (y + x * x), .lt⟩) : QF 2) with
  | .unsat _ _ => true | _ => false
#guard match solve (.atom ⟨0, .gt⟩ : QF 1) with | .unsat _ _ => true | _ => false
#guard match solve (.ff : QF 0) with | .unsat _ _ => true | _ => false
#guard match solve (.not (.atom ⟨MvPoly.C 1, .gt⟩) : QF 0) with | .unsat _ _ => true | _ => false
