/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCAD
import HexCAD.Cert
import HexCAD.Corpus

/-!
Oracle: none (core); pinned Z3 4.15.4.0 through `scripts/oracle/cad_z3.py`
(CI), which checks every committed answer against a hand-derived reference
answer in quantifier-free real arithmetic.
Mode: always (core); `if_available` (CI), required under `HEX_REQUIRE_ORACLES=1`.
Covered operations:
- Projection: `Projection.build` (through `buildFromM`), plain and augmented, Collins,
  McCallum and Lazard, with its factor levels; the raw operators `mcCallumRaw` and
  `lazardRaw`; the squarefree-basis resultants `Projection.discResM` and
  `Projection.resultantsM`; the primitivity certificate `Projection.primCertM`;
  `lazardExps` and `lazardEval`.
- Lifting and folds: `rootsOver` over irrational prefixes, `stackRoots`, `cellSample`,
  `stackOf`, `decompose` (through `liftStack`), `Decomposition.samples` and the per-level
  counts `Decomposition.stats`.
- Solution formulas: `solution`, `Term.admits`.
- Entry points: `qe`, `truthValue`, `qeRun`, `qeCore`, in partial and full mode, with the
  run's projection guard `Options.projectionSize`.
- Certificates: `Cert.certify`, `Cert.checkQE`, the native pre-check `Cert.checkQEM`,
  `Cert.proveM`, and Lazard certificates through
  `Cert.exportCert`; `Cert.lzProjection`, `Cert.mcProjection`, `Cert.resCerts`,
  `Cert.split`, `Cert.bucket`, `Cert.splitIn`, `Cert.deriv`, `Cert.members`;
  `Cert.Cover.canonical`; the Laplace-work estimate `Cert.LaplaceWork.qe`; the export
  refinement budget `exportFuel`.
Covered properties:
- A recomputed projection member past the export budget's `projectionSize` fails
  `Cert.exportCertM` with the projection-coefficients decline, and one at the limit
  exports, under Collins', McCallum's and Lazard's operators.
- Cell counts, total and per level, of the full decompositions of the circle, a line,
  `x z - y` and the empty family, derived by hand from their stacks.
- Roots of a stack are sorted and distinct, including roots closer than `1/1000`, and each
  factor's root indices name its roots; Lazard evaluation divides out the vanishing power of
  each coordinate.
- Brown's construction on hand-traced rows with a redundant factor, a covered conjunction
  and signatures absent from the rows.
- Stack boundaries over irrational prefixes agree with root isolation over
  the specialized algebraic coefficients.
- Sector samples lie strictly between consecutive roots.
- Each committed one-variable elimination agrees with its hand-derived answer at rational
  points on both sides of every boundary and at every rational boundary; the irrational
  boundaries of circle–parabola, where its answer holds, are checked at their exact
  algebraic points, in partial and full mode and, negated, for the negation.
- On every one-variable elimination and sentence, the answer of `¬φ` is the negation of
  the answer of `φ`.
- The run's projection guard declines a raw projection member past
  `Options.projectionSize` and admits one at the limit.
- Export attaches resultant witnesses at `Kron.pointFor`'s points (`Cover.canonical`);
  `Kron.check` also accepts wider points.
- The Laplace-work estimate counts a recurring projection once and expands a McCallum
  resultant only without an accepted chain certificate.
- Export with `exportFuel = 0` declines certificates whose samples need refinement
  (`sqrtExists`, `boundedAbove`); these two export with `exportFuel = 1`, and a sentence with
  no sample to refine exports at `0`.
- Partial and full mode return equivalent answers, and so do Collins' and
  McCallum's operators, with fallback to Collins on a nullified factor, and
  Lazard's, which lifts over nullified factors by Lazard evaluation.
- A solution formula is refused when a true and a false cell share a
  signature, and otherwise holds exactly at the true cells.
- The native pre-check agrees with `checkQE` on accepted and refused certificates.
- `proveM` reports a wrong answer only once a certificate of the run's own answer checks;
  when that certificate fails to export, the export failure is the outcome. A certified
  outcome's statement is the input with the stated answer, and its certificate checks; so is
  every certificate `certify` returns, with the run's answer.
- Lazard certificates check (`checkQE`) with their nullification evidence,
  which is needed and checked, and `certify` keeps Lazard's operator.
Covered edge cases:
- An empty family, a nullified polynomial (`x z - y` over `x = y = 0`), sentences
  with no free coordinate, `ℝ⁰`, a quantifier-free input, constant matrices,
  a quantifier prefix of the wrong length, the augmented projection and the augmented
  retry of a Lazard run that is not projection-definable.
Degrees stay at five or below: a cylindrical decomposition is doubly exponential in the
number of variables, and the bench caps in `reports/hexcad-performance.md` mark where a
run leaves the conformance time budget.
-/

open Hex Hex.RealFormula Hex.CAD Hex.CAD.Corpus

private def truth (r : Except String Bool) : Option Bool :=
  match r with | .ok b => some b | .error _ => none

private def ok {n : Nat} (r : Except String (Result n)) : Option (QF n) :=
  match r with | .ok r => some r.formula | .error _ => none

/-! # Projection -/

-- `x³ - 2 x = x (x² - 2)` has two factors.
#guard (Projection.build ([X 0 * X 0 * X 0 - K 2 * X 0] : List (RealFormula.Poly 1))).toOption.map (·.sizes)
  == some [2]
-- Augmenting the irreducible `x³ - 3 x + 1` adds the factors `x - 1`, `x + 1`
-- of its derivative and the second derivative's `x`.
#guard (Projection.build ([X 0 * X 0 * X 0 - K 3 * X 0 + K 1] : List (RealFormula.Poly 1))
  (augment := 1)).toOption.map (·.sizes) == some [4]
#guard (Projection.build ([] : List (RealFormula.Poly 2))).toOption.map (·.sizes) == some [0, 0]
-- McCallum's operator drops Collins' higher subresultant coefficients: for
-- `y³ + x y² + y + 1` it keeps the discriminant's factors only, and for two
-- quadratics in `y` it drops the factors of `psc₁` of the pair.
#guard (Projection.build ([X 1 * X 1 * X 1 + X 0 * X 1 * X 1 + X 1 + K 1] :
  List (RealFormula.Poly 2))).toOption.map (·.sizes) == some [5, 1]
#guard (Projection.build ([X 1 * X 1 * X 1 + X 0 * X 1 * X 1 + X 1 + K 1] :
  List (RealFormula.Poly 2)) (op := .mcCallum)).toOption.map (·.sizes) == some [2, 1]
#guard (Projection.build ([X 1 * X 1 + X 0 * X 1 + K 1, X 1 * X 1 + X 1 + X 0] :
  List (RealFormula.Poly 2))).toOption.map (·.sizes) == some [7, 2]
#guard (Projection.build ([X 1 * X 1 + X 0 * X 1 + K 1, X 1 * X 1 + X 1 + X 0] :
  List (RealFormula.Poly 2)) (op := .mcCallum)).toOption.map (·.sizes) == some [5, 2]
-- McCallum's operator needs a squarefree basis. Coarse factors from the
-- bounded factorizer sharing a factor, or with a repeated one, are refused.
#guard (Projection.mcCallumRaw 1 ([(X 1 - K 1) * (X 1 - X 0), (X 1 - K 1) * (X 1 + X 0)] :
  List (RealFormula.Poly 2))).isNone
#guard (Projection.mcCallumRaw 1 ([(X 1 - X 0) * (X 1 - X 0)] : List (RealFormula.Poly 2))).isNone
#guard (Projection.mcCallumRaw 1 ([X 1 - X 0, X 1 + X 0] : List (RealFormula.Poly 2))).isSome
-- McCallum's raw projection of `y² - x`, before factoring: the derivative resultant `-4 x` and
-- every coefficient in `y`, whose nonzero ones are `1` and `-x`; the empty family has none.
#guard match Projection.mcCallumRaw 1 ([X 1 * X 1 - X 0] : List (RealFormula.Poly 2)) with
  | some qs => (qs.filter (· != 0)).length == 3 && qs.contains (-(K 4 * X 0)) &&
      qs.contains (K 1) && qs.contains (-(X 0))
  | none => false
#guard Projection.mcCallumRaw 1 ([] : List (RealFormula.Poly 2)) == some []
-- Lazard's operator keeps only leading and trailing coefficients.
#guard (Projection.build ([X 1 * X 1 * X 1 + X 0 * X 1 * X 1 + X 1 + K 1] :
  List (RealFormula.Poly 2)) (op := .lazard)).toOption.map (·.sizes) == some [1, 1]
#guard (Projection.build ([(X 0 * X 0 - K 1) * X 1 * X 1 + X 0 * X 1 + (X 0 - K 2)] :
  List (RealFormula.Poly 2)) (op := .lazard)).toOption.map (·.sizes) == some [4, 1]
-- Lazard's raw projection of `y² - x`, before factoring: the derivative resultant
-- `Res(y² - x, 2 y)`, `-4 x`, and the leading and trailing coefficients `1` and `-x` (the middle
-- coefficient is zero).
-- The empty family has none.
#guard match Projection.lazardRaw 1 ([X 1 * X 1 - X 0] : List (RealFormula.Poly 2)) with
  | some qs => qs.length == 3 && qs.contains (-(K 4 * X 0)) && qs.contains (K 1) &&
      qs.contains (-(X 0))
  | none => false
#guard Projection.lazardRaw 1 ([] : List (RealFormula.Poly 2)) == some []
#guard (Projection.lazardRaw 1 ([(X 1 - X 0) * (X 1 - X 0)] : List (RealFormula.Poly 2))).isNone
-- A coarse factor with content `x + 1` in the main variable is refused too.
#guard (Projection.lazardRaw 1 ([(X 0 + K 1) * X 1, (X 0 + K 1) * (X 1 + K 1)] :
  List (RealFormula.Poly 2))).isNone
-- `buildM`'s certified levels skip the content check, which `primCertM` replaces; the
-- resultants are still checked.
#guard (Projection.lazardRaw 1 ([(X 0 + K 1) * X 1, (X 0 + K 1) * (X 1 + K 1)] :
  List (RealFormula.Poly 2)) (certified := true)).isSome
#guard (Projection.mcCallumRaw 1 ([(X 1 - X 0) * (X 1 - X 0)] : List (RealFormula.Poly 2))
  (certified := true)).isNone
#guard (Projection.mcCallumRaw 1 ([(X 1 - K 1) * (X 1 - X 0), (X 1 - K 1) * (X 1 + X 0)] :
  List (RealFormula.Poly 2)) (certified := true)).isNone
-- The circle's discriminant `-4 (x² - 1)` contributes its factors `x + 1` and `x - 1` as the
-- level-1 factors, and the level-2 factor is the circle itself.
#guard match Projection.build ([X 0 * X 0 + X 1 * X 1 - K 1] : List (RealFormula.Poly 2)) with
  | .ok P => P.sizes == [2, 1] && (P.level 0).contains (X 0 + K 1) &&
      (P.level 0).contains (X 0 - K 1) && P.level 1 == [X 0 * X 0 + X 1 * X 1 - K 1]
  | .error _ => false

/-- `Projection.discResM` without interruption points. -/
private def discRes {N : Nat} (k : Nat) (fam : List (RealFormula.Poly N)) :
    Option (List (RealFormula.Poly N)) :=
  Id.run (Projection.discResM (pure ()) k fam).run

/-- `Projection.resultantsM` without interruption points. -/
private def resultants {N : Nat} (k : Nat) (fam : List (RealFormula.Poly N)) :
    Option (List (RealFormula.Poly N)) :=
  Id.run (Projection.resultantsM (pure ()) k fam).run

/-- `Projection.primCertM` without interruption points. -/
private def primCert {N : Nat} (k : Nat) (f : RealFormula.Poly N) (bound : Nat) : Bool :=
  Id.run (Projection.primCertM (pure ()) k f bound)

-- The squarefree-basis resultants in `y`. `Res(y² - x, 2 y)` is the Sylvester determinant of
-- `[1, 0, -x]` and `[2, 0]`, `4 · (-x)`; `Res(y - x, y + x) = det [[1, -x], [1, x]] = 2 x`, and
-- the routine computes no derivative resultant for a linear factor; the empty family has no
-- resultant.
#guard discRes 1 ([X 1 * X 1 - X 0] : List (RealFormula.Poly 2)) == some [-(K 4 * X 0)]
#guard discRes 1 ([X 1 - X 0, X 1 + X 0] : List (RealFormula.Poly 2)) == some [K 2 * X 0]
#guard discRes 1 ([] : List (RealFormula.Poly 2)) == some []
-- A shared factor `y - 1` makes a pairwise resultant zero, and a repeated factor `y - x` the
-- discriminant. The content `a = x + 1` of `a y` and `a (y + 1)` is refused by `discResM` and not
-- checked by `resultantsM`, whose resultant is `det [[a, 0], [a, a]] = a²`.
#guard discRes 1 ([(X 1 - K 1) * (X 1 - X 0), (X 1 - K 1) * (X 1 + X 0)] :
  List (RealFormula.Poly 2)) == none
#guard resultants 1 ([(X 1 - X 0) * (X 1 - X 0)] : List (RealFormula.Poly 2)) == none
#guard discRes 1 ([(X 0 + K 1) * X 1, (X 0 + K 1) * (X 1 + K 1)] :
  List (RealFormula.Poly 2)) == none
#guard resultants 1 ([(X 0 + K 1) * X 1, (X 0 + K 1) * (X 1 + K 1)] : List (RealFormula.Poly 2)) ==
  some [(X 0 + K 1) * (X 0 + K 1)]
-- Primitivity in the main variable, one base variable at a time. `x y + 1` has the coefficient
-- `1`, free of `x`, but its coefficient `x` has degree `1` in `x`, past a bound of `0`.
-- `(x₀ + x₁) x₂ + (x₀ - x₁)` has both coefficients in each base variable, with the nonzero
-- resultants `Res_{x₀} = det [[1, x₁], [1, -x₁]] = -2 x₁` and, likewise, `2 x₀` in `x₁`.
-- `x² y + x` has the content `x`: both coefficients involve `x`, and `Res_x(x², x) = 0`.
#guard primCert 1 (X 0 * X 1 + K 1 : RealFormula.Poly 2) 1
#guard !primCert 1 (X 0 * X 1 + K 1 : RealFormula.Poly 2) 0
#guard primCert 2 ((X 0 + X 1) * X 2 + (X 0 - X 1) : RealFormula.Poly 3) 1
#guard !primCert 1 (X 0 * X 0 * X 1 + X 0 : RealFormula.Poly 2) 2

/-! # Stacks and full decompositions -/

#guard (stackRoots #[] ([X 0 * X 0 - K 2] : List (RealFormula.Poly 1))).size == 2
#guard let es := stackRoots #[] ([X 0 * X 0 - K 2, X 0] : List (RealFormula.Poly 1))
  es.size == 3 && (List.range 3).all fun i => decide (cellSample es (2 * i) < es[i]!) &&
    (i == 0 || decide (es[i - 1]! < cellSample es (2 * i)))
-- An empty family and a nonzero constant cut no root; `x` and `2 x` share their root `0`.
#guard (stackRoots #[] ([] : List (RealFormula.Poly 1))).isEmpty
#guard (stackRoots #[] ([K 3] : List (RealFormula.Poly 1))).isEmpty
#guard stackRoots #[] ([X 0, K 2 * X 0] : List (RealFormula.Poly 1)) == #[0]
-- The stack records each factor's roots by index: `x² - 1` and `x` cut at `-1, 0, 1`, with
-- `x² - 1` vanishing at the first and third and `x` at the second. Over the prefix `x = 1`,
-- `y - x` is cut at `y = 1`; the empty family cuts nothing and records no factor.
#guard let st := stackOf #[] #[(X 0 * X 0 - K 1 : RealFormula.Poly 1), X 0]
  st.roots == #[-1, 0, 1] && st.zeros == #[some #[0, 2], some #[1]]
#guard let st := stackOf #[1] #[(X 1 - X 0 : RealFormula.Poly 2)]
  st.roots == #[1] && st.zeros == #[some #[0]]
#guard let st := stackOf #[] (#[] : Array (RealFormula.Poly 1))
  st.roots.isEmpty && st.zeros.isEmpty

/-- Every sector sample of the stack cut at the sorted roots `es` is rational and lies strictly
between its neighbouring roots, and every section sample is its root. -/
private def samplesBetween (es : Array Coverings.RAN) : Bool :=
  ((List.range (es.size + 1)).all fun i =>
    let s := cellSample es (2 * i)
    s.toRat?.isSome && (i == 0 || decide (es[i - 1]! < s)) &&
      (i == es.size || decide (s < es[i]!))) &&
  (List.range es.size).all fun i => cellSample es (2 * i + 1) == es[i]!

-- Sectors are sampled at the simplest rational in their gap: `0` for the single cell of the
-- empty stack, and `-1`, `0`, `1` for the three cells of the stack of `x`.
#guard cellSample #[] 0 == 0
#guard let es := stackRoots #[] ([X 0] : List (RealFormula.Poly 1))
  samplesBetween es && cellSample es 0 == -1 && cellSample es 1 == 0 && cellSample es 2 == 1
-- Close irrational and rational roots: `-√2`, `√2` and the convergent `99/70` of `√2`, with
-- `99/70 - √2 = 1 / (70 (99 + 70 √2)) < 1/1000`; the lower end `99/70 - 1/1000` is below `√2`, as
-- `(99/70 - 1/1000)² = (98930/70000)² < 2`, i.e. `98930² = 9787144900 < 9800000000`. The sector
-- between `√2` and `99/70` still gets a rational sample.
#guard let es := stackRoots #[] ([X 0 * X 0 - K 2, K 70 * X 0 - K 99] : List (RealFormula.Poly 1))
  es.size == 3 && es[0]! == -es[1]! && es[1]! * es[1]! == 2 && decide (0 < es[1]!) &&
    decide (RealAlgebraicNumber.ofRat (99 / 70 - 1 / 1000) < es[1]!) &&
    es[2]! == RealAlgebraicNumber.ofRat (99 / 70) && samplesBetween es

/-! # Lifting over irrational prefixes

`rootsOver` filters the real roots of an integer eliminant; the reference is
root isolation over the specialized algebraic coefficients. -/

private def sqrt2 : Coverings.RAN := (stackRoots #[] ([X 0 * X 0 - K 2] : List (RealFormula.Poly 1)))[1]!
private def sqrt3 : Coverings.RAN :=
  (stackRoots #[sqrt2] ([X 1 * X 1 - K 3] : List (RealFormula.Poly 2)))[1]!

/-- `rootsOver` agrees with root isolation over the specialization. -/
private def liftAgrees {N : Nat} (s : Array Coverings.RAN) (p : RealFormula.Poly N) : Bool :=
  Coverings.rootsOver s p == Coverings.realRoots (Coverings.specialize s p)

-- `y = √2`, `y² = √2` (roots `±2^(1/4)`), `y² = 2` (roots `±√2`, sharing the
-- prefix's field) and `√2 y = 1`.
#guard liftAgrees #[sqrt2] (X 1 - X 0 : RealFormula.Poly 2)
#guard liftAgrees #[sqrt2] (X 1 * X 1 - X 0 : RealFormula.Poly 2)
#guard liftAgrees #[sqrt2] (X 1 * X 1 - K 2 : RealFormula.Poly 2)
#guard (Coverings.rootsOver #[sqrt2] (X 1 * X 1 - K 2 : RealFormula.Poly 2)).size == 2
#guard liftAgrees #[sqrt2] (X 0 * X 1 - K 1 : RealFormula.Poly 2)
-- `y² + √2 y + 1` has no real root.
#guard liftAgrees #[sqrt2] (X 1 * X 1 + X 0 * X 1 + K 1 : RealFormula.Poly 2)
-- The eliminant of `y² - √2 y - 1` also has the two real roots of the
-- conjugate `y² + √2 y - 1`, which the filter drops.
#guard liftAgrees #[sqrt2] (X 1 * X 1 - X 0 * X 1 - K 1 : RealFormula.Poly 2)
-- Two irrational coordinates: `z = √2 √3` and `z² = √2 + √3`.
#guard liftAgrees #[sqrt2, sqrt3] (X 2 - X 0 * X 1 : RealFormula.Poly 3)
#guard liftAgrees #[sqrt2, sqrt3] (X 2 * X 2 - X 0 - X 1 : RealFormula.Poly 3)

-- A conjugate prefix can make the eliminant vanish: `(u - v) y + u² - 2`
-- over `(√2, -√2)` has the single root `0`, but over `(√2, √2)` it is zero.
#guard let s := #[sqrt2, -sqrt2]
  let p : RealFormula.Poly 3 := (X 0 - X 1) * X 2 + X 0 * X 0 - K 2
  liftAgrees s p && Coverings.rootsOver s p == #[0]

/-! # Lazard evaluation -/

-- `x y - a` over `a = x = 0`: nothing to divide in `a`, one factor `x` in
-- `x`, leaving `y`.
#guard (lazardEval #[0, 0] (X 1 * X 2 - X 0 : RealFormula.Poly 3)).termsList ==
  (X 2 : RealFormula.Poly 3).termsList
-- `(x₁² - 2) (y + x₀)` over `(1, √2)` is nullified; its Lazard evaluation is
-- the `x₁`-derivative `2 x₁ (y + x₀)`, whose root over the sample is `-1`.
#guard let p : RealFormula.Poly 3 := (X 1 * X 1 - K 2) * (X 2 + X 0)
  let st := stackOf #[1, sqrt2] #[p] .lazard
  st.roots == #[-1] && st.zeros.all (·.isNone) && (stackOf #[1, sqrt2] #[p]).roots.isEmpty
-- A factor that is not nullified is its own Lazard evaluation: `y - x` over `x = 1`.
#guard (lazardEval #[1] (X 1 - X 0 : RealFormula.Poly 2)).termsList ==
  (X 1 - X 0 : RealFormula.Poly 2).termsList
-- `x² y - x²` vanishes to order two in `x` at `x = 0`: both coefficients in `y`, `x²` and `-x²`,
-- and their first divided derivatives `2 x`, `-2 x` vanish there, so the evaluation is the
-- second divided derivative in `x`, `y - 1`. Its Lazard stack over `x = 0` is cut at `y = 1` and
-- records the factor as zero throughout; Collins' stack, of the zero specialization, has no root.
#guard (lazardEval #[0] (X 0 * X 0 * X 1 - X 0 * X 0 : RealFormula.Poly 2)).termsList ==
  (X 1 - K 1 : RealFormula.Poly 2).termsList
#guard let p : RealFormula.Poly 2 := X 0 * X 0 * X 1 - X 0 * X 0
  let st := stackOf #[0] #[p] .lazard
  st.roots == #[1] && st.zeros.size == 1 && st.zeros.all (·.isNone) &&
    (stackOf #[0] #[p]).roots.isEmpty
-- The exponents of the three evaluations above, one per prefix coordinate: `x y - a` over
-- `a = x = 0` divides by `x` once and by `a` not at all, `x² y - x²` over `x = 0` by `x²`, and
-- `y - x` over `x = 1` by nothing.
/-- info: [0, 1] -/
#guard_msgs in
#eval (lazardExps #[0, 0] (X 1 * X 2 - X 0 : RealFormula.Poly 3)).1
/-- info: [2] -/
#guard_msgs in
#eval (lazardExps #[0] (X 0 * X 0 * X 1 - X 0 * X 0 : RealFormula.Poly 2)).1
/-- info: [0] -/
#guard_msgs in
#eval (lazardExps #[1] (X 1 - X 0 : RealFormula.Poly 2)).1

private def cells {N : Nat} (ps : List (RealFormula.Poly N)) : Option Nat :=
  match decompose ps with | .ok D => some D.samples.size | .error _ => none

-- Circle: `x` has five cells; one, three, five, three and one cells above them.
#guard cells ([X 0 * X 0 + X 1 * X 1 - K 1] : List (RealFormula.Poly 2)) == some 13
-- `x z - y` projects to `y`, then `x`. Over `x ≠ 0` each of the three `y`
-- cells carries three cells; over `x = 0` the polynomial is the nonzero
-- constant `-y` or, at `y = 0`, nullified, so each `y` cell carries one.
#guard cells ([X 0 * X 2 - X 1] : List (RealFormula.Poly 3)) == some 21
#guard cells ([] : List (RealFormula.Poly 2)) == some 1
-- The line `y = x` projects to its coefficient `x`: three cells of `x`, each carrying the three
-- cells below, on and above the line. The nine lifted samples are the sector and section
-- samples `-2, -1, 0` over `x = -1`, `-1, 0, 1` over `x = 0` and `0, 1, 2` over `x = 1`, each
-- sector at the simplest rational in its gap.
#guard match decompose ([X 1 - X 0] : List (RealFormula.Poly 2)) with
  | .ok D => D.samples.size == 9 &&
      ([(-1, [-2, -1, 0]), (0, [-1, 0, 1]), (1, [0, 1, 2])] : List (Int × List Int)).all
        fun (x, ys) => ys.all fun y =>
          D.samples.contains #[(x : RealAlgebraicNumber), (y : RealAlgebraicNumber)]
  | .error _ => false

/-- The cells constructed at each level of the full decomposition of `ps`. -/
private def cellCounts {N : Nat} (ps : List (RealFormula.Poly N)) : Option (Array Nat) :=
  match decompose ps with | .ok D => some D.stats.cells | .error _ => none

-- The same stacks, level by level: the circle's `5` cells of `x` and `1 + 3 + 5 + 3 + 1`; the
-- line's `3` and `3 · 3`; for `x z - y`, `3` cells of `x`, `3 · 3` of `y` and
-- `6 · 3 + 3 · 1` of `z`; one cell per level for the empty family.
#guard cellCounts ([X 0 * X 0 + X 1 * X 1 - K 1] : List (RealFormula.Poly 2)) == some #[5, 13]
#guard cellCounts ([X 1 - X 0] : List (RealFormula.Poly 2)) == some #[3, 9]
#guard cellCounts ([X 0 * X 2 - X 1] : List (RealFormula.Poly 3)) == some #[3, 9, 21]
#guard cellCounts ([] : List (RealFormula.Poly 2)) == some #[1, 1]

/-! # Solution formulas -/

-- One factor, signs `-, 0, +`; truth only at the zero.
#guard solution (#[X 0] : Array (RealFormula.Poly 1)) #[(#[-1], false), (#[0], true), (#[1], false)]
  == some (.atom ⟨X 0, .eq⟩)
-- A shared signature with different truth values is refused.
#guard (solution (#[X 0] : Array (RealFormula.Poly 1)) #[(#[1], true), (#[1], false)]).isNone
#guard solution (#[X 0] : Array (RealFormula.Poly 1)) #[(#[-1], false), (#[1], false)] == some .ff
#guard Term.admits #[3, 7] #[-1, 1] && !Term.admits #[3, 7] #[1, 1]
-- The all-`7` term, and the empty term over no factor, admit every signature.
#guard Term.admits #[7, 7] #[-1, 0] && Term.admits #[] #[]
-- Brown's construction end to end, on hand-traced rows. On rows this small selection, widening,
-- pruning and the complementary formula overlap, so the first two guards fix the answer, not
-- which step produced it; the don't-care pair separates widening over absent signatures. Factor selection: true on `x ≥ 0` over the five cells of `x` and `x - 1`. Dropping `x - 1`
-- leaves the true signatures `0`, `+` and the false `-` of `x` distinct; dropping `x` too would
-- not. Each true signature then widens to `x ≥ 0` (mask `6`).
#guard solution (#[X 0, X 0 - K 1] : Array (RealFormula.Poly 1))
    #[(#[-1, -1], false), (#[0, -1], true), (#[1, -1], true), (#[1, 0], true), (#[1, 1], true)]
  == some (.atom ⟨X 0, .ge⟩)
-- Pruning: true on `[0, 1]`. No factor can be dropped. The cells `x = 0` and `0 < x < 1` widen
-- to `x ≥ 0 ∧ x - 1 ≤ 0`, the cell `x = 1` to `x - 1 = 0`, which the first term covers, so it
-- is removed. The complementary formula `¬(x < 0 ∨ x - 1 > 0)` is no smaller than the pruned
-- one, so the positive formula is kept; its negation normal form is the same conjunction.
#guard solution (#[X 0, X 0 - K 1] : Array (RealFormula.Poly 1))
    #[(#[-1, -1], false), (#[0, -1], true), (#[1, -1], true), (#[1, 0], true), (#[1, 1], false)]
  == some (.and (.atom ⟨X 0, .ge⟩) (.atom ⟨X 0 - K 1, .le⟩))
-- Don't-cares: with only the rows `x < 0` (true) and `x > 1` (false) given, `x - 1` is dropped
-- and the true signature `-` of `x` widens to `x ≤ 0`, admitting the signature `0` that is absent
-- from the rows. Given the row `x = 0` as false, the widening stops at `x < 0`.
#guard solution (#[X 0, X 0 - K 1] : Array (RealFormula.Poly 1))
    #[(#[-1, -1], true), (#[1, 1], false)]
  == some (.atom ⟨X 0, .le⟩)
#guard solution (#[X 0, X 0 - K 1] : Array (RealFormula.Poly 1))
    #[(#[-1, -1], true), (#[0, -1], false), (#[1, 1], false)]
  == some (.atom ⟨X 0, .lt⟩)

/-- `selectFactorsM` restricting and comparing every signature at every trial (#11959). -/
private def selectFactorsRef (width : Nat) (yes no : Array (Array Int)) : Array Bool := Id.run do
  let mut keep := Array.replicate width true
  for j in [0:width] do
    let i := width - 1 - j
    let trial := keep.set! i false
    if disjoint (yes.map (restrict trial)) (no.map (restrict trial)) then keep := trial
  return keep

/-- `widenM` checking every candidate against every signature with `Term.admits` (#11959). -/
private def widenRef (no : Array (Array Int)) (t : Term) : Term := Id.run do
  let mut t := t
  for i in [0:t.size] do
    let mask := t[i]!
    if mask == 7 then continue
    for c in [7] ++ ([1, 2, 4].filter (· &&& mask == 0)).map (· ||| mask) do
      if no.all fun s => !Term.admits (t.set! i c) s then
        t := t.set! i c
        break
  return t

/-- `n` pseudorandom signatures with signs in `{-1, 0, 1}`, every seventh one position short. -/
private def sigs (seed w n : Nat) : Array (Array Int) :=
  (List.range n).toArray.map fun j =>
    (List.range (if j % 7 = 3 then w - 1 else w)).toArray.map fun i =>
      (((((seed * 7919 + j * 104729 + i * 1299709) * 1103515245 + 12345) / 65536) % 3 : Nat)
        : Int) - 1

-- The incremental selection and widening agree with the direct ones, at widths 1 to 40, on
-- signature sets that are disjoint (odd seeds) and that share signatures (even seeds). Widening
-- is compared against full-width false signatures, which `Term.admits` indexes in bounds.
#guard (List.range 40).all fun w => (List.range 4).all fun seed =>
  let yes := sigs seed (w + 1) 12
  let no := (sigs (seed + 11) (w + 1) 12).filter (!yes.contains ·) ++
    if seed % 2 == 0 then yes.extract 0 2 else #[]
  let full := no.filter (·.size == w + 1)
  Id.run (selectFactorsM (pure ()) (w + 1) yes no) == selectFactorsRef (w + 1) yes no &&
    (yes.map (·.map signBit)).all fun t => Id.run (widenM (pure ()) full t) == widenRef full t
-- `0` and `2 ^ 63` hash alike, so this pair's hashes match while its restrictions differ.
#guard Id.run (selectFactorsM (pure ()) 2 #[#[0, 1]] #[#[2 ^ 63, 1]]) ==
  selectFactorsRef 2 #[#[0, 1]] #[#[2 ^ 63, 1]]

/-! # Sentences and eliminations -/

/-- `¬φ` in prenex form: each quantifier swapped and the matrix negated. -/
private def negate {n : Nat} : Prenex n → Prenex n
  | .matrix p => .matrix (.not p)
  | .quant q p =>
    .quant (match q with | .existsReal => .forallReal | .forallReal => .existsReal) (negate p)

/-- Whether the answer of the one-variable case `c`, or of its negation when `neg`, agrees at the
points `pts` with the reference predicate `ref`, or with its negation when `neg`, and was produced
by the projection operator `op`. -/
private def agreesAt (c : Case) (ref : Rat → Bool) (pts : List Rat) (opts : Options := {})
    (neg : Bool := false) (op : Operator := opts.operator) : Bool :=
  if h : c.free = 1 then
    match qe (if neg then negate c.formula else c.formula) opts with
    | .ok r => r.operator == op &&
        pts.all fun q => (h ▸ r.formula : QF 1).evalRat (fun _ => q) == (ref q != neg)
    | .error _ => false
  else false

/-- The test points of `disc`, whose answer is `-1 < x < 1`: both sides of and at each boundary. -/
private def discPoints : List Rat := [-2, -1, -1/2, 0, 1/3, 1, 5/4]

/-- The one-variable eliminations with the answers stated in `HexCAD.Corpus` and their test
points: rational points on both sides of every boundary and at every rational boundary. This
list is the single source of these references. -/
private def oneVar : List (Case × (Rat → Bool) × List Rat) :=
  [(disc, fun x => -1 < x && x < 1, discPoints),
   (quadraticNonneg, fun b => b * b ≤ 4, [-3, -2, -1, 0, 2, 9/4]),
   (invertible, fun x => x != 0, [-1, 0, 1/2]),
   (negativeRoot, fun x => x > 0, [-1, 0, 1/9, 4]),
   (kahanCentre, fun c => -3/4 ≤ c && c ≤ 3/4, [-1, -3/4, -1/2, 0, 3/4, 4/5]),
   (productValue, fun a => a == 0, [-1, 0, 2]),
   (discriminantWitness, fun a => a ≥ 0, [-1, 0, 1/2]),
   (davenportHeintz, fun d => d == 1 || d == -1, [-2, -1, 0, 1/2, 1, 3]),
   (rootSign, fun x => x ≥ 0, [-1, 0, 1/4, 2]),
   (circleParabola, fun _ => false, [-1, 0, 1/2, 1, 2])]

/-- The truth value of the sentence `c`, or of its negation when `neg`. -/
private def sentenceTruth (c : Case) (opts : Options := {}) (neg : Bool := false) : Option Bool :=
  if h : c.free = 0 then
    truth (truthValue (cast (congrArg Prenex h) (if neg then negate c.formula else c.formula)) opts)
  else none

/-- The sentences with the truth values stated in `HexCAD.Corpus`. -/
private def sentenceTruths : List (Case × Bool) :=
  [(circleParabolaSentence, true), (sqrtExists, true), (inverseExists, false),
   (lowerBound, true), (boundedAbove, false), (signRule, true)]

/-- Whether the one-variable case `c`, looked up in `oneVar`, agrees with its reference under the
options `opts`, produced by the operator `op`. -/
private def agreesWith (c : Case) (opts : Options := {}) (op : Operator := opts.operator) : Bool :=
  match oneVar.find? (·.1.name == c.name) with
  | some (_, ref, pts) => agreesAt c ref pts opts (op := op)
  | none => false

#guard sentenceTruths.all fun (c, t) => sentenceTruth c == some t
-- Constant matrix: `∃ x. 1 < 0`.
#guard truth (truthValue (pre 0 [E] (at' (K 1) .lt))) == some false
#guard oneVar.all fun (c, ref, pts) => agreesAt c ref pts
-- McCallum's operator gives the same answers. `x y - a` is nullified over
-- `a = x = 0`, so that run falls back to Collins.
#guard [kahanCentre, discriminantWitness].all fun c => agreesWith c { operator := .mcCallum }
#guard agreesWith productValue { operator := .mcCallum } .collins
-- Lazard's operator needs no fallback on the nullified `x y - a`.
#guard [kahanCentre, productValue, discriminantWitness].all fun c =>
  agreesWith c { operator := .lazard }
-- The augmented retry. Lazard's operator keeps discriminants, resultants and leading and
-- trailing coefficients but not the middle coefficient `x` of `f = y² + x y + 2`: with `y`
-- its projection is `disc f = x² - 8`, `Res(f, y) = f(0) = 2` and constants. The roots of `f`
-- have product `2` and sum `-x`, so for `x² ≥ 8` both are positive when `x < 0` and both
-- negative when `x > 0`, and for `x² < 8` there are none: `∃ y. f = 0 ∧ y > 0` holds exactly
-- for `x ≤ -2√2`. Its two outer sectors both have `x² - 8 > 0`, one true and one false, so the
-- plain projection is not projection-definable; the augmented one adds the derivative `2 x`,
-- whose sign separates them. Without augmentation the run falls back to Collins', whose
-- coefficients include `x`. The points `-17/6` and `-14/5` straddle `-2√2`:
-- `(17/6)² = 289/36 > 8 = 288/36` and `(14/5)² = 196/25 < 8`.
private def positiveRoot : Prenex 1 :=
  pre 1 [E] (.and (at' (X 1 * X 1 + X 0 * X 1 + K 2) .eq) (at' (X 1) .gt))
/-- Whether the answer `ψ` of `positiveRoot` holds exactly for `x ≤ -2√2` at the points
straddling `-2√2` and on either side. -/
private def positiveRootAgrees (ψ : QF 1) : Bool :=
  [-3, -17/6, -14/5, -2, 0, 3].all fun q => ψ.evalRat (fun _ => q) == decide (q * q ≥ 8 && q < 0)
#guard match qe positiveRoot { operator := .lazard } with
  | .ok r => r.augmented && r.operator == .lazard && positiveRootAgrees r.formula
  | .error _ => false
#guard match qe positiveRoot { operator := .lazard, augment := false } with
  | .ok r => !r.augmented && r.operator == .collins && positiveRootAgrees r.formula
  | .error _ => false
-- `x⁴ + x² - 1` has no rational root (the candidates `±1` give `1`), so circle–parabola's answer
-- is false at every rational point of `oneVar`. It holds exactly at the two real roots
-- `±√((√5 - 1) / 2)`: with `u = x²`, `u² + u - 1 = 0` has the one nonnegative root
-- `(√5 - 1) / 2`. These points are checked independently of their isolation: each is a root of
-- the quartic, they are opposite, and the second is positive.
private def circleParabolaRoots : Array Coverings.RAN :=
  stackRoots #[] ([X 0 * X 0 * X 0 * X 0 + X 0 * X 0 - K 1] : List (RealFormula.Poly 1))
#guard let es := circleParabolaRoots
  es.size == 2 && es[0]! == -es[1]! && decide (0 < es[1]!) &&
    es.all fun e => e * e * e * e + e * e - 1 == 0

/-- Whether the answer of circle–parabola, or of its negation when `neg`, holds at its two
algebraic points (fails there when `neg`), so that neither a constant-false answer nor, for the
negation, a constant-true one passes. -/
private def circleParabolaAt (opts : Options := {}) (neg : Bool := false) : Bool :=
  match qe (if neg then negate circleParabola.formula else circleParabola.formula) opts with
  | .ok r => circleParabolaRoots.all fun e => Coverings.holdsAt #[e] r.formula != neg
  | .error _ => false

#guard circleParabolaAt
-- `∃ x. a x² + b x + c = 0` at integer points of a small box.
#guard match qe quadraticRoot.formula with
  | .ok r => (List.range 27).all fun i =>
      let a : Rat := (i % 3 : Nat) - 1
      let b : Rat := (i / 3 % 3 : Nat) - 1
      let c : Rat := (i / 9 : Nat) - 1
      let ref := if a != 0 then b * b - 4 * a * c ≥ 0 else b != 0 || c == 0
      r.formula.evalRat (fun i => [a, b, c].getD i.val 0) == ref
  | .error _ => false
-- A quantifier-free input is returned as an equivalent formula.
#guard match ok (qe (pre 1 [] (at' (X 0 * X 0) .ge))) with
  | some ψ => ψ == .tt | none => false
-- Full mode returns the same answer as partial mode on a two-level example.
#guard ok (qe disc.formula { mode := .full }) == ok (qe disc.formula)

-- Full mode agrees with the reference on every one-variable elimination and every sentence.
#guard oneVar.all fun (c, ref, pts) => agreesAt c ref pts { mode := .full }
#guard circleParabolaAt { mode := .full }
#guard sentenceTruths.all fun (c, t) => sentenceTruth c { mode := .full } == some t
-- Duality: the answer of `¬φ` is the negation of the answer of `φ`, for `∃` and `∀` alike.
#guard oneVar.all fun (c, ref, pts) => agreesAt c ref pts (neg := true)
#guard circleParabolaAt (neg := true)
#guard sentenceTruths.all fun (c, t) => sentenceTruth c (neg := true) == some !t

-- The run's projection guard, on the raw projection before it is factored. The circle
-- `f = y² + (x² - 1)` has the reducta `f` and `x² - 1` in `y`. Collins' raw projection holds the
-- principal subresultant coefficients of `f` with `f' = 2 y`, `2` and `Res(f, 2 y) = 4 (x² - 1)`,
-- and of the pair `f`, `x² - 1`: a resultant with a constant in `y` is that constant to the
-- power `deg_y f`, `(x² - 1)²`. Its exponent `4` in `x` measures `5`, the largest: a limit
-- of `4` declines the run, and `5` lets it through.
#guard match qe disc.formula { projectionSize := 4 } with
  | .error e => e == "projection coefficients (uninterruptible-evaluation guard) exceeded: \
      limit 4, requested 5; a larger `Options.projectionSize` raises it"
  | .ok _ => false
#guard agreesWith disc { projectionSize := 5 }

/-! # Zero dimensions and malformed prefixes -/

-- `ℝ⁰` is one point: a constant sentence in both modes, one cell.
#guard truth (truthValue (.matrix .ff)) == some false
#guard truth (truthValue (.matrix .tt) { mode := .full }) == some true
#guard cells ([] : List (RealFormula.Poly 0)) == some 1
-- `qeCore` on a matrix and a prefix directly. A prefix that does not account for every bound
-- coordinate, or one longer than the matrix's coordinates, is refused; over `ℝ⁰` the constant
-- `True` is its own answer; and `∃ y. y² = x` is `x ≥ 0`.
#guard (ok (qeCore 0 #[] (at' (X 0) .gt : QF 1))).isNone
#guard (ok (qeCore 0 #[.existsReal, .existsReal] (at' (X 0) .gt : QF 1))).isNone
#guard (ok (qeCore 0 #[.existsReal] (at' (X 0) .gt : QF 1))) == some .tt
#guard ok (qeCore 0 #[] (.tt : QF 0)) == some .tt
#guard match qeCore 1 #[.existsReal] (at' (X 1 * X 1 - X 0) .eq : QF 2) with
  | .ok r => ([-1, -1/4, 0, 1/4, 4] : List Rat).all fun q =>
      r.formula.evalRat (fun _ => q) == decide (q ≥ 0)
  | .error _ => false

/-! # Certificates -/

/-- Flip the value of the first leaf. -/
private partial def flipCover : Cert.Cover → Cert.Cover
  | .mk fam proj chain cl children nl assign nu rc =>
    .mk fam proj chain cl (flipFirst children) nl assign nu rc
where
  flipFirst : List Cert.Node → List Cert.Node
    | [] => []
    | .leaf c m p a v ans :: rest => .leaf c m p a (!v) ans :: rest
    | .split c m p cov ans :: rest => .split c m p (flipCover cov) ans :: rest

/-- The checker's verdict on `c`, or `none` when the native pre-check `Cert.checkQEM`
disagrees with it. -/
private def verdict (S : Cert.Statement) (c : Cert.QECert) : Option Bool :=
  let v := Cert.checkQE S c
  if v == Id.run (Cert.checkQEM (pure ()) S c) then some v else none

/-- Whether the statement `S` of a certificate is the prefix and matrix of `φ` with the run's
answer and operator `r`. -/
private def statementOf {n : Nat} (φ : Prenex n) (r : Result n) (S : Cert.Statement) : Bool :=
  let v := φ.toView
  S.n == n && S.qs == v.prefix && S.φ == v.matrix.kernelBody && S.ψ == r.formula.kernelBody &&
    S.operator == r.operator

/-- A certificate exists, its statement is `φ` with the run's answer, it checks, and it is
refused for the negated answer and
after flipping a leaf, by the checker and the native pre-check alike. -/
private def certChecks {n : Nat} (φ : Prenex n) : Bool :=
  match Cert.certify φ with
  | .ok (r, S, c) => statementOf φ r S && verdict S c == some true &&
      verdict { S with ψ := (QF.not r.formula).kernelBody } c == some false &&
      verdict S (flipCover c) == some false
  | .error _ => false

/-- A McCallum certificate exists for `φ` under McCallum's operator, checks, and is refused
under Collins' operator, for the negated answer and after flipping a leaf, by the checker and
the native pre-check alike. -/
private def mcChecks {n : Nat} (φ : Prenex n) : Bool :=
  match Cert.certify φ { operator := .mcCallum } with
  | .ok (r, S, c) => r.operator == .mcCallum && statementOf φ r S && verdict S c == some true &&
      verdict { S with operator := .collins } c == some false &&
      verdict { S with ψ := (QF.not r.formula).kernelBody } c == some false &&
      verdict S (flipCover c) == some false
  | .error _ => false

/-- The outcome of `Cert.proveM` for the stated answer `ψ`, under the export budget `budget`. -/
private def proveOutcome {n : Nat} (φ : Prenex n) (ψ : QF n)
    (budget : Coverings.Budget := {}) : Option Cert.Outcome :=
  match Id.run (Cert.proveM (pure ()) φ ψ {} budget).run with
  | .ok (_, o) => some o
  | .error _ => none

/-- `∀ x. x² > 2`, false at `x = √2`. -/
private def aboveTwo : Prenex 0 := pre 0 [A] (at' (X 0 * X 0 - K 2) .gt)

-- A false verdict waits for the check of a certificate of the run's own answer. `aboveTwo`
-- is false, so its stated answer `True` is wrong; the certificate of the answer `False` needs the
-- chain point `-√2`, which no export of degree zero accepts, so the outcome is that export
-- failure, not a false verdict. `inverseExists` is false too; `sqrtExists` is true and certifies.
#guard proveOutcome aboveTwo .tt matches some .wrong
#guard match proveOutcome aboveTwo .tt { exportDegree := 0 } with
  | some (.unexported e) => e == "sample field degree (uninterruptible-evaluation guard) \
    exportDegree = 0 exceeded: a sample coordinate has degree 2"
  | _ => false
#guard proveOutcome inverseExists.formula .tt matches some .wrong

/-- Whether `Cert.proveM` certifies the stated answer `ψ` of `φ`: its statement is `φ`'s prefix
and matrix with the answer `ψ` and the run's operator, the checker accepts the returned
certificate, and the run's own answer agrees with `ψ` at the points `pts`. -/
private def proveCertifies {n : Nat} (φ : Prenex n) (ψ : QF n) (pts : List Rat) : Bool :=
  let v := φ.toView
  match Id.run (Cert.proveM (pure ()) φ ψ).run with
  | .ok (run, .certified S c) =>
    S.n == n && S.qs == v.prefix && S.φ == v.matrix.kernelBody && S.ψ == ψ.kernelBody &&
      S.operator == run.result.operator && Cert.checkQE S c &&
      pts.all fun q => run.result.formula.evalRat (fun _ => q) == ψ.evalRat (fun _ => q)
  | _ => false

-- The certified outcomes carry checked certificates of the stated answers: `False` for
-- `aboveTwo`, `True` for `sqrtExists`, and, with a free coordinate, `-1 < x < 1` for the circle's
-- shadow `disc`, at points on both sides of and at its boundaries.
#guard proveCertifies aboveTwo .ff [0]
#guard proveCertifies sqrtExists.formula .tt [0]
#guard proveCertifies disc.formula (.and (at' (X 0 + K 1) .gt) (at' (X 0 - K 1) .lt))
  discPoints

#guard certChecks disc.formula
#guard certChecks sqrtExists.formula
#guard certChecks inverseExists.formula
#guard certChecks productValue.formula
#guard certChecks quadraticNonneg.formula
#guard mcChecks disc.formula
#guard mcChecks sqrtExists.formula
#guard mcChecks inverseExists.formula
#guard mcChecks quadraticNonneg.formula
#guard mcChecks discriminantWitness.formula
/-- The number of chain certificates of the covers' resultants. -/
private partial def chainCount : Cert.Cover → Nat
  | .mk _ _ _ _ children _ _ _ rc =>
    (rc.args.filter (·.isSome)).length + children.foldl (fun a c => a + go c) 0
where
  go : Cert.Node → Nat
    | .leaf .. => 0
    | .split _ _ _ cov _ => chainCount cov

/-- Apply `f` to the chain certificates of every cover. -/
private partial def mapChains (f : Cert.ResCerts → Cert.ResCerts) : Cert.Cover → Cert.Cover
  | .mk fam proj chain cl children nl assign nu rc =>
    .mk fam proj chain cl (children.map go) nl assign nu (f rc)
where
  go : Cert.Node → Cert.Node
    | .split c m p cov ans => .split c m p (mapChains f cov) ans
    | n => n

-- McCallum resultants of two quadratics carry chain certificates. Dropping or permuting them
-- leaves the check unchanged, since a missing or rejected certificate leaves the resultant to the
-- Laplace determinant. Resultants with a linear input are substitutions and carry none.
#guard match Cert.certify discriminantWitness.formula { operator := .mcCallum } with
  | .ok (_, S, c) => chainCount c == 0 && Cert.checkQE S c
  | .error _ => false
#guard match Cert.certify kahanCentre.formula { operator := .mcCallum } with
  | .ok (r, S, c) => r.operator == .mcCallum && 0 < chainCount c && Cert.checkQE S c &&
      Cert.checkQE S (mapChains (fun _ => {}) c) &&
      Cert.checkQE S (mapChains (fun rc => { rc with args := rc.args.reverse }) c)
  | .error _ => false
-- `x y - a` has no nonzero constant coefficient in `y`: the run falls back to Collins'.
#guard match Cert.certify productValue.formula { operator := .mcCallum } with
  | .ok (r, S, c) => r.operator == .collins && S.operator == .collins && Cert.checkQE S c
  | .error _ => false
-- A Collins certificate is refused as a McCallum one: its children are subfamily cells or its
-- projection is Collins'.
#guard match Cert.certify sqrtExists.formula with
  | .ok (_, S, c) => !Cert.checkQE { S with operator := .mcCallum } c
  | .error _ => false
-- Primitivity one base variable at a time, for McCallum's and Lazard's checks: `x₀ x₂ + x₁` has a
-- coefficient free of each base variable, `(x₀ + x₁) x₂ + (x₀ - x₁)` two coefficients with
-- nonzero resultants in each, and `x₀ x₂ + x₀` has content `x₀`.
#guard (Cert.lzProjection 2 [[([1, 0, 1], 1), ([0, 1, 0], 1)]]).isSome
private def coprimeCoeffs : Coverings.KPoly :=
  [([1, 0, 1], 1), ([0, 1, 1], 1), ([1, 0, 0], 1), ([0, 1, 0], -1)]
#guard (Cert.lzProjection 2 [coprimeCoeffs]).isSome
#guard (Cert.mcProjection 2 [coprimeCoeffs]).isSome
-- Its McCallum projection: `coprimeCoeffs` is linear in `x₂`, so there is no resultant, and the
-- members are its coefficients `x₀ - x₁` and `x₀ + x₁`.
#guard match Cert.mcProjection 2 [coprimeCoeffs] with
  | some qs => qs.length == 2 &&
      [[([1, 0], 1), ([0, 1], -1)], [([1, 0], 1), ([0, 1], 1)]].all fun (q : Coverings.KPoly) =>
        qs.any fun r => MvPoly.Kernel.normalize r == MvPoly.Kernel.normalize q
  | none => false
#guard (Cert.mcProjection 2 [[([1, 0, 1], 1), ([1, 0, 0], 1)]]).isNone
#guard (Cert.lzProjection 2 [[([1, 0, 1], 1), ([1, 0, 0], 1)]]).isNone
-- `primIn` reads chain certificates: export gives none for the linear coefficient pair of
-- `coprimeCoeffs`, and one for the quadratic pair of `squareCoeffs`,
-- `(x₀² + 2 x₁²) x₂ + x₀² x₁² + 1`, in each base variable. Both projections accept with them,
-- without them, and with each variable's certificate supplied for the other's pair, which `check`
-- rejects.
#guard match (Cert.resCerts 2 [coprimeCoeffs]).prim with
  | [[[none], [none]]] => true
  | _ => false
private def squareCoeffs : Coverings.KPoly :=
  [([2, 2, 0], 1), ([2, 0, 1], 1), ([0, 2, 1], 2), ([0, 0, 0], 1)]
private def squareCerts : Cert.ResCerts := Cert.resCerts 2 [squareCoeffs]
#guard match squareCerts.prim with
  | [[[some _], [some _]]] => true
  | _ => false
#guard (Cert.mcProjection 2 [squareCoeffs]).isSome
-- Each primitivity witness is the certificate of its intended pair: the two coefficients
-- `x₀² x₁² + 1` and `x₀² + 2 x₁²` of `squareCoeffs` read in `x_j`. Writing `t` for the other
-- base variable, the pair is `t² x₀² + 1, x₀² + 2 t²` in `x₀`, with resultant `(1 - 2 t⁴)²`, and
-- `t² x₁² + 1, 2 x₁² + t²` in `x₁`, with resultant `(2 - t⁴)²`. Each witness replays to its
-- pair's resultant, and neither replays for the other variable's pair.
private def primReplay (j : Nat) (w : Coverings.Chain.Witness) : Option Coverings.KPoly :=
  match Cert.members 2 [squareCoeffs] with
  | [c] =>
    let vs := (c.filter (!·.isEmpty)).map (Cert.splitIn 2 j)
    if vs.length == 2 then Coverings.Chain.checkFor 1 w vs[0]! vs[1]! else none
  | _ => none
#guard match squareCerts.prim with
  | [[[some w₀], [some w₁]]] =>
    (primReplay 0 w₀).map MvPoly.Kernel.normalize ==
        some (MvPoly.Kernel.normalize [([8], 4), ([4], -4), ([0], 1)]) &&
      (primReplay 1 w₁).map MvPoly.Kernel.normalize ==
        some (MvPoly.Kernel.normalize [([8], 1), ([4], -4), ([0], 4)]) &&
      (primReplay 0 w₁).isNone && (primReplay 1 w₀).isNone
  | _ => false
#guard Cert.mcProjection 2 [squareCoeffs] squareCerts == Cert.mcProjection 2 [squareCoeffs]
#guard Cert.lzProjection 2 [squareCoeffs] squareCerts == Cert.lzProjection 2 [squareCoeffs]
#guard Cert.mcProjection 2 [squareCoeffs] { squareCerts with prim := [[[none], [none]]] } ==
  Cert.mcProjection 2 [squareCoeffs]
#guard Cert.mcProjection 2 [squareCoeffs]
    { squareCerts with prim := squareCerts.prim.map (·.reverse) } ==
  Cert.mcProjection 2 [squareCoeffs]

-- The resultant-argument certificates of `Cert.resCerts`. The empty family has none. For the
-- family `x₁² - x₀`, `x₁² + x₀ - 1` the arguments (`mcArgs`) are each member with its derivative
-- in `x₁`, which is linear and needs no certificate, and then the pair of members, whose
-- certificate replays against the members' coefficient lists `[-x₀, 0, 1]` and `[x₀ - 1, 0, 1]`
-- stated here to `Res(y² - x₀, y² + x₀ - 1) = (2 x₀ - 1)²`.
#guard let rc := Cert.resCerts 1 []; rc.args.isEmpty && rc.prim.isEmpty
private def pairFamily : List Coverings.KPoly :=
  [[([0, 2], 1), ([1, 0], -1)], [([0, 2], 1), ([1, 0], 1), ([0, 0], -1)]]
#guard match (Cert.resCerts 1 pairFamily).args with
  | [none, none, some w] =>
    (Coverings.Chain.checkFor 1 w [[([1], -1)], [], [([0], 1)]]
        [[([1], 1), ([0], -1)], [], [([0], 1)]]).map MvPoly.Kernel.normalize ==
      some (MvPoly.Kernel.normalize [([2], 4), ([1], -4), ([0], 1)])
  | _ => false
-- The primitivity certificates: one list per member, one entry per base coordinate `x₀`, and
-- that entry empty, since each member's nonzero coefficients in `x₁`, `-x₀` and `1` or `x₀ - 1`
-- and `1`, include the constant `1`, of degree zero in `x₀` (`primCertsM`).
#guard match (Cert.resCerts 1 pairFamily).prim with
  | [[[]], [[]]] => true
  | _ => false

-- The checker reads coefficient lists off kernel lists, not dense views: `split`, `bucket`,
-- `splitIn` (read in `x_j`) and `deriv` agree with the dense views' coefficients, including the
-- empty member and empty interior coefficients.
private def splitAgrees (k : Nat) (f : Coverings.KPoly) : Bool :=
  Coverings.Chain.eqLists (Cert.split k f) (Coverings.Chain.coeffLists (Cert.viewK k f)) &&
  (List.range (Cert.degIn k f + 2)).all fun d =>
    MvPoly.Kernel.beq (Cert.bucket k d f) (MvPoly.Kernel.toList ((Cert.viewK k f).coeff d))
#guard Cert.split 2 [] == []
#guard splitAgrees 2 []
#guard splitAgrees 2 coprimeCoeffs
#guard splitAgrees 2 squareCoeffs
-- `x₀ x₂³ + x₁ x₂`: constant and quadratic coefficients zero.
private def gapCoeffs : Coverings.KPoly := [([1, 0, 3], 1), ([0, 1, 1], 1)]
#guard splitAgrees 2 gapCoeffs
/-- info: [[], [([0, 1], 1)], [], [([1, 0], 1)]] -/
#guard_msgs in
#eval Cert.split 2 gapCoeffs
-- Read in `x₀`, `x₀ x₁ + x₀ x₂` (`[1, 1, 0]`, `[1, 0, 1]`) truncates to `[0, 1]`, `[1, 0]`: the
-- swapped bucket is out of order until it is sorted.
private def swapCoeff : Coverings.KPoly := [([1, 1, 0], 1), ([1, 0, 1], 1)]
#guard !(Cert.buckets 2 (Cert.swapK 0 2 swapCoeff)).all (MvPoly.Kernel.isCanonical 2)
#guard (List.range 3).all fun j => Coverings.Chain.eqLists (Cert.splitIn 3 j swapCoeff)
  (Coverings.Chain.coeffLists (Cert.viewK 2 (Cert.swapK j 2 swapCoeff)))
#guard (List.range 2).all fun j => (Cert.split 2 squareCoeffs).all fun c =>
  Coverings.Chain.eqLists (Cert.splitIn 2 j c)
    (Coverings.Chain.coeffLists (Cert.viewK 1 (Cert.swapK j 1 c)))
#guard [coprimeCoeffs, squareCoeffs, gapCoeffs].all fun f =>
  Coverings.Chain.eqLists (Cert.deriv (Cert.split 2 f))
    (Coverings.Chain.coeffLists (Cert.viewK 2 f).derivative)
-- A noncanonical member is read through its dense view.
#guard Cert.mcProjection 2 [coprimeCoeffs.reverse] == Cert.mcProjection 2 [coprimeCoeffs]
-- The coefficient lists of `gapCoeffs` in `x₂`, as for `split` above.
/-- info: [[[], [([0, 1], 1)], [], [([1, 0], 1)]]] -/
#guard_msgs in
#eval Cert.members 2 [gapCoeffs]
#guard Cert.members 2 [coprimeCoeffs.reverse] == Cert.members 2 [coprimeCoeffs]
#guard Cert.members 2 [coprimeCoeffs.reverse, squareCoeffs] ==
  Cert.members 2 [coprimeCoeffs, squareCoeffs]
-- `1 + x₀ − x₀`: the raw bucket keeps the cancelling terms, which would change the cleared value
-- of the fibre witness at a nonintegral sample; the sorted bucket is the dense view's `1`.
private def cancelCoeffs : Coverings.KPoly := [([0, 0], 1), ([1, 0], 1), ([1, 0], -1)]
#guard MvPoly.Kernel.normalize (Cert.bucket 1 0 cancelCoeffs) == [([0], 1)]
#guard MvPoly.Kernel.beq (MvPoly.Kernel.normalize (Cert.bucket 1 0 cancelCoeffs))
  (MvPoly.Kernel.toList ((Cert.viewK 1 cancelCoeffs).coeff 0))
-- Lazard's projection keeps the lowest and highest nonzero coefficients, `x₁` and `x₀`, of
-- `gapCoeffs`, and no empty coefficient.
#guard match Cert.lzProjection 2 [gapCoeffs] with
  | some qs => qs.contains [([0, 1], 1)] && qs.contains [([1, 0], 1)] && !qs.contains []
  | none => false

/-- The certificate of a Lazard run, exported under the certificate options. -/
private def lzCert {n : Nat} (φ : Prenex n) : Option (QF n × Cert.Statement × Cert.QECert) := do
  let v := φ.toView
  let run ← (qeRun n v.prefix.toArray v.matrix
    (Cert.certOptions ({ operator := .lazard } : Options))).toOption
  guard (run.result.operator == .lazard)
  let S : Cert.Statement :=
    { n, qs := v.prefix, φ := v.matrix.kernelBody, ψ := run.result.formula.kernelBody
      operator := .lazard }
  return (run.result.formula, S, ← Cert.exportCert run.problem run.result.formula run.tree)

/-- The number of nullified members of the covers. -/
private partial def nullCount : Cert.Cover → Nat
  | .mk _ _ _ _ children _ _ nu _ =>
    (nu.filter (!·.exps.isEmpty)).length + children.foldl (fun a c => a + go c) 0
where
  go : Cert.Node → Nat
    | .leaf .. => 0
    | .split _ _ _ cov _ => nullCount cov

/-- Apply `f` to the fibre evidence of every cover. -/
private partial def mapNulls (f : List Cert.Fibre → List Cert.Fibre) :
    Cert.Cover → Cert.Cover
  | .mk fam proj chain cl children nl assign nu rc =>
    .mk fam proj chain cl (children.map go) nl assign (f nu) rc
where
  go : Cert.Node → Cert.Node
    | .split c m p cov ans => .split c m p (mapNulls f cov) ans
    | n => n

-- `x y + x² + 1` has no constant coefficient in `y`, but `Res_x(x² + 1, x) = 1` certifies
-- that it is primitive, and `x² + 1` keeps it from being nullified: a McCallum certificate
-- exists, and needs its fibre evidence.
private def primitiveRoot : Prenex 1 :=
  pre 1 [E] (at' (X 0 * X 1 + X 0 * X 0 + K 1) .eq)
#guard mcChecks primitiveRoot
#guard match Cert.certify primitiveRoot { operator := .mcCallum } with
  | .ok (_, S, c) => !Cert.checkQE S (mapNulls (fun _ => []) c)
  | .error _ => false

/-- A Lazard certificate exists for `φ`, has `nulls` nullified members, and is accepted by
`checkQE`, and refused for the negated answer, after flipping a leaf, without its fibre
evidence, and, with nullified members, with raised exponents and without a vanishing
witness. -/
private def lzChecks {n : Nat} (φ : Prenex n) (nulls : Nat) : Bool :=
  match lzCert φ with
  | some (ψ, S, c) =>
    let bump := mapNulls (·.map fun e => { e with exps := e.exps.map (· + 1) })
    let drop := mapNulls (·.map fun e => { e with zeros := e.zeros.drop 1 })
    nullCount c == nulls && Cert.checkQE S c &&
      !Cert.checkQE { S with ψ := (QF.not ψ).kernelBody } c &&
      !Cert.checkQE S (flipCover c) && !Cert.checkQE S (mapNulls (fun _ => []) c) &&
      (nulls == 0 || !Cert.checkQE S (bump c) && !Cert.checkQE S (drop c))
  | none => false

-- `x y - a` is nullified over `x = 0, a = 0`; its Lazard evaluation `y` cuts the stack.
#guard lzChecks productValue.formula 1
#guard lzChecks quadraticRoot.formula 2
#guard lzChecks disc.formula 0
#guard lzChecks kahanCentre.formula 0
-- `certify` keeps Lazard's operator when its certificate checks.
#guard match Cert.certify productValue.formula { operator := .lazard } with
  | .ok (r, S, c) =>
    S.operator == .lazard && statementOf productValue.formula r S && Cert.checkQE S c
  | .error _ => false
#guard match Cert.certify quadraticRoot.formula { operator := .lazard } with
  | .ok (r, S, c) =>
    S.operator == .lazard && statementOf quadraticRoot.formula r S && Cert.checkQE S c
  | .error _ => false
-- Every member below the root needs fibre evidence: the evidence of a nullified member cannot
-- be dropped or claimed as that of a member that is not nullified.
#guard match lzCert productValue.formula with
  | some (_, S, c) =>
    !Cert.checkQE S (mapNulls (·.map fun e => { e with exps := [], zeros := [] }) c)
  | none => false
#guard match lzCert productValue.formula with
  | some (_, S, c) => !Cert.checkQE S (mapNulls (fun nu => nu ++ nu) c)
  | none => false
-- Lazard certificates whose projections differ from McCallum's are refused as McCallum ones.
#guard match lzCert productValue.formula with
  | some (_, S, c) => !Cert.checkQE { S with operator := .mcCallum } c
  | none => false
#guard match lzCert kahanCentre.formula with
  | some (_, S, c) => !Cert.checkQE { S with operator := .mcCallum } c
  | none => false

/-- Drop the root cover's assignment of chain cells to children. -/
private def dropAssign : Cert.Cover → Cert.Cover
  | .mk fam proj chain cl children nl _ nu rc => .mk fam proj chain cl children nl [] nu rc

/-- Whether the certificate still checks without the root assignment. -/
private def checksWithoutCoverage {n : Nat} (φ : Prenex n) : Option Bool :=
  match Cert.certify φ with
  | .ok (_, S, c) => some (Cert.checkQE S (dropAssign c))
  | .error _ => none

/-- Apply `f` to the cover of the first split child of the root. -/
private def atFirstSplit (f : Cert.Cover → Cert.Cover) : Cert.Cover → Cert.Cover
  | .mk fam proj chain cl children nl assign nu rc =>
    .mk fam proj chain cl (go children) nl assign nu rc
where
  go : List Cert.Node → List Cert.Node
    | [] => []
    | .split c m p cov ans :: rest => .split c m p (f cov) ans :: rest
    | n :: rest => n :: go rest

/-- Shift the first child link by one, so that it names another point. -/
private def shiftLink : Cert.Cover → Cert.Cover
  | .mk f q ch cl cs (l :: ls) a nu rc =>
    .mk f q ch cl cs ({ l with r := l.r + Coverings.LiteralSample.constZ l.e } :: ls) a nu rc
  | c => c

/-- Drop the first chain link. -/
private def dropChainLink : Cert.Cover → Cert.Cover
  | .mk f q ch (_ :: cl) cs ls a nu rc => .mk f q ch cl cs ls a nu rc
  | c => c

/-- Whether the certificate still checks after applying `f` below the root. -/
private def checksBelowRoot {n : Nat} (f : Cert.Cover → Cert.Cover) (φ : Prenex n) :
    Option Bool :=
  match Cert.certify φ with
  | .ok (_, S, c) => some (Cert.checkQE S (atFirstSplit f c))
  | .error _ => none

-- Links are checked: a shifted point is not the parent's, and every point needs a link.
#guard checksBelowRoot shiftLink sqrtExists.formula == some false
#guard checksBelowRoot shiftLink disc.formula == some false
#guard checksBelowRoot dropChainLink sqrtExists.formula == some false

-- Coverage is needed for a true `∀` and at a free coordinate; a false `∀`
-- has a witnessing cell.
#guard checksWithoutCoverage sqrtExists.formula == some false
#guard checksWithoutCoverage disc.formula == some false
#guard checksWithoutCoverage inverseExists.formula == some true


-- Certificate runs bound no degree: a family of degree 5 in the main variable is eliminated,
-- and its certificate exports and checks.
private def quintic : RealFormula.Poly 2 := X 1 * X 1 * X 1 * X 1 * X 1 + X 0 * X 1 + K 1

-- A polynomial of odd degree in `y` has a real root, so `∃ y. quintic = 0` holds at every `x`.
#guard match qeRun 1 #[E] (at' quintic .eq) Cert.certOptions with
  | .ok run => ([-2, -1, 0, 1/2, 3] : List Rat).all fun q => run.result.formula.evalRat (fun _ => q)
  | .error _ => false
#guard let φ := pre 0 [E] (at' (X 0 * X 0 * X 0 * X 0 * X 0 - K 2) .eq)
  match Cert.certify φ with
  | .ok (r, S, c) => r.formula == .tt && statementOf φ r S && Cert.checkQE S c
  | .error _ => false
#guard match Cert.certify (pre 0 [E] (at' (X 0 * X 0 * X 0 * X 0 * X 0 - K 2) .eq))
    (budget := { exportDegree := 1 }) with
  | .ok _ => false
  | .error e => e == "certificate export failed: sample field degree \
      (uninterruptible-evaluation guard) exportDegree = 1 exceeded: \
      a sample coordinate has degree 5"

/-- Widen the point of every resultant witness of `rc`, arguments and primitivity pairs, by
one bit. -/
private def widenPoints (rc : Cert.ResCerts) : Cert.ResCerts :=
  let widen : Option Coverings.Chain.Witness → Option Coverings.Chain.Witness :=
    (·.map fun w => { w with point := w.point.map fun pt => { pt with W := pt.W + 1 } })
  { args := rc.args.map widen, prim := rc.prim.map (·.map (·.map widen)) }

/-- Whether some resultant witness of `c` has a point, and every witness with a point passes
`Kron.check` at it, read in the variables `ResCerts.canonical` reads it in. -/
private def pointsCheck (c : Cert.Cover) : Bool :=
  let runs (j : Nat) : Option Coverings.Chain.Witness → Bool
    | none => true
    | some w => w.point.isNone ||
      let (a, b) := if w.g.length ≤ w.f.length then (w.f, w.g) else (w.g, w.f)
      (w.run j a b).isSome
  let rcs := Cert.LaplaceWork.covers 0 c
  rcs.any (fun (_, _, rc) => rc.args.any (·.any (·.point.isSome))) &&
    rcs.all fun (k, _, rc) => rc.args.all (runs k) && rc.prim.all (·.all (·.all (runs (k - 1))))

-- Export attaches each resultant witness at `Kron.pointFor`'s point, which `Cover.canonical`
-- checks; `certify` declines a certificate that fails it (`nonCanonical`) before checking it.
-- Kahan's centre case under McCallum's operator carries chain certificates with points (above).
-- `Kron.check` reads a witness at any point whose width bounds its integers, so with every
-- point one bit wider each witness still checks and the checker accepts the certificate, but it
-- is no longer canonical. Its members have constant leading coefficients in their main variables,
-- so it has no primitivity witnesses and only the resultant arguments are widened.
#guard match Cert.certify kahanCentre.formula { operator := .mcCallum } with
  | .ok (_, S, c) => c.canonical 0 && pointsCheck c && !(mapChains widenPoints c).canonical 0 &&
      pointsCheck (mapChains widenPoints c) && Cert.checkQE S (mapChains widenPoints c)
  | .error _ => false
-- Exported certificates are canonical under every operator: Collins' for the circle, and the
-- certificate of `True` over `ℝ⁰`, which has no cover and no witness.
#guard match Cert.certify disc.formula with
  | .ok (_, _, c) => c.canonical 0
  | .error _ => false
#guard match Cert.certify (.matrix .tt : Prenex 0) with
  | .ok (_, _, c) => c.canonical 0
  | .error _ => false

/-! # Laplace work of kernel replay -/

-- A sentence over `ℝ⁰` has no projection to replay.
#guard match Cert.certify (.matrix .tt : Prenex 0) with
  | .ok (_, S, c) => (Cert.LaplaceWork.qe S c).nodes == 0 && (Cert.LaplaceWork.qe S c).cost == 0
  | .error _ => false
-- A recurring projection is counted once. The free coordinate `x` of `disc` is lifted
-- completely, so its five cells each carry a cover of the circle, while the root cover's Collins
-- check at level `0` does no work: summed over every cover, the work is five times the estimate.
#guard match Cert.certify disc.formula with
  | .ok (_, S, c) =>
    let each := Coverings.LaplaceWork.sum (Cert.LaplaceWork.covers 0 c) fun (k, fam, rc) =>
      Cert.LaplaceWork.projOK S.operator k fam rc
    0 < (Cert.LaplaceWork.qe S c).nodes && each.nodes == 5 * (Cert.LaplaceWork.qe S c).nodes
  | .error _ => false
-- A McCallum resultant with an accepted chain certificate is not expanded: dropping the
-- resultant certificates of Kahan's centre case, keeping its primitivity certificates, adds
-- Laplace work.
#guard match Cert.certify kahanCentre.formula { operator := .mcCallum } with
  | .ok (_, S, c) =>
    (Cert.LaplaceWork.qe S c).nodes <
      (Cert.LaplaceWork.qe S (mapChains (fun rc => { rc with args := [] }) c)).nodes
  | .error _ => false

/-! # The refinement guard in export -/

-- Export refines sample coordinates by `bracket` (a dyadic interval around a coordinate that
-- excludes the other roots there) and the primitive element of an irrational sample by
-- `isolate`, each one attempt per unit of `exportFuel`; both are `none` at fuel `0`. Every sample
-- of `sqrtExists` (`∀ x ∃ y. y² = x ∨ x < 0`) and `boundedAbove` (`∀ x ∃ y. y > x ∧ y² < 2`) has a
-- coordinate to bracket, so with `exportFuel = 0` both are declined by the refinement guard.
-- The samples of `sqrtExists` are rational and the first refinement is a bracket. The run of
-- `boundedAbove` stops at its first false cell of `x`, the section `x = √2`, whose primitive
-- element is isolated first.
private def fuelDecline (c : Case) : String :=
  match Cert.certify c.formula (budget := { exportFuel := 0 }) with
  | .ok _ => ""
  | .error e => e
#guard fuelDecline sqrtExists == "certificate export failed: isolation precision \
  (uninterruptible-evaluation guard) exportFuel = 0 exhausted: bracketing a sample coordinate"
#guard fuelDecline boundedAbove == "certificate export failed: isolation precision \
  (uninterruptible-evaluation guard) exportFuel = 0 exhausted: isolating a sample's primitive \
  element"
-- The boundary: with `exportFuel = 1` both export, and their certificates check. A sentence
-- over `ℝ⁰` has no sample to refine and exports at `exportFuel = 0`.
#guard [sqrtExists, boundedAbove].all fun c =>
  match Cert.certify c.formula (budget := { exportFuel := 1 }) with
  | .ok (r, S, cert) => statementOf c.formula r S && Cert.checkQE S cert
  | .error _ => false
-- Its certificate is the fixed empty cover of `Cert.exportCertM`, which `checkQE` ignores.
#guard match Cert.certify (.matrix .tt : Prenex 0) (budget := { exportFuel := 0 }) with
  | .ok (r, S, c@(.mk [] [] [] [] [] [] [0] [] rc)) =>
    rc.args.isEmpty && rc.prim.isEmpty && statementOf (.matrix .tt : Prenex 0) r S &&
      Cert.checkQE S c
  | _ => false

/-! # The projection-coefficients guard in export -/

-- Certificate export recomputes the projections of the factored families and checks each
-- member against the export budget's `projectionSize` before it factors it. The run here uses
-- the default limit; only the export's limit is small, so the decline is the export's. Each pair
-- is the largest export member's size `M` minus one, which declines, and `M`, which exports.

private def termsPoly {N : Nat} (ts : List (List Nat × Int)) : RealFormula.Poly N :=
  MvPoly.ofTerms (ts.filterMap fun (e, c) =>
    if h : e.toArray.size = N then some (⟨e.toArray, h⟩, c) else none)

/-- `x - z^4 = 0 ∧ y - x^5 = 0 ∧ y + 1 ≤ 0` over `(z, y, x)`, which has no real solution. -/
private def chain45 : QF 3 :=
  .and (.atom ⟨termsPoly [([0, 0, 1], 1), ([4, 0, 0], -1)], .eq⟩)
    (.and (.atom ⟨termsPoly [([0, 1, 0], 1), ([0, 0, 5], -1)], .eq⟩)
      (.atom ⟨termsPoly [([0, 1, 0], 1), ([0, 0, 0], 1)], .le⟩))

/-- `y^2 + (x^3 + 1) y + (2 x^3 + 1) < 0` over `(x, y)`. -/
private def quad3 : QF 2 :=
  .atom ⟨termsPoly [([0, 2], 1), ([3, 1], 1), ([0, 1], 1), ([3, 0], 2), ([0, 0], 1)], .lt⟩

/-- The export of the run of the sentence `qs. φ` under `op` with the projection limit `limit`
in the export budget: the operator of the exported certificate when it checks, or the export's
error. -/
private def exportAt {N : Nat} (qs : Array Quantifier) (φ : QF N) (op : Operator) (limit : Nat) :
    String :=
  match qeRun 0 qs φ (Cert.certOptions { operator := op }) with
  | .error e => s!"run: {e}"
  | .ok run =>
    match Id.run (Cert.exportCertM (pure ()) run.problem run.result.formula run.tree
        { projectionSize := limit }).run with
    | .ok c =>
      let S : Cert.Statement :=
        { n := 0, qs := qs.toList, φ := φ.kernelBody, ψ := run.result.formula.kernelBody
          operator := run.result.operator }
      if Cert.checkQE S c then s!"exported under {repr run.result.operator}"
      else "exported, but the certificate does not check"
    | .error e => e

/-- The export runs, each with the largest export member's size `M`: the sentence
`∀ z y x. ¬chain45` under Collins' operator (`M = 21`) and `∃ x y. quad3` under McCallum's and
Lazard's (`M = 7`). -/
private def exportLimits : List (Operator × (Nat → String) × Nat) :=
  [(.collins, exportAt #[.forallReal, .forallReal, .forallReal] (.not chain45) .collins, 21),
   (.mcCallum, exportAt #[.existsReal, .existsReal] quad3 .mcCallum, 7),
   (.lazard, exportAt #[.existsReal, .existsReal] quad3 .lazard, 7)]

-- A limit of `M - 1` declines the export by name, reporting the requested `M`, and `M` exports
-- under the requested operator.
#guard exportLimits.all fun (op, run, M) =>
  run (M - 1) == s!"projection coefficients (uninterruptible-evaluation guard) exceeded: \
    limit {M - 1}, requested {M}; a larger `Budget.projectionSize` raises it" &&
  run M == s!"exported under {repr op}"
