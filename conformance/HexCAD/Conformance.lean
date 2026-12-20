/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD
public import HexCAD.Cert
public import HexCAD.Corpus
public meta import HexCAD.Cert
public meta import HexCAD.Corpus
public meta import HexCAD.Decompose
public meta import HexCAD.Projection
public meta import HexCAD.QE
public meta import HexCAD.Solution
public meta import HexCoverings.McCallum
public meta import HexMvPoly.Basic
public meta import HexMvPoly.Operations
public meta import HexRealAlgebraic.Order
public meta import HexRealFormula.Syntax

public section

/-!
Oracle: none (core); pinned Z3 4.15.4.0 through `scripts/oracle/cad_z3.py`
(CI), which checks every committed answer against a hand-derived reference
answer in quantifier-free real arithmetic.
Mode: always (core); `if_available` (CI), required under `HEX_REQUIRE_ORACLES=1`.
Covered operations:
- Projection: `Projection.build`, plain and augmented, Collins, McCallum and
  Lazard; `lazardEval`.
- Lifting and folds: `rootsOver` over irrational prefixes, `stackRoots`, `cellSample`, `decompose`, `Decomposition.samples`.
- Solution formulas: `solution`, `Term.admits`.
- Entry points: `qe`, `truthValue`, in partial and full mode.
- Certificates: `Cert.certify`, `Cert.checkQE`, the native pre-check `Cert.checkQEM`,
  `Cert.proveM`, and Lazard certificates through
  `Cert.exportCert`; `Cert.lzProjection`.
Covered properties:
- A recomputed projection member past the export budget's `projectionSize` fails
  `Cert.exportCertM` with the projection-coefficients decline, and one at the limit
  exports, under Collins', McCallum's and Lazard's operators.
- Cell counts of the full decompositions of the circle, a line and `x y`,
  derived by hand from their stacks.
- Stack boundaries over irrational prefixes agree with root isolation over
  the specialized algebraic coefficients.
- Sector samples lie strictly between consecutive roots.
- Each committed elimination agrees with its hand-derived answer at rational
  points on both sides of and at every boundary.
- Partial and full mode return equivalent answers, and so do Collins' and
  McCallum's operators, with fallback to Collins on a nullified factor, and
  Lazard's, which lifts over nullified factors by Lazard evaluation.
- A solution formula is refused when a true and a false cell share a
  signature, and otherwise holds exactly at the true cells.
- The native pre-check agrees with `checkQE` on accepted and refused certificates.
- `proveM` reports a wrong answer only once a certificate of the run's own answer checks;
  when that certificate fails to export, the export failure is the outcome.
- Lazard certificates check (`checkQE`) with their nullification evidence,
  which is needed and checked, and `certify` keeps Lazard's operator.
Covered edge cases:
- An empty family, a nullified polynomial (`x z - y` over `x = y = 0`), sentences
  with no free coordinate, `ℝ⁰`, a quantifier-free input, constant matrices,
  a quantifier prefix of the wrong length and the augmented projection.
-/

open Hex Hex.RealFormula Hex.CAD Hex.CAD.Corpus

private def truth (r : Except String Bool) : Option Bool :=
  match r with | .ok b => some b | .error _ => none

private def ok {n : Nat} (r : Except String (Result n)) : Option (QF n) :=
  match r with | .ok r => some r.formula | .error _ => none

/-- Agreement of a one-variable answer with a reference predicate at points,
produced by the projection operator `op`. -/
private def agrees1 (c : Case) (h : c.free = 1) (ref : Rat → Bool) (pts : List Rat)
    (opts : Options := {}) (op : Operator := opts.operator) : Bool :=
  match qe c.formula opts with
  | .ok r => r.operator == op && pts.all fun q => (h ▸ r.formula : QF 1).evalRat (fun _ => q) == ref q
  | .error _ => false

/-! # Projection -/

-- The circle's discriminant `-4 (x² - 1)` contributes `x - 1` and `x + 1`.
#guard (Projection.build ([X 0 * X 0 + X 1 * X 1 - K 1] : List (RealFormula.Poly 2))).toOption.map (·.sizes)
  == some [2, 1]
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
-- Lazard's operator keeps only leading and trailing coefficients.
#guard (Projection.build ([X 1 * X 1 * X 1 + X 0 * X 1 * X 1 + X 1 + K 1] :
  List (RealFormula.Poly 2)) (op := .lazard)).toOption.map (·.sizes) == some [1, 1]
#guard (Projection.build ([(X 0 * X 0 - K 1) * X 1 * X 1 + X 0 * X 1 + (X 0 - K 2)] :
  List (RealFormula.Poly 2)) (op := .lazard)).toOption.map (·.sizes) == some [4, 1]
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

/-! # Stacks and full decompositions -/

#guard (stackRoots #[] ([X 0 * X 0 - K 2] : List (RealFormula.Poly 1))).size == 2
#guard let es := stackRoots #[] ([X 0 * X 0 - K 2, X 0] : List (RealFormula.Poly 1))
  es.size == 3 && (List.range 3).all fun i => decide (cellSample es (2 * i) < es[i]!) &&
    (i == 0 || decide (es[i - 1]! < cellSample es (2 * i)))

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

private def cells {N : Nat} (ps : List (RealFormula.Poly N)) : Option Nat :=
  match decompose ps with | .ok D => some D.samples.size | .error _ => none

-- Circle: `x` has five cells; one, three, five, three and one cells above them.
#guard cells ([X 0 * X 0 + X 1 * X 1 - K 1] : List (RealFormula.Poly 2)) == some 13
-- The line `y = x` projects to its coefficient `x`: three cells of `x`, each
-- carrying the three cells below, on and above the line.
#guard cells ([X 1 - X 0] : List (RealFormula.Poly 2)) == some 9
-- `x z - y` projects to `y`, then `x`. Over `x ≠ 0` each of the three `y`
-- cells carries three cells; over `x = 0` the polynomial is the nonzero
-- constant `-y` or, at `y = 0`, nullified, so each `y` cell carries one.
#guard cells ([X 0 * X 2 - X 1] : List (RealFormula.Poly 3)) == some 21
#guard cells ([] : List (RealFormula.Poly 2)) == some 1

/-! # Solution formulas -/

-- One factor, signs `-, 0, +`; truth only at the zero.
#guard solution (#[X 0] : Array (RealFormula.Poly 1)) #[(#[-1], false), (#[0], true), (#[1], false)]
  == some (.atom ⟨X 0, .eq⟩)
-- A shared signature with different truth values is refused.
#guard (solution (#[X 0] : Array (RealFormula.Poly 1)) #[(#[1], true), (#[1], false)]).isNone
#guard solution (#[X 0] : Array (RealFormula.Poly 1)) #[(#[-1], false), (#[1], false)] == some .ff
#guard Term.admits #[3, 7] #[-1, 1] && !Term.admits #[3, 7] #[1, 1]

/-! # Sentences -/

#guard truth (truthValue circleParabolaSentence.formula) == some true
#guard truth (truthValue sqrtExists.formula) == some true
#guard truth (truthValue inverseExists.formula) == some false
#guard truth (truthValue lowerBound.formula) == some true
#guard truth (truthValue boundedAbove.formula) == some false
#guard truth (truthValue signRule.formula) == some true
-- Constant matrix: `∃ x. 1 < 0`.
#guard truth (truthValue (pre 0 [E] (at' (K 1) .lt))) == some false
-- Full mode agrees with partial mode.
#guard truth (truthValue sqrtExists.formula { mode := .full }) == some true

/-! # Eliminations -/

#guard agrees1 disc rfl (fun x => -1 < x && x < 1) [-2, -1, -1/2, 0, 1/3, 1, 5/4]
#guard agrees1 quadraticNonneg rfl (fun b => b * b ≤ 4) [-3, -2, -1, 0, 2, 9/4]
#guard agrees1 invertible rfl (fun x => x != 0) [-1, 0, 1/2]
#guard agrees1 negativeRoot rfl (fun x => x > 0) [-1, 0, 1/9, 4]
#guard agrees1 kahanCentre rfl (fun c => -3/4 ≤ c && c ≤ 3/4) [-1, -3/4, -1/2, 0, 3/4, 4/5]
#guard agrees1 productValue rfl (fun a => a == 0) [-1, 0, 2]
#guard agrees1 discriminantWitness rfl (fun a => a ≥ 0) [-1, 0, 1/2]
#guard agrees1 davenportHeintz rfl (fun d => d == 1 || d == -1) [-2, -1, 0, 1/2, 1, 3]
#guard agrees1 rootSign rfl (fun x => x ≥ 0) [-1, 0, 1/4, 2]
-- McCallum's operator gives the same answers. `x y - a` is nullified over
-- `a = x = 0`, so that run falls back to Collins.
#guard agrees1 kahanCentre rfl (fun c => -3/4 ≤ c && c ≤ 3/4) [-1, -3/4, -1/2, 0, 3/4, 4/5]
  { operator := .mcCallum }
#guard agrees1 discriminantWitness rfl (fun a => a ≥ 0) [-1, 0, 1/2] { operator := .mcCallum }
#guard agrees1 productValue rfl (fun a => a == 0) [-1, 0, 2] { operator := .mcCallum } .collins
-- Lazard's operator needs no fallback on the nullified `x y - a`.
#guard agrees1 kahanCentre rfl (fun c => -3/4 ≤ c && c ≤ 3/4) [-1, -3/4, -1/2, 0, 3/4, 4/5]
  { operator := .lazard }
#guard agrees1 productValue rfl (fun a => a == 0) [-1, 0, 2] { operator := .lazard }
#guard agrees1 discriminantWitness rfl (fun a => a ≥ 0) [-1, 0, 1/2] { operator := .lazard }
-- `x⁴ + x² - 1` has no rational root: the answer is false at every rational.
#guard agrees1 circleParabola rfl (fun _ => false) [-1, 0, 1/2, 1, 2]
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

/-! # Zero dimensions and malformed prefixes -/

-- `ℝ⁰` is one point: a constant sentence in both modes, one cell.
#guard truth (truthValue (.matrix .ff)) == some false
#guard truth (truthValue (.matrix .tt) { mode := .full }) == some true
#guard cells ([] : List (RealFormula.Poly 0)) == some 1
-- A prefix that does not account for every bound coordinate is refused.
#guard (ok (qeCore 0 #[] (at' (X 0) .gt : QF 1))).isNone
#guard (ok (qeCore 0 #[.existsReal] (at' (X 0) .gt : QF 1))) == some .tt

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

/-- A certificate exists, checks, and is refused for the negated answer and
after flipping a leaf, by the checker and the native pre-check alike. -/
private def certChecks {n : Nat} (φ : Prenex n) : Bool :=
  match Cert.certify φ with
  | .ok (r, S, c) => verdict S c == some true &&
      verdict { S with ψ := (QF.not r.formula).kernelBody } c == some false &&
      verdict S (flipCover c) == some false
  | .error _ => false

/-- A McCallum certificate exists for `φ` under McCallum's operator, checks, and is refused
under Collins' operator, for the negated answer and after flipping a leaf, by the checker and
the native pre-check alike. -/
private def mcChecks {n : Nat} (φ : Prenex n) : Bool :=
  match Cert.certify φ { operator := .mcCallum } with
  | .ok (r, S, c) => r.operator == .mcCallum && verdict S c == some true &&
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
#guard proveOutcome aboveTwo .tt { exportDegree := 0 } matches some (.unexported _)
#guard proveOutcome aboveTwo .ff matches some (.certified ..)
#guard proveOutcome inverseExists.formula .tt matches some .wrong
#guard proveOutcome sqrtExists.formula .tt matches some (.certified ..)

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
#guard (Cert.mcProjection 2 [[([1, 0, 1], 1), ([1, 0, 0], 1)]]).isNone
#guard (Cert.lzProjection 2 [[([1, 0, 1], 1), ([1, 0, 0], 1)]]).isNone
-- `primIn` reads chain certificates: export gives none for the linear coefficient pair of
-- `coprimeCoeffs`, and one for the quadratic pair of `squareCoeffs`,
-- `(x₀² + x₁²) x₂ + x₀² x₁² + 1`, in each base variable. Both projections accept with them,
-- without them, and with each variable's certificate supplied for the other's pair, which `check`
-- rejects.
#guard match (Cert.resCerts 2 [coprimeCoeffs]).prim with
  | [[[none], [none]]] => true
  | _ => false
private def squareCoeffs : Coverings.KPoly :=
  [([2, 2, 0], 1), ([2, 0, 1], 1), ([0, 2, 1], 1), ([0, 0, 0], 1)]
private def squareCerts : Cert.ResCerts := Cert.resCerts 2 [squareCoeffs]
#guard match squareCerts.prim with
  | [[[some _], [some _]]] => true
  | _ => false
#guard (Cert.mcProjection 2 [squareCoeffs]).isSome
#guard Cert.mcProjection 2 [squareCoeffs] squareCerts == Cert.mcProjection 2 [squareCoeffs]
#guard Cert.lzProjection 2 [squareCoeffs] squareCerts == Cert.lzProjection 2 [squareCoeffs]
#guard Cert.mcProjection 2 [squareCoeffs] { squareCerts with prim := [[[none], [none]]] } ==
  Cert.mcProjection 2 [squareCoeffs]
#guard Cert.mcProjection 2 [squareCoeffs]
    { squareCerts with prim := squareCerts.prim.map (·.reverse) } ==
  Cert.mcProjection 2 [squareCoeffs]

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
#guard Cert.split 2 gapCoeffs == [[], [([0, 1], 1)], [], [([1, 0], 1)]]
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
  | .ok (_, S, c) => S.operator == .lazard && Cert.checkQE S c
  | .error _ => false
#guard match Cert.certify quadraticRoot.formula { operator := .lazard } with
  | .ok (_, S, c) => S.operator == .lazard && Cert.checkQE S c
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

#guard match qeRun 1 #[E] (at' quintic .eq) Cert.certOptions with
  | .ok _ => true
  | .error _ => false
#guard match Cert.certify (pre 0 [E] (at' (X 0 * X 0 * X 0 * X 0 * X 0 - K 2) .eq)) with
  | .ok (_, S, c) => Cert.checkQE S c
  | .error _ => false
#guard match Cert.certify (pre 0 [E] (at' (X 0 * X 0 * X 0 * X 0 * X 0 - K 2) .eq))
    (budget := { exportDegree := 1 }) with
  | .ok _ => false
  | .error e => e == "certificate export failed: sample field degree \
      (uninterruptible-evaluation guard) exportDegree = 1 exceeded: \
      a sample's coordinate degrees have product 5"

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
in the export budget: the operator of the exported certificate, or the export's error. -/
private def exportAt {N : Nat} (qs : Array Quantifier) (φ : QF N) (op : Operator) (limit : Nat) :
    String :=
  match qeRun 0 qs φ (Cert.certOptions { operator := op }) with
  | .error e => s!"run: {e}"
  | .ok run =>
    match Id.run (Cert.exportCertM (pure ()) run.problem run.result.formula run.tree
        { projectionSize := limit }).run with
    | .ok _ => s!"exported under {repr run.result.operator}"
    | .error e => e

/--
info: "projection coefficients (uninterruptible-evaluation guard) exceeded: limit 20, requested 21; a larger `Budget.projectionSize` raises it"
-/
#guard_msgs in
#eval exportAt #[.forallReal, .forallReal, .forallReal] (.not chain45) .collins 20

/-- info: "exported under Hex.CAD.Operator.collins" -/
#guard_msgs in
#eval exportAt #[.forallReal, .forallReal, .forallReal] (.not chain45) .collins 21

/--
info: "projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; a larger `Budget.projectionSize` raises it"
-/
#guard_msgs in
#eval exportAt #[.existsReal, .existsReal] quad3 .mcCallum 6

/-- info: "exported under Hex.CAD.Operator.mcCallum" -/
#guard_msgs in
#eval exportAt #[.existsReal, .existsReal] quad3 .mcCallum 7

/--
info: "projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; a larger `Budget.projectionSize` raises it"
-/
#guard_msgs in
#eval exportAt #[.existsReal, .existsReal] quad3 .lazard 6

/-- info: "exported under Hex.CAD.Operator.lazard" -/
#guard_msgs in
#eval exportAt #[.existsReal, .existsReal] quad3 .lazard 7
