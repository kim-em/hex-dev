/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoveringsTheory
import HexCoverings.Literal
import HexCoverings.KernelModels
import HexCoverings.KernelRefutations

/-!
Conformance of the `nra` tactic and the certificate soundness theorems.

Oracle: none. The certificates generated here are not sent to an oracle. The
separate HexCoverings fixture corpus (`conformance/HexCoverings/EmitFixtures.lean`)
cross-checks the compiled search against the pinned oracles that
`scripts/ci/run_oracles.sh` lists for HexCoverings; this module checks the
theorem surface and the tactic built on it. Every expected value is the statement
of a theorem the kernel accepts, a verdict or message the SPEC prescribes for the
goal, or a value derived by hand from the goal (a counterexample that falsifies it,
a decimal of `2^{1/3}`, a dense-coefficient count from an exponent).
Mode: always (core).

Covered operations, each with its typical, edge and adversarial cases:
- `checkModel_sound`: typical `two-circles-model`, edge the constant atom `0 = 0`,
  adversarial the degree-4 tower `tower4-model` and the three-variable
  `sphere-section`; also `nlsat-example5` (`HexCoverings.KernelModels`).
- `checkModel_sound_qf`: typical the rational model of `between`, edge `0 = 0`,
  adversarial the cubic `2^{1/3}` under a sign condition; also the quadratic `√2`.
- `checkRefutation_sound` (the `Cert` format): typical `annulus` (`x² < 1 ∧ x² > 4`,
  four simple roots), edge `x² < 0` (a double root), adversarial `close` (`√2`
  against the rational bound `7/5`) and `shifted` (a quadratic with no real root);
  also `x² + y² < 0`.
- `checkRefutation_sound_not`: typical `x² + 1 > 0`, edge `x² ≥ 0` (a double root),
  adversarial `¬close`; also `x² + y² ≥ 0`.
- `Covering.checkRefutation_sound`: typical `annulus`, edge `x² < 0`, adversarial
  `nullified` (Collins' fallback) and `close`; also `x² + y² < 0`.
- `Covering.checkRefutationWith_sound` with `lifting_collins`: typical `annulus`,
  edge `x² < 0`, adversarial `close` and `nullified-plane`; also `x² + y² < 0`. With
  `lifting_mcCallum`: typical `parabola` (`y > x² ∧ y < x ∧ x > 2`, projection
  factors `x`, `x - 1` and `x - 2`, and simple roots in each fibre), edge
  `constant-false`, `random3-7` (closed by its constant conjunct `-1 = 0`) and
  `random2-0` (refuted at the double root of `2 y²`), adversarial `quartic`.
- `Covering.checkRefutationMc_sound`: typical `parabola`, edge `constant-false`,
  `random3-7` and `random2-0`, adversarial `quartic` (an algebraic chain point,
  `t⁴ - 2`), from `HexCoverings.KernelRefutations`; also `x² + y² < 0` as
  `refutationAuto` exports it.
- `Covering.checkRefutation_sound_not`: typical `x² + 1 > 0`, edge `x² ≥ 0`,
  adversarial `¬close`; also `x² + y² ≥ 0`.
- `Covering.checkRefutationWith_sound_not` under the operator `refutationAuto`
  chooses: typical `¬parabola`, edge `x² ≥ 0`, adversarial `¬close`; also
  `x² + y² ≠ 1 ∨ x < 2` (its fibres over `x = ±1` have a double root) and
  `x² + y² ≥ 0`.
- `Hex.Coverings.Chain.check_sound`: typical `x² + b` against `x² + b x - 1`, edge
  `x² + b` against the linear `x - b`, adversarial two cubic-quadratic pairs, one
  whose first pseudo-remainder step leaves a constant. The resultants of the typical
  and edge pairs are also checked against hand-derived values.
- `ofFn_bx`: typical a proper prefix, edge `k = 0`, adversarial `k` equal to the
  length. `bx`: typical a read inside the list, edge a read of the empty list,
  adversarial `k` past the length, padded with the fallback `0`.
- `nra`: typical `amGm` (universal) and `goldenRatio` (existential), edge the closed
  goal `2 · 3 > 5` and `∃ x, 0 < x`, adversarial a quintic model, a degree-12
  projection factor and `cubeOrder` over two variables; negated existentials
  (alone, under a universal block and nested); hypotheses from the local context;
  false and undecided goals.
- The entry point `Hex.Coverings.Tactic.nra goal budget`: typical the default
  budget, edge `exportDegree := 1`, adversarial `exportFuel := 0` on a model and on
  a refutation; a failed call leaves the goal unassigned, and a call stopped at the
  heartbeat limit can be retried.
- `Hex.Coverings.Tactic.rational`: typical `-3/4`, edge `2^32767 - 1` and `2^32767`
  on either side of `printBits`, adversarial a large negative power, a fraction
  and a tiny reciprocal.
- `Hex.Coverings.denseSize`: typical `x₀³ + x₁`, edge a constant, adversarial
  degree `10^10`; also `mixedAtoms` and `nearLimit`.
- `Hex.Coverings.denseDecline?`: typical `x₀³ + x₁` on either side of its size,
  edge `nearLimit` exactly at its limit, adversarial `mixedAtoms`, whose largest
  exponent is in the second atom's second coordinate.
- The dense-coefficients decline of `nra`: typical degree `10^10` at the default
  limit, edge the same under `maxHeartbeats 0`, adversarial degree `2·10⁶` at
  `maxHeartbeats 2000`, against one degree less.
- The projection-coefficients decline of the search (`Budget.projectionSize`):
  typical the discriminant of a quadratic, edge `y^d = 2 ∧ y = x^d`, adversarial
  chains of two and three substitutions, each on both sides of its limit.
Covered properties:
- Each soundness theorem, applied to a certificate the kernel accepts, gives the
  real statement: a point satisfying the formula, no point satisfying it, or the
  formula at every point; an accepted chain certificate gives the resultant.
- A goal proved by `nra` means what it says: its theorem instantiates to the
  expected real facts.
- `nra` reports a counterexample or the absence of a model as a false goal only
  when it used every hypothesis; otherwise it leaves the goal undecided and
  names each hypothesis it did not use, including when the goal is true under
  them. A reported counterexample falsifies the goal.
- A counterexample prints a rational coordinate exactly up to `printBits` and as
  `≈ ±2^e` beyond, and an irrational coordinate to six decimal places, or as
  `is irrational` when its generator is large.
- The search, the reifier, the resultant checks and real-root isolation stop at
  `maxHeartbeats`; a failed entry-point call leaves the goal unassigned, and a front
  end can retry from a saved state.
- Every soundness theorem listed above, the lifting instances, the per-level
  results that the CAD soundness proof reuses (`projection_signInvariant`,
  `PathGood.snoc`, `child_valid`, `child_good`, `child_nonempty`,
  `exists_assigned`), the fallback facts `chain_bound`, `bound_eq`,
  `bound_eq_root` and `chainBound_eq`, `mcProjection_certs`, and the audited
  theorems below (among them proofs `nra` emitted) depend only on `propext`,
  `Classical.choice` and `Quot.sound`.
Covered edge cases:
- Rational models and irrational models of degree two to five; one to three
  variables; a closed goal; a refutation that falls back to Collins' projection
  because a member vanishes identically over a cell; an irrational root next to a
  rational bound; a false goal under supported hypotheses, all used; an unsupported
  hypothesis, alone or with a second, including one under which the goal holds; a
  hypothesis of another type; a real variable of the context in an existential
  goal; a literal exponent of 2025; an input of degree `10^10`; a reified term with
  `2^60` monomials; and the heartbeat limit.
Not covered by a concrete test:
- `McSpec`, `McGood` and `PathGood` are the invariants of the lifting instances,
  exercised only indirectly, through the proofs of `lifting_mcCallum` and
  `lifting_collins`; `McSpec` also appears in the statements of public lemmas.
- The per-level results that the CAD proof reuses, `mcProjection_certs`, and the facts
  `chain_bound`, `bound_eq`, `bound_eq_root` and `chainBound_eq` are audited only by
  their `#print axioms` guards. Those facts concern valid root and chain indices; the
  zero fallbacks of the noncomputable `bound` and `chainBound` are untested.
- The deferred `checkCell_sound` and `export_sound` (#11383) have no declaration.

Sizes: certificates are replayed by `decide +kernel`, whose cost grows with the
projected degrees, so the soundness cases stay at one to three variables and
degree at most four. The tactic cases reach a model of degree five, a projection
factor of degree twelve, inputs past the dense-coefficient limit, and the search's
own heartbeat limit.

Certificates for the soundness theorems are either the pre-generated literals of
`HexCoverings.KernelModels` and `HexCoverings.KernelRefutations`, or computed at
elaboration time by the compiled search and export, printed as literals
(`HexCoverings.Literal`); all are checked by `decide +kernel`, so each theorem
below is applied to a certificate the kernel itself accepted.
-/

open Lean Elab Command
open Hex Hex.RealFormula Hex.Coverings HexCoveringsTheory

namespace HexCoveringsTheory.Conformance

/-- Elaborate one generated command, or fail with the reason it was not generated. -/
private def elabSource (text : Except String String) : CommandElabM Unit := do
  let text ← match text with
    | .ok t => pure t
    | .error e => throwError "conformance: no certificate: {e}"
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => elabCommand stx
  | .error e => throwError "conformance: generated source does not parse: {e}"

/-- `theorem name : checkModel n φ.kernelBody cert = true` for the model `solve` finds. -/
private def modelText (name φName : String) (φ : QF n) : Except String String :=
  match solve φ with
  | .sat cert => .ok s!"theorem {name} : checkModel {n} {φName}.kernelBody {Literal.model cert} = true := by decide +kernel"
  | _ => .error s!"{φName} has no model"

/-- `theorem name : Cert.checkRefutation n φ.kernelBody cert = true` for the `Cert`
refutation of the search. -/
private def certText (name φName : String) (φ : QF n) : Except String String :=
  match search φ with
  | .unsat t => match Cert.refutation φ t with
    | some cert => .ok s!"theorem {name} : Cert.checkRefutation {n} {φName}.kernelBody {Literal.cover cert} = true := by decide +kernel"
    | none => .error s!"{φName}: export failed"
  | _ => .error s!"{φName} is not refuted"

/-- `theorem name : Covering.checkRefutationWith op n φ.kernelBody cert = true` for the
covering refutation `Covering.refutationAuto` exports, with the operator it chose. -/
private def coverText (name φName : String) (φ : QF n) (collins : Bool) :
    Except String String :=
  match search φ with
  | .unsat t =>
    let cert := if collins then (Covering.refutation φ t).map (.collins, ·)
      else Covering.refutationAuto φ t
    match cert with
    | .ok (op, cert) =>
      let op := match op with | .collins => ".collins" | .mcCallum => ".mcCallum"
      .ok s!"theorem {name} : Covering.checkRefutationWith {op} {n} {φName}.kernelBody {Literal.Covering.cover cert} = true := by decide +kernel"
    | .error e => .error s!"{φName}: {e}"
  | _ => .error s!"{φName} is not refuted"

private def x : RealFormula.Poly 1 := MvPoly.X 0
private def c (k : Int) : RealFormula.Poly 1 := MvPoly.C k
private def x2 : RealFormula.Poly 2 := MvPoly.X 0
private def y2 : RealFormula.Poly 2 := MvPoly.X 1
private def x3 : RealFormula.Poly 3 := MvPoly.X 0
private def y3 : RealFormula.Poly 3 := MvPoly.X 1
private def z3 : RealFormula.Poly 3 := MvPoly.X 2
private def c3 (k : Int) : RealFormula.Poly 3 := MvPoly.C k

/-! # Model certificates -/

-- `HexCoverings.KernelModels`: kernel-checked models of `nlsat-example5`, `two-circles-model`,
-- `tower4-model` and `sphere-section`.
theorem model0 : ∃ ρ : Fin 2 → ℝ, formula0.toProp ρ := checkModel_sound accepted0
theorem model1 : ∃ ρ : Fin 2 → ℝ, formula1.toProp ρ := checkModel_sound accepted1
theorem model2 : ∃ ρ : Fin 2 → ℝ, formula2.toProp ρ := checkModel_sound accepted2
theorem model3 : ∃ ρ : Fin 3 → ℝ, formula3.toProp ρ := checkModel_sound accepted3

-- Shared formulas: a constant atom, a rational model, `√2` and `2^{1/3}`.
private def zeroEq : QF 1 := .atom ⟨c 0, .eq⟩
private def between : QF 1 := .and (.atom ⟨x - c 3, .gt⟩) (.atom ⟨x - c 4, .lt⟩)
private def sqrtTwo : QF 1 := .atom ⟨x * x - c 2, .eq⟩
private def cbrtTwo : QF 1 := .and (.atom ⟨x * x * x - c 2, .eq⟩) (.atom ⟨x, .gt⟩)

run_cmd elabSource (modelText "zeroEq_accepted" "zeroEq" zeroEq)
run_cmd elabSource (modelText "between_accepted" "between" between)
run_cmd elabSource (modelText "sqrtTwo_accepted" "sqrtTwo" sqrtTwo)
run_cmd elabSource (modelText "cbrtTwo_accepted" "cbrtTwo" cbrtTwo)

theorem zeroEq_model : ∃ ρ : Fin 1 → ℝ, zeroEq.toProp ρ := checkModel_sound_qf zeroEq_accepted
theorem zeroEq_model' : ∃ ρ : Fin 1 → ℝ, zeroEq.kernelBody.toProp ρ := checkModel_sound zeroEq_accepted
theorem between_model : ∃ ρ : Fin 1 → ℝ, between.toProp ρ := checkModel_sound_qf between_accepted
theorem sqrtTwo_model : ∃ ρ : Fin 1 → ℝ, sqrtTwo.toProp ρ := checkModel_sound_qf sqrtTwo_accepted
theorem cbrtTwo_model : ∃ ρ : Fin 1 → ℝ, cbrtTwo.toProp ρ := checkModel_sound_qf cbrtTwo_accepted

/-! # Refutation certificates -/

-- `HexCoverings.KernelRefutations`: kernel-checked covering certificates of `constant-false`,
-- `random3-7`, `random2-0` and `quartic` (McCallum's operator; the chain point of `quartic`
-- is algebraic, `t⁴ - 2`) and of `nullified-plane` (Collins' operator).
theorem refutation0 : ¬ ∃ ρ : Fin 2 → ℝ, rformula0.toProp ρ :=
  Covering.checkRefutationMc_sound refuted0
theorem refutation1 : ¬ ∃ ρ : Fin 3 → ℝ, rformula1.toProp ρ :=
  Covering.checkRefutationMc_sound refuted1
theorem refutation4 : ¬ ∃ ρ : Fin 2 → ℝ, rformula4.toProp ρ :=
  Covering.checkRefutationMc_sound refuted4
theorem refutation6 : ¬ ∃ ρ : Fin 2 → ℝ, rformula6.toProp ρ :=
  Covering.checkRefutationMc_sound refuted6

-- The operator-generic theorem with each operator's lifting instance.
theorem refutation0' : ¬ ∃ ρ : Fin 2 → ℝ, rformula0.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_mcCallum refuted0
theorem refutation1' : ¬ ∃ ρ : Fin 3 → ℝ, rformula1.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_mcCallum refuted1
theorem refutation4' : ¬ ∃ ρ : Fin 2 → ℝ, rformula4.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_mcCallum refuted4
theorem refutation6' : ¬ ∃ ρ : Fin 2 → ℝ, rformula6.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_mcCallum refuted6
theorem refutation5 : ¬ ∃ ρ : Fin 3 → ℝ, rformula5.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_collins refuted5

private def square : QF 1 := .atom ⟨x * x, .lt⟩
-- `x² < 1 ∧ x² > 4`: four simple roots `±1`, `±2`.
private def annulus : QF 1 := .and (.atom ⟨x * x - c 1, .lt⟩) (.atom ⟨x * x - c 4, .gt⟩)
private def sumSquares : QF 2 := .atom ⟨x2 * x2 + y2 * y2, .lt⟩
private def positive : QF 1 := .atom ⟨x * x + c 1, .gt⟩
private def circle : QF 2 := .or (.atom ⟨x2 * x2 + y2 * y2 - MvPoly.C 1, .ne⟩)
  (.atom ⟨x2 - MvPoly.C 2, .lt⟩)
-- `x z + y` vanishes identically over `x = y = 0`, so McCallum's projection does not apply.
private def nullified : QF 3 := .and (.atom ⟨x3 * z3 + y3, .gt⟩)
  (.and (.atom ⟨x3, .eq⟩) (.and (.atom ⟨y3, .eq⟩) (.atom ⟨z3 - c3 1, .lt⟩)))
private def notPositive : QF 1 := QF.not positive
private def notCircle : QF 2 := QF.not circle

private def sqNonneg : QF 1 := .atom ⟨x * x, .ge⟩
private def sumSqNonneg : QF 2 := .atom ⟨x2 * x2 + y2 * y2, .ge⟩
private def negSquare : QF 1 := QF.not sqNonneg
private def negSumSquares : QF 2 := QF.not sumSqNonneg
private def shifted : QF 1 := .atom ⟨x * x - c 2 * x + c 2, .le⟩

-- The full Collins projection format `Cert`.
run_cmd elabSource (certText "annulus_cert" "annulus" annulus)
run_cmd elabSource (certText "shifted_cert" "shifted" shifted)
run_cmd elabSource (certText "negSquare_cert" "negSquare" negSquare)
run_cmd elabSource (certText "negSumSquares_cert" "negSumSquares" negSumSquares)
run_cmd elabSource (certText "square_cert" "square" square)
run_cmd elabSource (certText "sumSquares_cert" "sumSquares" sumSquares)
run_cmd elabSource (certText "notPositive_cert" "notPositive" notPositive)

theorem annulus_none : ¬ ∃ ρ : Fin 1 → ℝ, annulus.kernelBody.toProp ρ :=
  checkRefutation_sound annulus_cert
theorem square_none : ¬ ∃ ρ : Fin 1 → ℝ, square.kernelBody.toProp ρ :=
  checkRefutation_sound square_cert
theorem sumSquares_none : ¬ ∃ ρ : Fin 2 → ℝ, sumSquares.kernelBody.toProp ρ :=
  checkRefutation_sound sumSquares_cert
theorem shifted_none : ¬ ∃ ρ : Fin 1 → ℝ, shifted.kernelBody.toProp ρ :=
  checkRefutation_sound shifted_cert
theorem positive_all (ρ : Fin 1 → ℝ) : positive.toProp ρ :=
  checkRefutation_sound_not notPositive_cert ρ
theorem square_nonneg (ρ : Fin 1 → ℝ) : sqNonneg.toProp ρ :=
  checkRefutation_sound_not negSquare_cert ρ
theorem sumSquares_nonneg (ρ : Fin 2 → ℝ) : sumSqNonneg.toProp ρ :=
  checkRefutation_sound_not negSumSquares_cert ρ

-- The covering characterization, with Collins' projection and with the operator
-- `refutationAuto` chooses.
run_cmd elabSource (coverText "annulus_collins" "annulus" annulus true)
run_cmd elabSource (coverText "square_collins" "square" square true)
run_cmd elabSource (coverText "sumSquares_collins" "sumSquares" sumSquares true)
run_cmd elabSource (coverText "nullified_auto" "nullified" nullified false)
run_cmd elabSource (coverText "notPositive_collins" "notPositive" notPositive true)
run_cmd elabSource (coverText "notCircle_auto" "notCircle" notCircle false)
run_cmd elabSource (coverText "sumSquares_auto" "sumSquares" sumSquares false)
run_cmd elabSource (coverText "negSquare_collins" "negSquare" negSquare true)
run_cmd elabSource (coverText "negSumSquares_collins" "negSumSquares" negSumSquares true)
run_cmd elabSource (coverText "negSquare_auto" "negSquare" negSquare false)
run_cmd elabSource (coverText "negSumSquares_auto" "negSumSquares" negSumSquares false)

theorem annulus_none' : ¬ ∃ ρ : Fin 1 → ℝ, annulus.kernelBody.toProp ρ :=
  Covering.checkRefutation_sound annulus_collins
theorem square_none' : ¬ ∃ ρ : Fin 1 → ℝ, square.kernelBody.toProp ρ :=
  Covering.checkRefutation_sound square_collins
theorem sumSquares_none' : ¬ ∃ ρ : Fin 2 → ℝ, sumSquares.kernelBody.toProp ρ :=
  Covering.checkRefutation_sound sumSquares_collins
-- The export fell back to Collins' projection.
theorem nullified_none : ¬ ∃ ρ : Fin 3 → ℝ, nullified.kernelBody.toProp ρ :=
  Covering.checkRefutation_sound nullified_auto
theorem positive_all' (ρ : Fin 1 → ℝ) : positive.toProp ρ :=
  Covering.checkRefutation_sound_not notPositive_collins ρ
theorem circle_all (ρ : Fin 2 → ℝ) : circle.toProp ρ :=
  Covering.checkRefutationWith_sound_not notCircle_auto ρ
theorem sumSquares_none'' : ¬ ∃ ρ : Fin 2 → ℝ, sumSquares.kernelBody.toProp ρ :=
  Covering.checkRefutationMc_sound sumSquares_auto
theorem square_nonneg' (ρ : Fin 1 → ℝ) : sqNonneg.toProp ρ :=
  Covering.checkRefutation_sound_not negSquare_collins ρ
theorem sumSquares_nonneg' (ρ : Fin 2 → ℝ) : sumSqNonneg.toProp ρ :=
  Covering.checkRefutation_sound_not negSumSquares_collins ρ
theorem square_nonneg'' (ρ : Fin 1 → ℝ) : sqNonneg.toProp ρ :=
  Covering.checkRefutationWith_sound_not negSquare_auto ρ
theorem sumSquares_nonneg'' (ρ : Fin 2 → ℝ) : sumSqNonneg.toProp ρ :=
  Covering.checkRefutationWith_sound_not negSumSquares_auto ρ

-- The operator-generic theorem with Collins' lifting instance.
theorem annulus_none'' : ¬ ∃ ρ : Fin 1 → ℝ, annulus.kernelBody.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_collins annulus_collins
theorem square_none''' : ¬ ∃ ρ : Fin 1 → ℝ, square.kernelBody.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_collins square_collins
theorem sumSquares_none''' : ¬ ∃ ρ : Fin 2 → ℝ, sumSquares.kernelBody.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_collins sumSquares_collins

-- Typical for McCallum's operator: `y > x² ∧ y < x ∧ x > 2` has no point, since `x² < x`
-- forces `0 < x < 1`. The resultant `x (x - 1)` and `x - 2` have simple roots, each fibre has
-- the simple roots `y = x²` and `y = x`, and the leading coefficients in `y` are `1`, so the
-- input is well oriented.
private def parabola : QF 2 := .and (.atom ⟨y2 - x2 * x2, .gt⟩)
  (.and (.atom ⟨y2 - x2, .lt⟩) (.atom ⟨x2 - MvPoly.C 2, .gt⟩))
private def notNotParabola : QF 2 := QF.not (QF.not parabola)

run_cmd elabSource (coverText "parabola_auto" "parabola" parabola false)
run_cmd elabSource (coverText "notNotParabola_auto" "notNotParabola" notNotParabola false)

theorem parabola_none : ¬ ∃ ρ : Fin 2 → ℝ, parabola.kernelBody.toProp ρ :=
  Covering.checkRefutationMc_sound parabola_auto
theorem parabola_none' : ¬ ∃ ρ : Fin 2 → ℝ, parabola.kernelBody.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_mcCallum parabola_auto
theorem parabola_never (ρ : Fin 2 → ℝ) : (QF.not parabola).toProp ρ :=
  Covering.checkRefutationWith_sound_not notNotParabola_auto ρ

-- Adversarial: `x² = 2 ∧ x > 0 ∧ 5 x < 7` is unsatisfiable only because `√2 > 7/5`, so each
-- certificate separates an irrational root from a nearby rational one.
private def close : QF 1 := .and (.atom ⟨x * x - c 2, .eq⟩)
  (.and (.atom ⟨x, .gt⟩) (.atom ⟨c 5 * x - c 7, .lt⟩))
private def notNotClose : QF 1 := QF.not (QF.not close)

run_cmd elabSource (certText "close_cert" "close" close)
run_cmd elabSource (certText "notNotClose_cert" "notNotClose" notNotClose)
run_cmd elabSource (coverText "close_collins" "close" close true)
run_cmd elabSource (coverText "notNotClose_collins" "notNotClose" notNotClose true)
run_cmd elabSource (coverText "notNotClose_auto" "notNotClose" notNotClose false)

theorem close_none : ¬ ∃ ρ : Fin 1 → ℝ, close.kernelBody.toProp ρ :=
  checkRefutation_sound close_cert
theorem close_never (ρ : Fin 1 → ℝ) : (QF.not close).toProp ρ :=
  checkRefutation_sound_not notNotClose_cert ρ
theorem close_none' : ¬ ∃ ρ : Fin 1 → ℝ, close.kernelBody.toProp ρ :=
  Covering.checkRefutation_sound close_collins
theorem close_none'' : ¬ ∃ ρ : Fin 1 → ℝ, close.kernelBody.toProp ρ :=
  Covering.checkRefutationWith_sound Covering.lifting_collins close_collins
theorem close_never' (ρ : Fin 1 → ℝ) : (QF.not close).toProp ρ :=
  Covering.checkRefutation_sound_not notNotClose_collins ρ
theorem close_never'' (ρ : Fin 1 → ℝ) : (QF.not close).toProp ρ :=
  Covering.checkRefutationWith_sound_not notNotClose_auto ρ

/-! # Chain certificates -/

private def kList (L : List KPoly) : String := "[" ++ ", ".intercalate (L.map Literal.terms) ++ "]"

private def certLit (c : Chain.Cert) : String :=
  let steps := c.steps.map fun st => s!"⟨{Literal.terms st.h}, {kList st.next}⟩"
  s!"(⟨{Literal.terms c.h₂}, {kList c.g₃}, [{", ".intercalate steps}]⟩ : Chain.Cert)"

/-- A coefficient list without trailing zeros is its own trimming. -/
private theorem trim_self {R : Type} [Zero R] [DecidableEq R] :
    ∀ l : List R, (∀ a, l.getLast? = some a → a ≠ 0) → DensePoly.trimTrailingZerosList l = l
  | [], _ => rfl
  | a :: as, h => by
    have ih := trim_self as fun b hb => h b (by
      cases as with
      | nil => simp at hb
      | cons c cs => simpa [List.getLast?_cons_cons] using hb)
    rw [DensePoly.trimTrailingZerosList_cons, ih]
    split
    · rename_i h'
      obtain ⟨has, ha⟩ := h'
      exact absurd ha (h a (by simp [has]))
    · rfl

/-- The coefficient lists of `Fp L` are `L`, for canonical entries and a nonzero last entry:
both checked by `decide +kernel` on literal lists. -/
private theorem coeffLists_Fp {L : List KPoly}
    (hc : L.all (MvPoly.Kernel.isCanonical 1) = true)
    (hl : (L.getLast?.all fun p => !p.isEmpty) = true) :
    Chain.coeffLists (Chain.Fp (k := 1) L) = L := by
  have hcan : ∀ p ∈ L, MvPoly.Kernel.Canonical 1 p := fun p hp =>
    MvPoly.Kernel.isCanonical_iff.mp (List.all_eq_true.mp hc p hp)
  have htrim : DensePoly.trimTrailingZerosList (Chain.dl (k := 1) L) = Chain.dl (k := 1) L := by
    apply trim_self
    intro a ha h0
    simp only [Chain.dl, List.getLast?_map, Option.map_eq_some_iff] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    have hz := (MvPoly.Kernel.isZero_iff (hcan p (List.mem_of_getLast? hp))).mpr h0
    cases p with
    | nil => simp [hp] at hl
    | cons _ _ => simp [MvPoly.Kernel.isZero] at hz
  simp only [Chain.coeffLists, Chain.Fp, DensePoly.ofList, DensePoly.ofCoeffs,
    DensePoly.trimTrailingZeros, List.toList_toArray, htrim]
  simp only [Chain.dl, List.map_map]
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun p hp => MvPoly.Kernel.toList_denote (hcan p hp)

/-- `theorem name : denote r = psc v w (deg v) (deg w) 0` by `Chain.check_sound`, for
`v = Fp f`, `w = Fp g` with the coefficient lists `f`, `g` of the given polynomials printed
as literals, and the certificate `Chain.produce` printed as a literal: the kernel checks
`coeffLists v = f`, `coeffLists w = g` (`coeffLists_Fp`) and the certificate on literal data. -/
private def chainText (name : String) (v w : DensePoly (RealFormula.Poly 1)) :
    Except String String :=
  let f := Chain.coeffLists v
  let g := Chain.coeffLists w
  let c := Chain.produce v w
  let fp := s!"(Chain.Fp (k := 1) {kList f})"
  let gp := s!"(Chain.Fp (k := 1) {kList g})"
  match Chain.check 1 f g c with
  | some r => .ok (s!"theorem {name} : (MvPoly.Kernel.denote {Literal.terms r} : RealFormula.Poly 1) = " ++
      s!"Poly.psc {fp} {gp} {fp}.natDegree {gp}.natDegree 0 := " ++
      s!"Chain.check_sound (c := {certLit c}) (by " ++
      s!"rw [coeffLists_Fp (L := {kList f}) (by decide +kernel) (by decide +kernel), " ++
      s!"coeffLists_Fp (L := {kList g}) (by decide +kernel) (by decide +kernel)]; decide +kernel)")
  | none => .error s!"no chain certificate for {name}"

private def b : RealFormula.Poly 1 := MvPoly.X 0

-- Coefficient lists, lowest degree first, of polynomials in `x` over `ℤ[b]`.
private def sqPlusB : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b, 0, 1]
private def sqBxMinusOne : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [-1, b, 1]
private def cubic1 : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b * b - 1, 0, b, 1]
private def cubic2 : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [b, 1, b, 1]
private def sqBxPlusOne : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [1, b, 1]
private def xMinusB : DensePoly (RealFormula.Poly 1) := DensePoly.ofList [-b, 1]

-- Typical `x² + b` against `x² + b x - 1`; edge `x² + b` against the linear `x - b`;
-- adversarial a cubic against a quadratic, and a cubic against a quadratic whose first
-- pseudo-remainder step leaves a constant.
run_cmd elabSource (chainText "chain0" sqPlusB sqBxMinusOne)
run_cmd elabSource (chainText "chain3" sqPlusB xMinusB)
run_cmd elabSource (chainText "chain1" cubic1 sqBxMinusOne)
run_cmd elabSource (chainText "chain2" cubic2 sqBxPlusOne)

/-- The resultant an accepted chain certificate returns, as a polynomial in `b`. -/
private def chainRes (v w : DensePoly (RealFormula.Poly 1)) : Option (RealFormula.Poly 1) :=
  (Chain.check 1 (Chain.coeffLists v) (Chain.coeffLists w) (Chain.produce v w)).map
    MvPoly.Kernel.denote

-- The returned resultants, by hand. With `f = x² + b` monic, `Res(f, g)` is the product of `g`
-- over the roots `α` of `f`. For `g = x² + b x - 1`, `g(α) = b α - (1 + b)`, so the product is
-- `b² f((1 + b) / b) = b³ + b² + 2 b + 1`; for `g = x - b` it is `f(b) = b² + b`.
#guard chainRes sqPlusB sqBxMinusOne == some (b * b * b + b * b + 2 * b + 1)
#guard chainRes sqPlusB xMinusB == some (b * b + b)

/-! # The `nra` tactic -/

-- Goals that several cases share: run through `nra`, the entry point and its budgets.
private abbrev amGmGoal : Prop := ∀ x y : ℝ, x * x + y * y ≥ 2 * x * y
private abbrev circleBoundGoal : Prop := ∀ x y : ℝ, x * x + y * y = 1 → x < 2
private abbrev sqrtTwoGoal : Prop := ∃ x : ℝ, x * x = 2
private abbrev hugeGoal : Prop := ∃ x y : ℝ, x ^ 10000000000 + y < 0

theorem amGm : amGmGoal := by unfold amGmGoal; nra

theorem unitCircle : ∀ x y : ℝ, x * x + y * y = 1 → x * y ≤ 1 := by nra

theorem cubeOrder : ∀ x y : ℝ, x < y → x * x * x < y * y * y := by nra

theorem goldenRatio : ∃ x : ℝ, x * x = x + 1 ∧ x > 1 := by nra

theorem circleLine : ∃ x y : ℝ, x * x + y * y = 2 ∧ x = y ∧ x > 0 := by nra

theorem closed : (2 : ℝ) * 3 > 5 := by nra

theorem context (x : ℝ) (hx : 1 < x) (y : ℝ) (hy : x < y) : x * x < y * y := by nra

theorem circle_bound : circleBoundGoal := by unfold circleBoundGoal; nra

theorem two_circles : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 := by nra

-- The theorems mean what they say.
example (a b : ℝ) : 2 * a * b ≤ a * a + b * b := amGm a b
example : (2 : ℝ) * 2 * 2 < 3 * 3 * 3 := cubeOrder 2 3 (by norm_num)
example : ∃ x : ℝ, x * x = x + 1 := goldenRatio.imp fun _ h => h.1

-- The existential predicate need not be a syntactic `fun`.
example : ∃ x : ℝ, 0 < x := by nra
example : Exists (LT.lt (0 : ℝ)) := by nra
example : ∃ x : ℝ, Exists (LT.lt x) := by nra

example : ∀ x : ℝ, x * x + 1 > 0 := by nra

example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by nra

example : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by nra

example : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra

-- Real variables and hypotheses of the local context.
example (x : ℝ) : x * x + 1 > 0 := by nra

example (x : ℝ) (hx : x > 0) : x * x * x > 0 := by nra

example : ∀ x : ℝ, x > 1 → x * x > 1 := by
  intro x hx
  nra

example (x : ℝ) (hx : x * x = 1) : ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by nra

-- `x` is deliberately unused: the test covers a context variable the goal ignores.
example (x : ℝ) : ∃ y : ℝ, y * y = 2 := by nra

example (h : (1 : ℝ) < 0) : (2 : ℝ) < 0 := by nra

-- A hypothesis about another type is ignored, without dropping a real one.
-- `hn` is deliberately unused: the test covers a hypothesis `nra` must ignore.
example (n : Nat) (hn : n = 0) (x : ℝ) (hx : x * x < 0) : x > 5 := by nra

/-- error: nra: an existential goal may not mention real variables of the local context -/
#guard_msgs in
example (x : ℝ) : ∃ y : ℝ, y > x := by nra

-- A negated existential is read as the universal of the negated body, also under a
-- universal block.
example : ¬ ∃ x : ℝ, x * x < 0 := by nra
example : ∀ y : ℝ, ¬ ∃ x : ℝ, x * x + y * y < 0 := by nra
example : ¬ ∃ x y : ℝ, x * x + y * y = 1 ∧ x > 1 := by nra

-- False goals, with every hypothesis used, are reported as false.
/--
error: nra: the goal is false; the search found a counterexample: x = -1, y = -2
-/
#guard_msgs in
example : ∀ x y : ℝ, x * y ≤ x * x := by nra

-- The reported counterexample falsifies the goal.
example : ¬ ((-1 : ℝ) * -2 ≤ -1 * -1) := by norm_num

-- Both hypotheses are supported and reify. With the negated goal they leave only `x = 2`;
-- without `hp` the counterexample `x = -2` also remains, and without `hx` every `x ≥ 2`. A
-- false verdict cannot show that a hypothesis was used, since dropping one only adds
-- counterexamples; the goals proved above that need their hypotheses are that check.
/-- error: nra: the goal is false; the search found a counterexample: x = 2 -/
#guard_msgs in
example (x : ℝ) (hx : x * x = 4) (hp : x > 0) : x * x < 4 := by nra

-- The printed point satisfies both hypotheses and falsifies the goal.
example : (2 : ℝ) * 2 = 4 ∧ (2 : ℝ) > 0 ∧ ¬ ((2 : ℝ) * 2 < 4) := by norm_num

/-- error: nra: the goal is false; the search found a counterexample: x = 0 -/
#guard_msgs in
example : ∀ x : ℝ, x * x > 0 := by nra

/-- error: nra: the goal is false; the formula has no real solution -/
#guard_msgs in
example : ∃ x y : ℝ, x * x + y * y < 0 ∨ x * x + 1 = 0 := by nra

/-- error: nra: the goal is false; the formula has no real solution -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by nra

-- An irrational coordinate is printed to six decimal places: the only real root of `x³ = 2`
-- is `2^{1/3} = 1.2599210…`.
/-- error: nra: the goal is false; the search found a counterexample: x ≈ 1.259921 -/
#guard_msgs in
example : ¬ ∃ x : ℝ, x * x * x = 2 := by nra

-- The only real root of `x³ = 2^901` is the irrational `2^{300} · 2^{1/3}`; its generator is
-- too large to approximate.
/-- error: nra: the goal is false; the search found a counterexample: x is irrational -/
#guard_msgs in
example : ¬ ∃ x : ℝ, x * x * x = 2 ^ 901 := by nra

-- With a hypothesis dropped, the same verdict leaves the goal undecided.
/--
error: nra: could not decide the goal: without the hypotheses it did not use, the search found a counterexample: x = 0. The goal may hold under them. Not used:
h : x ≤ max x 0
  unsupported polynomial expression: `Max.max` is not a polynomial operation
    max x 0
-/
#guard_msgs in
example (x : ℝ) (h : x ≤ max x 0) : x * x > 1 := by nra

-- The goal is true under the dropped hypothesis, yet false without it.
/--
error: nra: could not decide the goal: without the hypotheses it did not use, the search found a counterexample: x = 0. The goal may hold under them. Not used:
h : 2 ≤ max x 0
  unsupported polynomial expression: `Max.max` is not a polynomial operation
    max x 0
-/
#guard_msgs in
example (x : ℝ) (h : 2 ≤ max x 0) : x * x > 1 := by nra

-- An existential goal is decided without hypotheses: with none, it has no model,
-- and every hypothesis in the context is named as unused.
/--
error: nra: could not decide the goal: without the hypotheses it did not use, the formula has no real solution. The goal may hold under them. Not used:
h₁ : x ≤ max x 0
  an existential goal is decided without hypotheses
h₂ : min x 1 ≤ 1
  an existential goal is decided without hypotheses
-/
#guard_msgs in
example (x : ℝ) (h₁ : x ≤ max x 0) (h₂ : min x 1 ≤ 1) : ∃ y : ℝ, y * y < -1 := by nra

-- The covering of `x₀` has no stored projection.
example : ∀ x : ℝ, x * x * x * x * x * x + 2 > 0 := by nra

-- The model is the irrational root of a quintic; the atom's sign there is computed in the
-- root's number field.
set_option maxHeartbeats 10000 in
example : ∃ x : ℝ, x ^ 5 - x - 1 = 0 := by nra

-- A projection factor of degree 12 has no real roots; its Sturm count skips its complex
-- root isolation.
set_option maxHeartbeats 10000 in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by nra

/-! ## The entry point and the export guards -/

-- The entry point closes goals with the default budget.
example : amGmGoal := by
  unfold amGmGoal
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) {}
example : sqrtTwoGoal := by
  unfold sqrtTwoGoal
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) {}

-- An export that stops at one of its uninterruptible-evaluation guards names the guard and its
-- value. Front ends set the guards through the entry point.
/--
error: nra: failed: model export failed: sample field degree (uninterruptible-evaluation guard) exportDegree = 1 exceeded: a sample coordinate has degree 2
-/
#guard_msgs in
example : sqrtTwoGoal := by
  unfold sqrtTwoGoal
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) { exportDegree := 1 }

/--
error: nra: failed: model export failed: isolation precision (uninterruptible-evaluation guard) exportFuel = 0 exhausted: isolating a sample's primitive element
-/
#guard_msgs in
example : sqrtTwoGoal := by
  unfold sqrtTwoGoal
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) { exportFuel := 0 }

/--
error: nra: failed: refutation export failed: isolation precision (uninterruptible-evaluation guard) exportFuel = 0 exhausted: bracketing a sample coordinate
-/
#guard_msgs in
example : circleBoundGoal := by
  unfold circleBoundGoal
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) { exportFuel := 0 }

-- A failed entry-point call leaves the goal unassigned (`commitIfNoEx`), and a later call
-- closes it.
example : sqrtTwoGoal := by
  unfold sqrtTwoGoal
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let failed ← (do
      try
        Hex.Coverings.Tactic.nra goal { exportFuel := 0 }
        pure false
      catch _ => pure true : Lean.Meta.MetaM Bool)
    unless failed do throwError "the call with exportFuel 0 did not fail"
    if ← goal.isAssigned then throwError "the failed call assigned the goal"
    Hex.Coverings.Tactic.nra goal

-- A front end may retry a goal from a saved state after the entry point failed on it: here the
-- first attempt stops at its first heartbeat check.
example : ∀ x y : ℝ, x * y = 1 → x * x + y * y ≥ 2 := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let saved ← Lean.Elab.Tactic.saveState
    let stopped ← Lean.tryCatchRuntimeEx
      (do
        withTheReader Lean.Core.Context (fun ctx => { ctx with maxHeartbeats := 1 })
          (Hex.Coverings.Tactic.nra goal)
        pure false)
      fun ex => do
        unless ex.isMaxHeartbeat do throw ex
        saved.restore
        pure true
    unless stopped do throwError "the first attempt did not stop at the heartbeat limit"
    Hex.Coverings.Tactic.nra goal

/-! ## Search limits -/

-- No budget refuses a literal exponent: the search on `a ^ 2025` runs until
-- `maxHeartbeats`. The statement itself trips a core linter.
/--
error: (deterministic) timeout at `whnf`, maximum number of heartbeats (20000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
set_option linter.constructorNameAsVariable false in
example : ∀ a : ℝ, a ^ 2025 < 1 → a > 2 → a < 0 := by nra

open Lean Meta Elab Term in
/-- `∀ x : ℝ, 0 < s` where `s` squares `x * x + 1` repeatedly, sharing each
square: `d` distinct products, an unshared tree of about `2 ^ d` of them. -/
elab "dag_goal% " d:num : term => do
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
    let mut s ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, x], one]
    for _ in [0:d.getNat] do
      s ← mkAppM ``HMul.hMul #[s, s]
    let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    mkForallFVars #[x] (← mkAppM ``LT.lt #[zero, s])

example : dag_goal% 2 := by nra

-- Sixty nested squarings expand to `2 ^ 60 + 1` monomials, so no method can decide the goal
-- by expansion. The ring reifier walks the unshared tree, polling `Core.checkSystem`, so the
-- goal fails at `maxHeartbeats`.
/--
error: (deterministic) timeout at `«hex-reflect reifier»`, maximum number of heartbeats (2000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : dag_goal% 60 := by nra

/-! ## The projection-coefficients guard

A projection can raise degrees far above its input's, `Res_x(x - z^a, y - x^b) = ±(y - z^(ab))`,
so `nra` also compares every raw projection with `Hex.Reflect.denseLimit` before it is factored
(`Budget.projectionSize`). These cases run the compiled search with a small limit: a tactic run
needs `maxHeartbeats` of at least 3000 to reach a projection, which puts the limit at `3 · 10^6`
or more. Each pair pins both sides of the boundary: the largest raw projection polynomial has
`M` dense coefficients, so a limit of `M - 1` declines and `M` decides. -/

section ProjectionGuard

private def gpoly {n : Nat} (ts : List (List Nat × Int)) : RealFormula.Poly n :=
  MvPoly.ofTerms (ts.filterMap fun (e, c) =>
    if h : e.toArray.size = n then some (⟨e.toArray, h⟩, c) else none)

/-- `x - z^a = 0 ∧ y - x^b = 0 ∧ y + 1 ≤ 0` over `(z, y, x)`, unsat for `a` even and `b` odd. -/
private def gchain (a b : Nat) : QF 3 :=
  .and (.atom ⟨gpoly [([0, 0, 1], 1), ([a, 0, 0], -1)], .eq⟩)
    (.and (.atom ⟨gpoly [([0, 1, 0], 1), ([0, 0, b], -1)], .eq⟩)
      (.atom ⟨gpoly [([0, 1, 0], 1), ([0, 0, 0], 1)], .le⟩))

/-- `w - z^a = 0 ∧ x - w^b = 0 ∧ y - x^c = 0 ∧ y + 1 ≤ 0` over `(z, y, x, w)`. -/
private def gchain3 (a b c : Nat) : QF 4 :=
  .and (.atom ⟨gpoly [([0, 0, 0, 1], 1), ([a, 0, 0, 0], -1)], .eq⟩)
    (.and (.atom ⟨gpoly [([0, 0, 1, 0], 1), ([0, 0, 0, b], -1)], .eq⟩)
      (.and (.atom ⟨gpoly [([0, 1, 0, 0], 1), ([0, 0, c, 0], -1)], .eq⟩)
        (.atom ⟨gpoly [([0, 1, 0, 0], 1), ([0, 0, 0, 0], 1)], .le⟩)))

/-- `y^2 + (x^d + 1) y + (2 x^d + 1) < 0` over `(x, y)`: the input has `d + 1` dense
coefficients, its discriminant in `y` has `2 d + 1`. -/
private def gquad (d : Nat) : QF 2 :=
  .atom ⟨gpoly [([0, 2], 1), ([d, 1], 1), ([0, 1], 1), ([d, 0], 2), ([0, 0], 1)], .lt⟩

/-- `y^d = 2 ∧ y = x^d` over `(x, y)`: the resultant in `y` is `x^(d²) - 2`. -/
private def geis (d : Nat) : QF 2 :=
  .and (.atom ⟨gpoly [([0, d], 1), ([0, 0], -2)], .eq⟩) (.atom ⟨gpoly [([0, 1], 1), ([d, 0], -1)], .eq⟩)

/-- The outcome of the compiled search with the projection guard at `limit`. -/
private def searchAt {n : Nat} (φ : QF n) (limit : Nat) : Lean.Meta.MetaM Unit := do
  let budget : Coverings.Budget :=
    { projectionSize := limit, projectionRemedy := Reflect.denseRemedy }
  match ← (Coverings.solveEIO (← Reify.tickEIO "nra") φ budget : EIO Lean.Exception _) with
  | .sat _ => Lean.logInfo "sat"
  | .unsat _ _ => Lean.logInfo "unsat"
  | .unknown r => Lean.logInfo m!"unknown: {r}"

end ProjectionGuard

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 20, requested 21; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (gchain 4 5) 20

/-- info: unsat -/
#guard_msgs in
run_meta searchAt (gchain 4 5) 21

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (gquad 3) 6

/-- info: sat -/
#guard_msgs in
run_meta searchAt (gquad 3) 7

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 9, requested 10; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (geis 3) 9

/-- info: sat -/
#guard_msgs in
run_meta searchAt (geis 3) 10

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (gchain3 2 3 3) 6

/-- info: unsat -/
#guard_msgs in
run_meta searchAt (gchain3 2 3 3) 7

-- The tactic sets the guard to `Hex.Reflect.denseLimit` of the current `maxHeartbeats`, far above
-- the largest projection of this chain (`M = 7`), and decides it.
example : ∀ z y x : ℝ, x - z ^ 2 = 0 → y - x ^ 3 = 0 → 0 < y + 1 := by nra

/-! ## Heartbeat checks of the compiled search -/

-- `nra`'s search, through its `EIO` entry point, ticks `Core.checkSystem "nra"` on each level
-- and sample, so it stops at the heartbeat limit. Spending the budget first makes the test
-- independent of the search's cost.
/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  IO.addHeartbeats 1000000000000
  let x : Hex.RealFormula.Poly 1 := Hex.MvPoly.X 0
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.Coverings.solveEIO tick
    (.atom ⟨x * x + Hex.MvPoly.C 1, .gt⟩ : Hex.RealFormula.QF 1) : EIO Lean.Exception _)

/-- `x¹⁶ + y·x + z` and `(y + z + 1)·x² + x + 1` in `x`, over `ℤ[y, z]`. -/
private def kronF : Hex.DensePoly (Hex.RealFormula.Poly 2) :=
  Hex.DensePoly.ofList ([Hex.MvPoly.X 1, Hex.MvPoly.X 0] ++ List.replicate 14 0 ++ [1])
private def kronG : Hex.DensePoly (Hex.RealFormula.Poly 2) :=
  Hex.DensePoly.ofList [1, 1, Hex.MvPoly.X 0 + Hex.MvPoly.X 1 + 1]

-- The compiled resultant checks tick `Core.checkSystem` too: at a point of `2^28` bits, where
-- compiled `Kron.check` of `Res(x¹⁶ + y·x + z, (y + z + 1)·x² + x + 1)` takes about 19 s, the
-- ticked check stops at the heartbeat limit, as does the packed check.
/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  IO.addHeartbeats 1000000000000
  let cf := Hex.Coverings.Chain.coeffLists kronF
  let cg := Hex.Coverings.Chain.coeffLists kronG
  let c := Hex.Coverings.Chain.produce kronF kronG
  let pt := Hex.Coverings.Chain.Kron.pointFor 2 cf cg c
  let pt := { pt with W := 2 ^ 28 / (pt.vars.map Prod.snd).foldl (· * ·) 1 }
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.Coverings.Chain.Kron.checkM tick 2 pt cf cg c : EIO Lean.Exception _)

/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  IO.addHeartbeats 1000000000000
  let cf := Hex.Coverings.Chain.coeffLists kronF
  let cg := Hex.Coverings.Chain.coeffLists kronG
  let c := Hex.Coverings.Chain.produce kronF kronG
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.Coverings.Chain.checkM tick 2 cf cg c : EIO Lean.Exception _)

/-! A rational coordinate is printed exactly while its numerator and denominator bit lengths sum to
at most `printBits`, and approximately beyond. -/

#guard Hex.Coverings.Tactic.rational (-3 / 4) = "= -3/4"
#guard Hex.Coverings.Tactic.rational ((2 : Rat) ^ 32767 - 1) = "= " ++ toString ((2 : Nat) ^ 32767 - 1)
#guard Hex.Coverings.Tactic.rational ((2 : Rat) ^ 32767) =
  "≈ 2^32767 (approximately; the exact value is too large to print)"
#guard Hex.Coverings.Tactic.rational (-(2 : Rat) ^ 32769) =
  "≈ -2^32769 (approximately; the exact value is too large to print)"
#guard Hex.Coverings.Tactic.rational ((2 : Rat) ^ 20000 / 3 ^ 9000) =
  "≈ 2^5736 (approximately; the exact value is too large to print)"
#guard Hex.Coverings.Tactic.rational (1 / (2 : Rat) ^ 40000) =
  "≈ 2^-40000 (approximately; the exact value is too large to print)"

-- The real-root isolation of the covering search's lifting (`ZPoly.realAlgebraicRootsM`,
-- through hex-roots' ticked isolation driver) ticks inside a single polynomial's isolation:
-- on `x⁹³⁰ + 1`, whose pure isolation runs for minutes, it stops at the heartbeat limit.
/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  let p : Hex.ZPoly := Hex.DensePoly.ofCoeffs (#[1] ++ Array.replicate 929 0 ++ #[1])
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.ZPoly.realAlgebraicRootsM tick p : EIO Lean.Exception _)

/-! ## The dense-coefficients guard

`Poly.coeffsIn` allocates `degIn k p + 1` dense coefficients in one step, which no heartbeat
check interrupts, so `nra` declines an input past `Hex.Reflect.denseLimit` before it searches. -/

/-- `x₀ ^ e + x₁ < 0` in two coordinates. -/
private def sparseAtom (e : Nat) : Hex.RealFormula.QF 2 :=
  .atom ⟨Hex.MvPoly.ofTerms [(⟨#[e, 0], rfl⟩, 1), (⟨#[0, 1], rfl⟩, 1)], .lt⟩

#guard Hex.Coverings.denseSize (sparseAtom 10000000000) == 10000000001
#guard Hex.Coverings.denseSize (sparseAtom 3) == 4
#guard Hex.Coverings.denseSize (.atom ⟨Hex.MvPoly.C 5, .lt⟩ : Hex.RealFormula.QF 2) == 0
#guard Hex.Coverings.denseDecline? 4 "r" (sparseAtom 3) == none
#guard Hex.Coverings.denseDecline? 3 "r" (sparseAtom 3) ==
  some "dense coefficients (uninterruptible-evaluation guard) exceeded: limit 3, requested 4; r"

/-- `x₀ ^ 1999999 + x₁ ^ 2 + 1 ≤ 0`, the negation of the goal at the limit below. -/
private def nearLimit : Hex.RealFormula.QF 2 :=
  .atom ⟨Hex.MvPoly.ofTerms [(⟨#[1999999, 0], rfl⟩, 1), (⟨#[0, 2], rfl⟩, 1), (⟨#[0, 0], rfl⟩, 1)], .le⟩

/-- `x₀ ^ 3 + x₁ < 0 ∧ x₀ ^ 2 x₁ ^ 6 < 0`: the largest exponent is in the second atom's second
coordinate. -/
private def mixedAtoms : Hex.RealFormula.QF 2 :=
  .and (sparseAtom 3) (.atom ⟨Hex.MvPoly.ofTerms [(⟨#[2, 6], rfl⟩, 1)], .lt⟩)

#guard Hex.Coverings.denseSize nearLimit == 2000000
#guard Hex.Coverings.denseDecline? 2000000 "r" nearLimit == none
#guard Hex.Coverings.denseSize mixedAtoms == 7
#guard Hex.Coverings.denseDecline? 6 "r" mixedAtoms ==
  some "dense coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; r"

/--
error: nra: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
example : hugeGoal := by unfold hugeGoal; nra

-- Under `maxHeartbeats 0` the guard still declines at the default limit. On its own this
-- would also pass if the option were not read; the `maxHeartbeats 2000` case below shows that
-- it is.
/--
error: nra: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
set_option maxHeartbeats 0 in
example : hugeGoal := by unfold hugeGoal; nra

-- The limit follows `maxHeartbeats`: at 2000 (2·10⁶ in Core's units) a degree of 2·10⁶
-- declines. One degree less ends in a deterministic timeout instead of the decline message;
-- the guard matches any timeout and does not show which stage the run reached.
-- `denseDecline?` on `nearLimit` above shows that this input is within the size limit.
/--
error: nra: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 2000000, requested 2000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : ∀ x y : ℝ, x ^ 2000000 + y ^ 2 + 1 > 0 := by nra

/-- error: (deterministic) timeout -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 2000 in
example : ∀ x y : ℝ, x ^ 1999999 + y ^ 2 + 1 > 0 := by nra

-- The same shape below the limit runs.
example : ∃ x y : ℝ, x ^ 3 + y < 0 := by nra

/-! The resultant of the projection charges its big-integer work: with 4000-bit
coefficients the charged run through the tactics' tick costs about 27000 raw
heartbeats, the same run with the uncharged fallback instance about 4000. -/

/-- Run `x` with a fresh budget of `n` heartbeats (in thousands), as `maxHeartbeats n` would
give a tactic. -/
private def withBudget {α : Type} (n : Nat) (x : Lean.Meta.MetaM α) : Lean.Meta.MetaM α := do
  let h ← IO.getNumHeartbeats
  withTheReader Lean.Core.Context
    (fun c => { c with maxHeartbeats := n * 1000, initHeartbeats := h }) x

/-- The resultant in `x₀` of two bivariate polynomials with 4000-bit coefficients, through
`Hex.Coverings.Poly.resultantM` with the tactics' tick and a budget of `n` thousand heartbeats;
with `forced` the uncharged fallback `Hex.instChargeNone` is used instead of the instance the
tick's monad provides. -/
private def bigResultant (forced : Bool) (n : Nat) : Lean.Meta.MetaM Nat := do
  let x : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 0
  let y : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 1
  let c : Int → Hex.RealFormula.Poly 2 := Hex.MvPoly.C
  let b : Int := 2 ^ 4000 + 12345
  let f := x * x * x * x * x + c b * x * x * y + c (b + 7) * y * y * x + c 3 * y + c (5 * b)
  let g := x * x * x * x + c (b - 11) * x * y * y + c 2 * x * y + c (b + 1)
  let f' := Hex.Coverings.Poly.toDense 0 f
  let g' := Hex.Coverings.Poly.toDense 0 g
  withBudget n do
    let tick ← Hex.RealFormula.Reify.tickEIO "nra"
    let r : Hex.RealFormula.Poly 2 ← if forced then
        letI : Hex.MonadCharge (EIO Lean.Exception) := Hex.instChargeNone
        (Hex.Coverings.Poly.resultantM tick f' g' : EIO Lean.Exception _)
      else (Hex.Coverings.Poly.resultantM tick f' g' : EIO Lean.Exception _)
    return r.terms.size

/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (10) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_meta discard (bigResultant false 10)

/-- info: 12 -/
#guard_msgs in
run_meta Lean.logInfo m!"{← bigResultant true 10}"

/-- info: 12 -/
#guard_msgs in
run_meta Lean.logInfo m!"{← bigResultant false 60}"

/-! # Fallback reads of `bx` -/

-- `bx k y` reads the first `k` entries of `y`, and `0` past its end. `ofFn_bx`: typical a
-- proper prefix, edge `k = 0`, adversarial `k` equal to the length.
example : List.ofFn (bx 2 [(1 : ℝ), 2, 3]) = [1, 2] := by
  rw [ofFn_bx (by simp)]
  simp
example : List.ofFn (bx 0 [(1 : ℝ), 2]) = [] := by
  rw [ofFn_bx (by simp)]
  simp
example : List.ofFn (bx 3 [(1 : ℝ), 2, 3]) = [1, 2, 3] := by
  rw [ofFn_bx (by simp)]
  simp
-- `bx`: typical a read inside the list, edge a read of the empty list, adversarial `k` past
-- the length, where the prefix is padded with the fallback `0`.
example : bx 2 [(1 : ℝ), 5] 1 = 5 := by simp [bx]
example : bx 1 ([] : List ℝ) 0 = 0 := by simp [bx]
example : List.ofFn (bx 3 [(1 : ℝ), 2]) = [1, 2, 0] := by simp [bx, List.ofFn_succ]

/-! # Axioms -/

/-- info: 'HexCoveringsTheory.checkModel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkModel_sound
/-- info: 'HexCoveringsTheory.checkRefutation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkRefutation_sound
/-- info: 'HexCoveringsTheory.Covering.checkRefutation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Covering.checkRefutation_sound
/-- info: 'HexCoveringsTheory.checkModel_sound_qf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkModel_sound_qf
/-- info: 'HexCoveringsTheory.checkRefutation_sound_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkRefutation_sound_not
/-- info: 'HexCoveringsTheory.Covering.checkRefutation_sound_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Covering.checkRefutation_sound_not
/-- info: 'Hex.Coverings.Chain.check_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hex.Coverings.Chain.check_start
/-- info: 'Hex.Coverings.Chain.start_psc'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hex.Coverings.Chain.start_psc'
/-- info: 'HexCoveringsTheory.Covering.checkRefutationMc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Covering.checkRefutationMc_sound
/-- info: 'HexCoveringsTheory.Covering.checkRefutationWith_sound_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Covering.checkRefutationWith_sound_not
/-- info: 'Hex.Coverings.Chain.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hex.Coverings.Chain.check_sound
/-- info: 'HexCoveringsTheory.Conformance.chain1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain1
/-- info: 'HexCoveringsTheory.Conformance.circle_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circle_all
/-- info: 'HexCoveringsTheory.Conformance.unitCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unitCircle
/-- info: 'HexCoveringsTheory.Conformance.goldenRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goldenRatio
/-- info: 'HexCoveringsTheory.Conformance.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context

/-- info: 'HexCoveringsTheory.Covering.checkRefutationWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.Covering.checkRefutationWith_sound
/-- info: 'HexCoveringsTheory.Covering.lifting_collins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.Covering.lifting_collins
/-- info: 'HexCoveringsTheory.Covering.lifting_mcCallum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.Covering.lifting_mcCallum
/-- info: 'HexCoveringsTheory.projection_signInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.projection_signInvariant
/-- info: 'HexCoveringsTheory.PathGood.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.PathGood.snoc
/-- info: 'HexCoveringsTheory.child_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.child_valid
/-- info: 'HexCoveringsTheory.child_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.child_good
/-- info: 'HexCoveringsTheory.child_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.child_nonempty
/-- info: 'HexCoveringsTheory.exists_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.exists_assigned
/-- info: 'HexCoveringsTheory.Covering.chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.Covering.chain_bound
/-- info: 'HexCoveringsTheory.bound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.bound_eq
/-- info: 'HexCoveringsTheory.Covering.bound_eq_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.Covering.bound_eq_root
/-- info: 'HexCoveringsTheory.Covering.chainBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.Covering.chainBound_eq
/-- info: 'HexCoveringsTheory.ofFn_bx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.ofFn_bx
/-- info: 'HexCoveringsTheory.mcProjection_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexCoveringsTheory.mcProjection_certs
/-- info: 'HexCoveringsTheory.Conformance.close_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_never
/-- info: 'HexCoveringsTheory.Conformance.refutation6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refutation6
/-- info: 'HexCoveringsTheory.Conformance.circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circle_bound
/-- info: 'HexCoveringsTheory.Conformance.two_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_circles

end HexCoveringsTheory.Conformance
