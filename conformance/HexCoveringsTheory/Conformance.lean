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
theorem surface and the tactic built on it.
Mode: always (core).
Covered operations:
- `nra` on universal goals (a refutation of the negation), on existential goals
  (a model), with hypotheses from the local context, and through the entry point
  `Hex.Coverings.Tactic.nra goal budget`.
- `checkModel_sound` and `checkModel_sound_qf`.
- `checkRefutation_sound` and `checkRefutation_sound_not` (the `Cert` format).
- `Covering.checkRefutation_sound`, `Covering.checkRefutationMc_sound`,
  `Covering.checkRefutation_sound_not` and `Covering.checkRefutationWith_sound_not`.
- `Hex.Coverings.Chain.check_sound`.
Covered properties:
- Each soundness theorem, applied to a certificate the kernel accepts, gives the
  real statement: a point satisfying the formula, no point satisfying it, or the
  formula at every point; an accepted chain certificate gives the resultant.
- A goal proved by `nra` means what it says: its theorem instantiates to the
  expected real facts.
- `nra` reports a counterexample or the absence of a model as a false goal only
  when it used every hypothesis; otherwise it leaves the goal undecided and
  names each hypothesis it did not use, including when the goal is true under
  them.
- Every soundness theorem listed above, and the audited theorems below (among
  them proofs `nra` emitted), depend only on `propext`, `Classical.choice` and
  `Quot.sound`.
Covered edge cases:
- Rational models and irrational models of degree two to four; one to three
  variables; a closed goal; a refutation that falls back to Collins' projection
  because a member vanishes identically over a cell; chain certificates of a
  quadratic pair and of two cubic-quadratic pairs; an unsupported hypothesis,
  alone or with a second, including one under which the goal holds; a
  hypothesis of another type; and a search limit.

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

-- Shared formulas: a rational model, `√2` and `2^{1/3}`.
private def between : QF 1 := .and (.atom ⟨x - c 3, .gt⟩) (.atom ⟨x - c 4, .lt⟩)
private def sqrtTwo : QF 1 := .atom ⟨x * x - c 2, .eq⟩
private def cbrtTwo : QF 1 := .and (.atom ⟨x * x * x - c 2, .eq⟩) (.atom ⟨x, .gt⟩)

run_cmd elabSource (modelText "between_accepted" "between" between)
run_cmd elabSource (modelText "sqrtTwo_accepted" "sqrtTwo" sqrtTwo)
run_cmd elabSource (modelText "cbrtTwo_accepted" "cbrtTwo" cbrtTwo)

theorem between_model : ∃ ρ : Fin 1 → ℝ, between.toProp ρ := checkModel_sound_qf between_accepted
theorem sqrtTwo_model : ∃ ρ : Fin 1 → ℝ, sqrtTwo.toProp ρ := checkModel_sound_qf sqrtTwo_accepted
theorem cbrtTwo_model : ∃ ρ : Fin 1 → ℝ, cbrtTwo.toProp ρ := checkModel_sound_qf cbrtTwo_accepted

/-! # Refutation certificates -/

-- `HexCoverings.KernelRefutations`: kernel-checked McCallum covering certificates.
theorem refutation0 : ¬ ∃ ρ : Fin 2 → ℝ, rformula0.toProp ρ :=
  Covering.checkRefutationMc_sound refuted0
theorem refutation1 : ¬ ∃ ρ : Fin 3 → ℝ, rformula1.toProp ρ :=
  Covering.checkRefutationMc_sound refuted1
theorem refutation4 : ¬ ∃ ρ : Fin 2 → ℝ, rformula4.toProp ρ :=
  Covering.checkRefutationMc_sound refuted4

private def square : QF 1 := .atom ⟨x * x, .lt⟩
private def sumSquares : QF 2 := .atom ⟨x2 * x2 + y2 * y2, .lt⟩
private def positive : QF 1 := .atom ⟨x * x + c 1, .gt⟩
private def circle : QF 2 := .or (.atom ⟨x2 * x2 + y2 * y2 - MvPoly.C 1, .ne⟩)
  (.atom ⟨x2 - MvPoly.C 2, .lt⟩)
-- `x z + y` vanishes identically over `x = y = 0`, so McCallum's projection does not apply.
private def nullified : QF 3 := .and (.atom ⟨x3 * z3 + y3, .gt⟩)
  (.and (.atom ⟨x3, .eq⟩) (.and (.atom ⟨y3, .eq⟩) (.atom ⟨z3 - c3 1, .lt⟩)))
private def notPositive : QF 1 := QF.not positive
private def notCircle : QF 2 := QF.not circle

private def negSquare : QF 1 := QF.not (.atom ⟨x * x, .ge⟩)
private def negSumSquares : QF 2 := QF.not (.atom ⟨x2 * x2 + y2 * y2, .ge⟩)
private def shifted : QF 1 := .atom ⟨x * x - c 2 * x + c 2, .le⟩

-- The full Collins projection format `Cert`.
run_cmd elabSource (certText "shifted_cert" "shifted" shifted)
run_cmd elabSource (certText "negSquare_cert" "negSquare" negSquare)
run_cmd elabSource (certText "negSumSquares_cert" "negSumSquares" negSumSquares)
run_cmd elabSource (certText "square_cert" "square" square)
run_cmd elabSource (certText "sumSquares_cert" "sumSquares" sumSquares)
run_cmd elabSource (certText "notPositive_cert" "notPositive" notPositive)

theorem square_none : ¬ ∃ ρ : Fin 1 → ℝ, square.kernelBody.toProp ρ :=
  checkRefutation_sound square_cert
theorem sumSquares_none : ¬ ∃ ρ : Fin 2 → ℝ, sumSquares.kernelBody.toProp ρ :=
  checkRefutation_sound sumSquares_cert
theorem shifted_none : ¬ ∃ ρ : Fin 1 → ℝ, shifted.kernelBody.toProp ρ :=
  checkRefutation_sound shifted_cert
theorem positive_all (ρ : Fin 1 → ℝ) : positive.toProp ρ :=
  checkRefutation_sound_not notPositive_cert ρ
theorem square_nonneg (ρ : Fin 1 → ℝ) : (QF.atom ⟨x * x, .ge⟩).toProp ρ :=
  checkRefutation_sound_not negSquare_cert ρ
theorem sumSquares_nonneg (ρ : Fin 2 → ℝ) : (QF.atom ⟨x2 * x2 + y2 * y2, .ge⟩).toProp ρ :=
  checkRefutation_sound_not negSumSquares_cert ρ

-- The covering characterization, with Collins' projection and with the operator
-- `refutationAuto` chooses.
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
theorem square_nonneg' (ρ : Fin 1 → ℝ) : (QF.atom ⟨x * x, .ge⟩).toProp ρ :=
  Covering.checkRefutation_sound_not negSquare_collins ρ
theorem sumSquares_nonneg' (ρ : Fin 2 → ℝ) : (QF.atom ⟨x2 * x2 + y2 * y2, .ge⟩).toProp ρ :=
  Covering.checkRefutation_sound_not negSumSquares_collins ρ
theorem square_nonneg'' (ρ : Fin 1 → ℝ) : (QF.atom ⟨x * x, .ge⟩).toProp ρ :=
  Covering.checkRefutationWith_sound_not negSquare_auto ρ
theorem sumSquares_nonneg'' (ρ : Fin 2 → ℝ) : (QF.atom ⟨x2 * x2 + y2 * y2, .ge⟩).toProp ρ :=
  Covering.checkRefutationWith_sound_not negSumSquares_auto ρ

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
    simp only [DensePoly.trimTrailingZerosList, ih]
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

-- `x² + b` against `x² + b x - 1`; a cubic against a quadratic; a cubic against
-- a quadratic whose first pseudo-remainder step leaves a constant.
run_cmd elabSource (chainText "chain0" (DensePoly.ofList [b, 0, 1]) (DensePoly.ofList [-1, b, 1]))
run_cmd elabSource (chainText "chain1" (DensePoly.ofList [b * b - 1, 0, b, 1])
  (DensePoly.ofList [-1, b, 1]))
run_cmd elabSource (chainText "chain2" (DensePoly.ofList [b, 1, b, 1]) (DensePoly.ofList [1, b, 1]))

/-! # The `nra` tactic -/

theorem amGm : ∀ x y : ℝ, x * x + y * y ≥ 2 * x * y := by nra

theorem unitCircle : ∀ x y : ℝ, x * x + y * y = 1 → x * y ≤ 1 := by nra

theorem cubeOrder : ∀ x y : ℝ, x < y → x * x * x < y * y * y := by nra

theorem goldenRatio : ∃ x : ℝ, x * x = x + 1 ∧ x > 1 := by nra

theorem circleLine : ∃ x y : ℝ, x * x + y * y = 2 ∧ x = y ∧ x > 0 := by nra

theorem closed : (2 : ℝ) * 3 > 5 := by nra

theorem context (x : ℝ) (hx : 1 < x) (y : ℝ) (hy : x < y) : x * x < y * y := by nra

-- The theorems mean what they say.
example : (3 : ℝ) * 4 ≤ (3 * 3 + 4 * 4) / 2 := by
  have := amGm 3 4
  linarith
example : (2 : ℝ) * 2 * 2 < 3 * 3 * 3 := cubeOrder 2 3 (by norm_num)
example : ∃ x : ℝ, x * x = x + 1 := goldenRatio.imp fun _ h => h.1

-- False goals, with every hypothesis used, are reported as false.
/-- error: nra: the goal is false; the search found a counterexample -/
#guard_msgs in
example : ∀ x y : ℝ, x * y ≤ x * x := by nra

/-- error: nra: the goal is false; the formula has no real solution -/
#guard_msgs in
example : ∃ x y : ℝ, x * x + y * y < 0 ∨ x * x + 1 = 0 := by nra

-- With a hypothesis dropped, the same verdict leaves the goal undecided.
/--
error: nra: could not decide the goal: without the hypotheses it did not use, the search found a counterexample. The goal may hold under them. Not used:
h : x ≤ max x 0
  unsupported polynomial expression: `Max.max` is not a polynomial operation
    max x 0
-/
#guard_msgs in
example (x : ℝ) (h : x ≤ max x 0) : x * x > 1 := by nra

-- The goal is true under the dropped hypothesis, yet false without it.
/--
error: nra: could not decide the goal: without the hypotheses it did not use, the search found a counterexample. The goal may hold under them. Not used:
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

-- A hypothesis about another type is ignored, without dropping a real one.
example (n : Nat) (_ : n = 3) (x : ℝ) (hx : x * x < 0) : x > 1 := by nra

-- The entry point closes goals with the default budget, and reports the limit it
-- reached.
example : ∀ x y : ℝ, x * x + y * y ≥ 2 * x * y := by
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) {}
example : ∃ x : ℝ, x * x = 2 := by
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) {}

/--
error: nra: failed: limit samplesPerLevel = 1 reached: a covering was not complete after that many samples
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y ≥ 2 * x * y := by
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) { samplesPerLevel := 1 }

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

end HexCoveringsTheory.Conformance
