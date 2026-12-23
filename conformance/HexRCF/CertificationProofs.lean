/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Basic
public import HexRealCoefficients.Fixtures
public import HexRCF.CertificationInputs
public meta import HexRealCoefficients.Basic
public meta import HexRealCoefficients.Fixtures
public meta import HexRCF.CertificationInputs
public meta import Lean.Elab.Tactic
public meta import HexRCF.ProofEvidence

public section
namespace Hex.RCF.CertificationProofs
open RealCoefficients CertificationInputs

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

theorem compound_positive : ∀ x : ℝ,
    x ^ 2 + (realAlgebraic.toReal ^ 2 + 1) > 0 := by rcf

abbrev fieldValue : RealAlgebraicNumber :=
  Coefficients.ofField realAlgebraic (realAlgebraic.toAlgebraic.toQAdjoin ^ 2 + 1)

theorem coordinate_positive : ∀ x : ℝ, x ^ 2 + fieldValue.toReal > 0 := by rcf

theorem guarded_positive : ∀ x : ℝ,
    x ^ 2 + 1 / realAlgebraic.toReal > 0 := by rcf

theorem further_root : ∃ x : ℝ,
    x ^ 2 = realAlgebraic.toReal ∧ 1 < x ∧ x < 2 := by rcf

theorem normalized_positive : ∀ x : ℝ,
    x ^ 2 + (normalized.toReal ^ 2 + 1) > 0 := by rcf

open Lean Meta Qq in
local elab "commonCertificate%" : term => do
  let p : ZPoly := DensePoly.ofList [-2, -7, -1, 4, 1]
  let degree ← mkDecideProof q(0 < polynomial.natDegree)
  CommonTactic.certify p q(polynomial) degree

open Lean Meta Qq in
local elab "wrongCommon%" : term => do
  let saved ← saveState
  let rejected ← try
    let p : ZPoly := DensePoly.ofList [-2, -7, -1, 4, 1]
    let expression : Q(ZPoly) := q(DensePoly.ofList [-3, -7, -1, 4, 1])
    let degree ← mkDecideProof q(0 < ($expression).natDegree)
    let _ ← CommonTactic.certify p expression degree
    pure false
  catch error =>
    pure ((← error.toMessageData.toString).startsWith
      "rcf: irreducibility proof has a different runtime polynomial")
  saved.restore
  unless rejected do throwError "common certificate proved the wrong polynomial"
  return q(True.intro)

example : True := wrongCommon%

theorem common_certificate : polynomial.CheckedIrreducible := commonCertificate%

abbrev cubicPolynomial : ZPoly := DensePoly.ofList [2, -4, 0, 1]
abbrev cubicSquare : DyadicSquare :=
  ⟨Dyadic.ofIntWithPrec 112416129 26, 0, 24⟩

theorem cubicChecked : cubicPolynomial.CheckedIrreducible :=
  Field.checkedIrreducible cubicPolynomial (.eisenstein 2 0)
    (by decide +kernel) (by decide)

theorem cubicSquarefree : HasOnlySimpleRoots cubicPolynomial := by
  let : cubicPolynomial.CheckedIrreducible := cubicChecked
  exact (HexRootsTheory.hasOnlySimpleRoots_iff_separable cubicPolynomial
    (by decide)).mpr (ZPoly.CheckedIrreducible.separable cubicPolynomial)

abbrev cubicRoot : RealAlgebraicNumber :=
  Selected.real cubicPolynomial cubicSquare (by decide +kernel) (by decide)
    (by rfl) (by decide) (by decide) cubicChecked cubicSquarefree (by decide +kernel)

-- This genuine degree-six compositum has a new polynomial. The first two
-- frontend certificate languages decline; the public multi-prime route succeeds.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
open Lean Meta Qq in
run_meta do
  let (_, _, quadratic) ← FieldRuntime.coefficient q(Real.sqrt 37)
  let common := QAdjoin.common #[cubicRoot.toAlgebraic, quadratic.toAlgebraic]
  let p := common.generator.p
  unless p.natDegree == 6 && p != cubicPolynomial && p != quadratic.toAlgebraic.p do
    throwError "expected a new degree-six common polynomial"
  unless (QuadraticNormCertificate.certify? p).isNone &&
      (HexBerlekampZassenhaus.FactorTactic.searchWitness p).isNone &&
      (certifyIrreducible? p).isSome do
    throwError "common polynomial did not reach the multi-prime certificate language"
  let expression : Q(ZPoly) ← FieldLiteral.zpolyExpr p
  let degree ← mkDecideProof q(0 < ($expression).natDegree)
  let proof ← CommonTactic.certify p expression degree
  addDecl (.thmDecl {
    name := `Hex.RCF.CertificationProofs.multiprime_certificate
    levelParams := [], type := ← inferType proof, value := proof })

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem common_multiprime : ∀ x : ℝ,
    x ^ 2 + cubicRoot.toReal + Real.sqrt 37 > 0 := by rcf

run_meta do
  unless ← Hex.RCF.ProofEvidence.contains `Hex.RCF.CertificationProofs.multiprime_certificate
      (·.isConstOf ``HexBerlekampZassenhausTheory.zpolyIrreducible_of_checkMultiPrimeCert) do
    throwError "explicit common-field certificate omitted the multi-prime checker"
  unless ← Hex.RCF.ProofEvidence.contains ``common_multiprime
      (·.isConstOf ``FieldCells.forall_formula) do
    throwError "common-field tactic proof omitted finite cell replay"

abbrev quadraticRoot : RealAlgebraicNumber :=
  Selected.real SquareTwo.polynomial SquareTwo.square (by decide) (by decide)
    (by rfl) (by decide) (by decide) SquareTwo.checked SquareTwo.squarefree (by decide)

-- The current certificate languages do not cover every irreducible common
-- presentation. Pin this input and its first three good-prime patterns;
-- each pattern permits a degree-two factor, so these blocks cannot certify it.
-- This producer refusal is not a reducibility claim; the automatic tactic
-- instead uses finite replay, as exercised by common_positive below.
run_meta do
  let common := QAdjoin.common #[realAlgebraic.toAlgebraic, quadraticRoot.toAlgebraic]
  let p := common.generator.p
  unless p.toArray == #[-2, -24, 169, 70, -127, -70, 6, 8, 1] && p.content == 1 do
    throwError "unexpected degree-eight common presentation"
  unless (QuadraticNormCertificate.certify? p).isNone &&
      (HexBerlekampZassenhaus.FactorTactic.searchWitness p).isNone &&
      (certifyIrreducible? p).isNone do
    throwError "expected the documented certificate-language refusal"
  let patterns : Array (Nat × Array Nat) := #[(5, #[2, 6]),
    (7, #[3, 1, 1, 3]), (11, #[2, 2, 2, 2])]
  for (prime, degrees) in patterns do
    let some candidate := smallPrimeCandidates.find? (·.m == prime) |
      throwError "missing prime candidate {prime}"
    let some data := probePrimeData? p candidate |
      throwError "missing good-prime data {prime}"
    unless data.factorsModP.map (·.natDegree) == degrees do
      throwError "unexpected factor pattern at {prime}"

-- Exercise failures without leaving failed declarations or proof admissions.
private meta def expectError (expected : String) :
    Lean.Elab.Tactic.TacticM Unit := do
  let saved ← Lean.Elab.Tactic.saveState
  let observed ← try
    Lean.Elab.Tactic.evalTactic (← `(tactic| rcf))
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  saved.restore
  unless observed == some expected do
    throwError "unexpected rcf result: {observed}"
  Lean.Elab.Tactic.evalTactic (← `(tactic| exact False.elim (by assumption)))

local elab "expect_certificate_error " message:str : tactic => expectError message.getString

example (_impossible : False) : ∀ x : ℝ, x ^ 2 + realAlgebraic.toReal < 0 := by
  expect_certificate_error "rcf: the universal sentence is false on the prepared cells"

example (_impossible : False) : ∀ x : ℝ,
    x ^ 2 + 0 / (realAlgebraic.toReal - realAlgebraic.toReal) ≥ 0 := by
  expect_certificate_error "rcf: original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf"

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem common_positive : ∀ x : ℝ,
    x ^ 2 + realAlgebraic.toReal + quadraticRoot.toReal > 0 := by rcf

-- The editable legacy environment still requests a whole-field certificate;
-- its refusal remains distinct from automatic finite replay's success above.
set_option maxRecDepth 32768 in
open Lean Meta Qq in
run_meta do
  let before := (← getEnv).constants.map₂.toList.length
  let rejected ← try
    let _ ← Coefficients.prepareField q(∀ x : ℝ,
      x^2 + realAlgebraic.toReal + quadraticRoot.toReal > 0)
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  let some message := rejected | throwError "legacy preparation unexpectedly accepted the octic"
  unless message.startsWith "rcf: no checked irreducibility witness for this common field" &&
      (message.splitOn "CheckedIrreducible").length > 1 do
    throwError "unexpected legacy preparation refusal: {message}"
  unless (← getEnv).constants.map₂.toList.length == before do
    throwError "legacy refusal retained temporary declarations"

end Hex.RCF.CertificationProofs

/-- info: 'Hex.RCF.CertificationProofs.compound_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.compound_positive

/-- info: 'Hex.RCF.CertificationProofs.coordinate_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.coordinate_positive

/-- info: 'Hex.RCF.CertificationProofs.guarded_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.guarded_positive

/-- info: 'Hex.RCF.CertificationProofs.further_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.further_root

/-- info: 'Hex.RCF.CertificationProofs.normalized_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.normalized_positive

/-- info: 'Hex.RCF.CertificationProofs.common_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.common_certificate

/-- info: 'Hex.RCF.CertificationProofs.common_multiprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.common_multiprime

/-- info: 'Hex.RCF.CertificationProofs.multiprime_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.multiprime_certificate

/-- info: 'Hex.RCF.CertificationProofs.common_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationProofs.common_positive
