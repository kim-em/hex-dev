/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Basic
public meta import HexRealCoefficients.Basic
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term

public section
namespace Hex.RCF.CertificationInputs
open RealCoefficients
open Lean Meta Qq

abbrev polynomial : ZPoly := DensePoly.ofList [-2, -7, -1, 4, 1]
abbrev square : DyadicSquare := ⟨Dyadic.ofInt 2909722875 >>> (31 : Int), 0, 26⟩

run_meta do
  unless HexBerlekampZassenhaus.FactorTactic.searchWitness polynomial |>.isNone do
    throwError "expected the free witness search to decline"

#guard (QuadraticNormCertificate.certify? polynomial).isNone
#guard (certifyIrreducible? polynomial).isSome

example : Decidable.decide (Nat.Prime 11) = true := by decide +kernel
example : Decidable.decide (Nat.Prime 5) = true := by decide +kernel

local elab "quartic_certificate" : term => do
  let p : ZPoly := DensePoly.ofList [-2, -7, -1, 4, 1]
  let some cert := certifyIrreducible? p | throwError "no quartic certificate"
  return CertificateSyntax.reifyCertificate cert

@[expose] def certificate : ZPolyIrreducibilityCertificate := quartic_certificate
#guard HexBerlekampZassenhausTheory.checkMultiPrimeCert polynomial certificate
example : certificate.perPrime.all (fun d => Decidable.decide (_root_.Nat.Prime d.p)) = true :=
  by cbv
example : Decidable.decide (polynomial.content = 1) = true := by decide +kernel
example : checkIrreducibleCertLinear polynomial certificate = true := by cbv

example : HexBerlekampZassenhausTheory.checkMultiPrimeCert polynomial certificate = true :=
  by cbv

local elab "quartic_irreducibility" : term => do
  let p : ZPoly := DensePoly.ofList [-2, -7, -1, 4, 1]
  let some cert := certifyIrreducible? p | throwError "no quartic certificate"
  HexBerlekampZassenhausTheory.FactorTactic.zpolyIrredProof q(polynomial) (.multi cert)

theorem irreducible : polynomial.Irreducible := by
  exact quartic_irreducibility
theorem checked : polynomial.CheckedIrreducible :=
  .ofIsIrreducible ((ZPoly.isIrreducible_iff polynomial).mpr irreducible) (by decide)
theorem squarefree : HasOnlySimpleRoots polynomial := by
  let : polynomial.CheckedIrreducible := checked
  exact (HexRootsTheory.hasOnlySimpleRoots_iff_separable polynomial (by decide)).mpr
    (ZPoly.CheckedIrreducible.separable polynomial)

@[expose] def realAlgebraic : RealAlgebraicNumber :=
  Selected.real polynomial square (by decide) (by decide)
    (by rfl) (by decide) (by decide) checked squarefree (by decide)

@[expose] def normalizedAlgebraic : AlgebraicNumber :=
  AlgebraicNumber.ofNormalized polynomial (by rfl) (by decide) (by decide)
    checked squarefree (Field.literalRep polynomial square (by decide) (by decide))
    (AlgebraicNumber.ofNormalized?_isSome _ _ _ _ _ _ _)

@[expose] def normalized : RealAlgebraicNumber :=
  RealAlgebraicNumber.ofAlgebraic normalizedAlgebraic (by
    apply (AlgebraicNumber.isReal_iff _).mpr
    exact (congrArg Complex.im (Selected.normalized_toComplex polynomial
      (by rfl) (by decide) (by decide) checked squarefree
      (Field.literalRep polynomial square (by decide) (by decide)) _)).trans
      (Field.literalRep_real _ _ _ _ (by decide)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem positive : ∀ x : ℝ, x ^ 2 + realAlgebraic.toReal > 0 := by rcf

end Hex.RCF.CertificationInputs

/-- info: 'Hex.RCF.CertificationInputs.irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationInputs.irreducible

/-- info: 'Hex.RCF.CertificationInputs.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationInputs.checked

/-- info: 'Hex.RCF.CertificationInputs.squarefree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RCF.CertificationInputs.squarefree

/-- info: 'Hex.RCF.CertificationInputs.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RCF.CertificationInputs.positive
