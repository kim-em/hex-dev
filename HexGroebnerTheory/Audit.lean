/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Reduced
public import HexGroebnerTheory.Pairs
public import HexGroebnerTheory.Certificate
public import HexGroebnerTheory.CertificateOrder
public import HexGroebnerTheory.CertificateLeading
public import HexGroebnerTheory.CertificatePair
public import HexGroebnerTheory.CertificateReduction
public import HexGroebnerTheory.CertificateBasis
public import HexGroebnerTheory.CertificateCriterion

public import HexGroebnerTheory.Division
public import HexGroebnerTheory.NormalForm
public import HexGroebnerTheory.Membership
public import HexGroebnerTheory.Member
public import HexGroebnerTheory.Basis
public import HexGroebnerTheory.Termination
public import HexGroebnerTheory.Coverage
public import HexGroebnerTheory.Signature.Cover
public import HexGroebnerTheory.Reference
public import HexGroebnerTheory.LasVegas
public import HexGroebnerTheory.Reuse
public import HexGroebnerTheory.Adapter
public import HexGroebnerTheory.Staircase

/-! The mathematical bridge and independent membership checker use only Lean's
standard foundational axioms. No native success bit is a proof assumption. -/

/-- info: 'HexGroebnerTheory.buchberger_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.buchberger_iff
/-- info: 'HexGroebnerTheory.remainder_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.remainder_unique
/-- info: 'HexGroebnerTheory.reduced_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.reduced_unique
/-- info: 'HexGroebnerTheory.checkMember_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.checkMember_sound

/-- info: 'HexGroebnerTheory.spoly_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.spoly_chain
/-- info: 'HexGroebnerTheory.lcm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.lcm_lt

/-- info: 'HexGroebnerTheory.groebner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.groebner_iff
/-- info: 'HexGroebnerTheory.toMonomialOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.toMonomialOrder
/-- info: 'HexGroebnerTheory.compare_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.compare_lt
/-- info: 'HexGroebnerTheory.leading_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.leading_degree
/-- info: 'HexGroebnerTheory.leading_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.leading_coefficient
/-- info: 'HexGroebnerTheory.Certificate.compare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Certificate.compare_eq

/-- info: 'HexGroebnerTheory.Certificate.leading_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Certificate.leading_degree
/-- info: 'HexGroebnerTheory.Certificate.leading_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Certificate.leading_coefficient
/-- info: 'HexGroebnerTheory.Presentation.prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Presentation.prime
/-- info: 'HexGroebnerTheory.Presentation.primeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Presentation.primeOf

/-- info: 'HexGroebnerTheory.Certificate.sPolynomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Certificate.sPolynomial_eq

/-- info: 'HexGroebnerTheory.Certificate.checkReduction_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Certificate.checkReduction_sound

/-- info: 'HexGroebnerTheory.Certificate.checkPairs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Certificate.checkPairs_sound

/-- info: 'HexGroebnerTheory.checkBasis_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.checkBasis_sound

/-- info: 'HexGroebnerTheory.checkBasis_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.checkBasis_unique


/-- info: 'HexGroebnerTheory.divideWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.divideWith_sound
/-- info: 'HexGroebnerTheory.normalFormWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.normalFormWith_sound
/-- info: 'HexGroebnerTheory.normalForm_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.normalForm_spec
/-- info: 'HexGroebnerTheory.memberWith_member_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.memberWith_member_sound
/-- info: 'HexGroebnerTheory.memberWith_nonmember_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.memberWith_nonmember_sound

/-- info: 'HexGroebnerTheory.checkDerivation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.checkDerivation_sound

/-- info: 'HexGroebnerTheory.basisWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.basisWith_sound
/-- info: 'HexGroebnerTheory.certifyWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.certifyWith_sound
/-- info: 'HexGroebnerTheory.grows_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.grows_wf
/-- info: 'HexGroebnerTheory.extends_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.extends_wf
/-- info: 'HexGroebnerTheory.RepBelow.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.RepBelow.chain
/-- info: 'HexGroebnerTheory.RepBelow.coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.RepBelow.coprime
/-- info: 'HexGroebnerTheory.groebner_iff_repBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.groebner_iff_repBelow
/-- info: 'HexGroebnerTheory.groebner_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.groebner_of_cover
/-- info: 'HexGroebnerTheory.Reference.step_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Reference.step_wf
/-- info: 'HexGroebnerTheory.f4_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.f4_spec
/-- info: 'HexGroebnerTheory.f4_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.f4_eq
/-- info: 'HexGroebnerTheory.LasVegas.basisWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.LasVegas.basisWith_sound
/-- info: 'HexGroebnerTheory.LasVegas.resumeWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.LasVegas.resumeWith_sound
/-- info: 'HexGroebnerTheory.Trace.basisWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Trace.basisWith_sound
/-- info: 'HexGroebnerTheory.Trace.resumeWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Trace.resumeWith_sound

/-- info: 'HexGroebnerTheory.Setting.checkBasis_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Setting.checkBasis_sound
/-- info: 'HexGroebnerTheory.Presentation.gfq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Presentation.gfq
/-- info: 'HexGroebnerTheory.Presentation.gf2n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Presentation.gf2n
/-- info: 'HexGroebnerTheory.Presentation.gf2nPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Presentation.gf2nPoly
/-- info: 'HexGroebnerTheory.Adapter.basisWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Adapter.basisWith_sound
/-- info: 'HexGroebnerTheory.Adapter.divideWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Adapter.divideWith_sound
/-- info: 'HexGroebnerTheory.Adapter.memberWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Adapter.memberWith_sound
/-- info: 'HexGroebnerTheory.Signature.sigBasis_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Signature.sigBasis_of_cover
/-- info: 'HexGroebnerTheory.Signature.groebner_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Signature.groebner_of_cover
/-- info: 'HexGroebnerTheory.Macaulay.isGroebnerBasis_of_staircase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Macaulay.isGroebnerBasis_of_staircase
