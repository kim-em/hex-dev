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
public import HexGroebnerTheory.Reference
public import HexGroebnerTheory.LasVegas
public import HexGroebnerTheory.Reuse
public import HexGroebnerTheory.Adapter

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
/-
Known exception, pinned so that it fails closed. The `HexGF2Theory` field
instance on `GF2n` rests on carry-less multiplication laws in `HexGF2.Clmul`
(and `HexGF2.Multiply.Coeff`) proved by `bv_decide`, so `Presentation.gf2n`
inherits its native reduction axioms. This guard records exactly that set: any
further axiom fails it, and so does PR #11078, which replaces
those `bv_decide` proofs by kernel proofs. When that lands, replace the
expected message below with `[propext, Classical.choice, Quot.sound]` and delete
this note; do not widen it.
-/
/-- info: 'HexGroebnerTheory.Presentation.gf2n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.HexGF2.Clmul.0.Hex.clmulAccumulateBit_xor_left._native.bv_decide.ax_1_12,
 _private.HexGF2.Clmul.0.Hex.clmulAccumulateBit_xor_left._native.bv_decide.ax_1_7,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_102,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_107,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_112,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_117,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_12,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_122,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_127,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_132,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_137,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_142,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_147,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_152,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_157,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_162,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_167,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_17,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_172,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_177,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_182,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_187,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_192,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_197,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_202,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_207,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_212,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_217,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_22,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_222,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_227,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_232,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_237,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_242,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_247,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_252,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_257,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_262,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_267,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_27,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_272,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_277,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_282,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_287,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_292,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_297,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_302,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_307,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_312,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_317,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_32,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_322,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_37,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_42,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_47,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_52,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_57,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_62,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_67,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_72,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_77,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_82,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_87,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_92,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_fst._native.bv_decide.ax_1_97,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_102,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_107,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_112,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_117,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_12,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_122,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_127,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_132,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_137,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_142,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_147,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_152,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_157,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_162,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_167,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_17,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_172,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_177,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_182,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_187,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_192,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_197,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_202,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_207,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_212,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_217,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_22,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_222,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_227,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_232,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_237,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_242,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_247,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_252,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_257,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_262,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_267,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_27,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_272,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_277,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_282,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_287,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_292,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_297,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_302,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_307,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_312,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_317,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_32,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_322,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_327,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_37,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_42,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_47,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_52,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_57,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_62,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_67,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_72,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_77,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_82,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_87,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_92,
 _private.HexGF2.Clmul.0.Hex.pureClmul_oneHot_left_snd._native.bv_decide.ax_1_97,
 _private.HexGF2.Clmul.0.Hex.wordBitFold_eq._native.bv_decide.ax_1_9,
 _private.HexGF2.Clmul.0.Hex.xorPair_assoc._native.bv_decide.ax_1_11,
 _private.HexGF2.Clmul.0.Hex.xorPair_assoc._native.bv_decide.ax_1_6,
 _private.HexGF2.Multiply.Coeff.0.Hex.GF2Poly.xorWordList_oneHotBitWords_eq._native.bv_decide.ax_1_10] -/
#guard_msgs in #print axioms HexGroebnerTheory.Presentation.gf2n
/-- info: 'HexGroebnerTheory.Adapter.basisWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Adapter.basisWith_sound
/-- info: 'HexGroebnerTheory.Adapter.divideWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Adapter.divideWith_sound
/-- info: 'HexGroebnerTheory.Adapter.memberWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Adapter.memberWith_sound
