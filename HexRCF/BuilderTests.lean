/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRCF.Builder
public meta import HexRCF.Builder
public meta import HexRCF.Carrier
public meta import HexRCF.CommonRoot
public meta import HexRCF.SignMatrixCheck
public meta import HexRCF.SturmBuilder
public meta import HexRCF.Reify
public meta import HexRCF.Tick

public section

/-! Regression tests for compiled carrier and common-root preparation. -/

namespace Hex.RCF.BuilderTests

private def one : ZPoly := DensePoly.ofCoeffs #[(1 : Int)]
private def two : ZPoly := DensePoly.ofCoeffs #[(2 : Int)]
private def negTwelve : ZPoly := DensePoly.ofCoeffs #[(-12 : Int)]
private def zero : ZPoly := DensePoly.ofCoeffs #[]
private def x : ZPoly := DensePoly.ofCoeffs #[(0 : Int), 1]
private def twiceX : ZPoly := DensePoly.ofCoeffs #[(0 : Int), 2]
private def quad : ZPoly := DensePoly.ofCoeffs #[(-1 : Int), 0, 1]
private def xMinusOne : ZPoly := DensePoly.ofCoeffs #[(-1 : Int), 1]
private def xPlusOne : ZPoly := DensePoly.ofCoeffs #[(1 : Int), 1]
private def repeated : ZPoly := DensePoly.scale (-6) (xMinusOne * xMinusOne)

private def quadSentence : Sentence := .forallReal (.atom ⟨quad, .ge⟩)
private def duplicateSentence : Sentence :=
  .existsReal (.and (.atom ⟨x, .ge⟩) (.atom ⟨x, .le⟩))
private def repeatedSentence : Sentence := .forallReal (.atom ⟨repeated, .ne⟩)
private def constantSentence : Sentence := .forallReal (.atom ⟨one, .gt⟩)
private def repeatedAtoms : Sentence := .existsReal
  (.and (.atom ⟨x, .eq⟩) (.and (.atom ⟨quad, .gt⟩) (.atom ⟨x, .le⟩)))

/-! Square-free, repeated-factor, nonprimitive, and constant carrier paths. -/

#guard (buildCarrier? quadSentence).isSome
#guard (match buildCarrier? quadSentence with
    | some cert => cert.check quadSentence
    | none => false)

/- Repeated occurrences enter the product once, so `Q = x`: the carrier is
`x` and the repeated part is `1`. -/
#guard (match buildCarrier? duplicateSentence with
    | some cert =>
        DensePoly.beqCoeffs cert.carrier x &&
          DensePoly.beqCoeffs cert.repeated one &&
          cert.factorScale == 1 &&
          cert.derivScale == 1 &&
          DensePoly.beqCoeffs cert.derivPart one &&
          cert.check duplicateSentence
    | none => false)

/- Negative nonprimitive content is retained in the signed factor scale. -/
#guard (match buildCarrier? repeatedSentence with
    | some cert =>
        DensePoly.beqCoeffs cert.carrier xMinusOne &&
        DensePoly.beqCoeffs cert.repeated xMinusOne &&
          cert.factorScale == -6 &&
          cert.derivScale == 1 &&
          DensePoly.beqCoeffs cert.derivPart negTwelve &&
          cert.check repeatedSentence
    | none => false)

/- Constant-only sentences belong to the carrier-free certificate branch. -/
#guard (buildCarrier? constantSentence).isNone

example {cert : CarrierCert} (h : buildCarrier? quadSentence = some cert) :
    cert.check quadSentence = true := check_buildCarrier h

/-! Coprime, scaled, shared, and equal common-root packages. -/

#guard (match buildCommonRoot? x quad with
    | some cert =>
        DensePoly.beqCoeffs cert.gcd one &&
          cert.replay.isNone && cert.check x quad
    | none => false)

/- Clearing the rational Bezout coefficients for `2*x` and `x²-1` produces a
genuine nonunit scale. -/
#guard (match buildCommonRoot? twiceX quad with
    | some cert =>
        DensePoly.beqCoeffs cert.gcd one &&
          cert.scale.natAbs == 2 && cert.replay.isNone &&
          cert.check twiceX quad
    | none => false)

#guard (match buildCommonRoot? xMinusOne quad with
    | some cert =>
        DensePoly.beqCoeffs cert.gcd xMinusOne &&
          DensePoly.beqCoeffs cert.atomFactor one &&
          DensePoly.beqCoeffs cert.carrierFactor xPlusOne &&
          cert.replay.isSome && cert.check xMinusOne quad
    | none => false)

#guard (match buildCommonRoot? quad quad with
    | some cert =>
        DensePoly.beqCoeffs cert.gcd quad &&
          DensePoly.beqCoeffs cert.atomFactor one &&
          DensePoly.beqCoeffs cert.carrierFactor one &&
          cert.replay.isSome && cert.check quad quad
    | none => false)

/- The undefined rational gcd case fails before emitting any certificate. -/
#guard (buildCommonRoot? zero zero).isNone

/- Common packages are constructed once per first-occurrence-preserving
distinct atom and remain positionally aligned with the checker. -/
#guard (match buildCommonRoots? repeatedAtoms (x * quad) with
    | some [xCommon, quadCommon] =>
        DensePoly.beqCoeffs xCommon.gcd x &&
          DensePoly.beqCoeffs quadCommon.gcd quad &&
          checkCommon (x * quad) (dedupPolys repeatedAtoms.polys)
            [xCommon, quadCommon]
    | _ => false)

example {cert : CommonRootCert} (h : buildCommonRoot? xMinusOne quad = some cert) :
    cert.check xMinusOne quad = true := check_buildCommonRoot h

example {commons : List CommonRootCert}
    (h : buildCommonRoots? repeatedAtoms (x * quad) = some commons) :
    checkCommon (x * quad) (dedupPolys repeatedAtoms.polys) commons = true :=
  check_buildCommonRoots h

/-! The builders charge big-integer work in heartbeats through `MonadCharge`. The sentence
`∃ x, f(x)² = 0`, where `f` is the degree-29 polynomial of `HexPoly.ChargeTests` (coefficients
of up to 245 bits), cost about 9800 heartbeats through `build?EIO` with the tactics' tick on
Lean v4.37, and about 1400 if the squarefree decomposition falls back to the uncharged
`MonadCharge` instance; a limit of 3700, near their geometric mean, stops the first and would
pass the second. Since Lean v4.38 the runtime's own big-integer arithmetic allocates Lean
objects, and the charged build takes about 69000 heartbeats, so the passing limit is 100000. -/

/-- The degree-29 polynomial of `HexPoly.ChargeTests`, with coefficients of up to 245 bits. -/
meta def wide : ZPoly := DensePoly.ofCoeffs #[
    6277101735386680763835789423207666416102355444464034512896,
    -225975662473920507498088419235475990979684796000705242464256,
    3452405954462674420109684182764216528856295494455218982092800,
    -27343055159344381407268698727492594908541860316085334338174976,
    94079631534541724618179852927680702327938077812765833270657024,
    201844914127660259971712685745309919359583316083324377788055552,
    -3172274596766705324321602490280016395871687626857400281868533760,
    8409612484615853201380124150006711066624335512475849540912545792,
    28361234947365500653697299791706342748870330546736870459978022912,
    -210979243017953732398583820192449438606992545189686074149869453312,
    74000614703594116787259308330031812630058558965163591852649086976,
    2902553537871833544643892810608287331778019386789373095221896675328,
    -7526907221331914370153979706191199446820670675418962182740102873088,
    -20656662449469779799047173490314430536410112012632675146114153840640,
    137911645781984947978015284062039174050029540654179734840732922413056,
    -95355534624748592580824297833503317672818205538897162693135172632576,
    -1103353036222658575099313270676821322756242781970428838222267708080128,
    3027499184571633538400194970004762846378123747899121461814684855304192,
    3309313368312144984781300353970427957787785840857460913847100069904384,
    -29782490576277188881937043492093809775521481981257060838947318508027904,
    29594778142165268061623444476735722699713288380723049963262547681345536,
    165480605021034426960972119317733511478826025688284207562304225835745280,
    -560205987263185774423246348976959644929865946732832309779030365825925120,
    147995087567347273525286534798833200055859888311581727134521533768138752,
    3034487241236070725838146941460514580789463253234502991705430606936539136,
    -7901036020666055859300424284485072394094143583130023823642891200501907456,
    4520481930478563514868319441318542645895508429621882417758729019596996608,
    18769559865425719381215489869349159208470110962628701633420947623933640704,
    -45300706596023076537005735748940989913443654046660633484266569111403757568,
    14715556288427509814899806815416272297310400652085700522808493897769025536]

/-- `build?EIO` on `∃ x, wide(x)² = 0` with the tactics' tick. -/
meta def buildWide : Lean.Meta.MetaM Bool := do
  let tick ← Hex.RCF.Reify.tickEIO
  return (← (build?EIO tick (.existsReal (.atom ⟨wide * wide, .eq⟩)) : EIO Lean.Exception _)).isSome

/--
error: (deterministic) timeout at `rcf`, maximum number of heartbeats (3700) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 3700 in
run_meta discard buildWide

/-- info: true -/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta Lean.logInfo m!"{← buildWide}"

end Hex.RCF.BuilderTests
