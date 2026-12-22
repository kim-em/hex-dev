/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import Lean.Elab.Command
public meta import HexPoly

/-!
Heartbeat charges for big-integer work (`MonadCharge`). The rational gcd of a degree-29
polynomial with integer coefficients of up to 245 bits and its derivative spends about 0.2 s
in big-integer arithmetic. Through the charged `DensePoly.gcdM`, with `Core.checkSystem` as the
tick as in the tactics' entry points, its limb products cost about 740 heartbeats. Since Lean
v4.38 the runtime's own big-integer arithmetic allocates Lean objects, so the whole run takes
about 12700 heartbeats; a limit of 200 stops it and one of 20000 does not. The coefficients are the leading 30 of a degree-144 eliminant whose gcd runs for
about 80 s and stops at the default limit of 200000.
-/

open Lean Meta Hex

namespace HexPoly.ChargeTests

/-- Leading 30 coefficients of the degree-144 eliminant. -/
meta def coeffs : Array Int := #[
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

/-- Degree of the rational gcd of `coeffs` and its derivative, through the charged
`DensePoly.gcdM` with `Core.checkSystem` as the tick. -/
meta def gcdDegree : MetaM Nat := do
  let cs : Array Rat := coeffs.map fun c : Int => (c : Rat)
  let f : DensePoly Rat := DensePoly.ofCoeffs cs
  let df : DensePoly Rat := DensePoly.ofCoeffs
    ((List.range (cs.size - 1)).toArray.map fun i => ((i + 1 : Nat) : Rat) * cs[i + 1]!)
  return (← DensePoly.gcdM (Core.checkSystem "gcd") f df).natDegree

/--
error: (deterministic) timeout at `gcd`, maximum number of heartbeats (200) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 200 in
run_meta discard gcdDegree

/-- info: degree 0 -/
#guard_msgs in
set_option maxHeartbeats 20000 in
run_meta logInfo m!"degree {← gcdDegree}"

/-! Each elimination step of the rational long division also charges the division of the
remainder's top coefficient by the divisor's leading coefficient. Dividing a degree-1999
polynomial whose coefficients are small multiples of a rational `big` of about 400 limbs by
the constant `big` makes every quotient coefficient small, so the elimination products are
cheap and nearly all the GMP work is in the divisions. Through the charged
`DensePoly.divModM` the division takes about 670 heartbeats, of which the division charge is
about 630, so a limit of 400 stops it and one of 4000 does not. -/

/-- A rational with numerator and denominator of about 200 limbs each. -/
meta def big : Rat := ((2 : Rat) ^ 12800 + 1) / ((3 : Rat) ^ 8000 + 2)

/-- Degree of the quotient of `∑ (k + 1) big xᵏ` (`k < 2000`) by the constant `big`, through
the charged `DensePoly.divModM` with `Core.checkSystem` as the tick. -/
meta def quotDegree : MetaM Nat := do
  let p : DensePoly Rat := DensePoly.ofCoeffs
    ((List.range 2000).toArray.map fun k => ((k + 1 : Nat) : Rat) * big)
  return (← DensePoly.divModM (Core.checkSystem "divMod") p (DensePoly.ofCoeffs #[big])).1.natDegree

/--
error: (deterministic) timeout at `divMod`, maximum number of heartbeats (400) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 400 in
run_meta discard quotDegree

/-- info: degree 1999 -/
#guard_msgs in
set_option maxHeartbeats 4000 in
run_meta logInfo m!"degree {← quotDegree}"

end HexPoly.ChargeTests
