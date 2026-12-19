/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import Lean.Elab.Command
public meta import HexPolyZGcd

/-!
Heartbeat charges in the ticked integer gcd. The square-free core of the square of a degree-10
polynomial with coefficients of about 20000 bits spends about 3.6 s in GMP: through the charged
`ZPoly.sqfCoreM`, with `Core.checkSystem` as the tick as in the tactics' entry points, it costs
about 25200 heartbeats, against about 6000 under the uncharged `MonadCharge` instance. A limit
of 8000 stops it and does not stop the uncharged run; a limit of 60000 does not stop it.
-/

open Lean Meta Hex

namespace HexPolyZGcd.ChargeTests

/-- The leading 30 coefficients of the degree-144 eliminant, as in `HexPoly.ChargeTests`. -/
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

/-- The square of a degree-10 polynomial whose coefficients are those of `coeffs` scaled by
`2 ^ 20000`, so about 20000 bits. -/
meta def wideSquare : ZPoly :=
  let f : ZPoly := DensePoly.ofCoeffs ((Array.range 11).map fun (i : Nat) =>
    coeffs[i]! * (2 : Int) ^ 20000 + (i : Int) + 1)
  f * f

/-- Degree of the square-free core of `wideSquare` through the charged `ZPoly.sqfCoreM`, with
`Core.checkSystem` as the tick. -/
meta def coreDegree : MetaM Nat := do
  return (← ZPoly.sqfCoreM (Core.checkSystem "sqfCore") wideSquare).natDegree

/-- `coreDegree` under the uncharged `MonadCharge` instance. -/
meta def coreDegreeUncharged : MetaM Nat := do
  return (← @ZPoly.sqfCoreM MetaM _ instChargeNone (Core.checkSystem "sqfCore")
    wideSquare).natDegree

/-- info: degree 10 -/
#guard_msgs in
set_option maxHeartbeats 8000 in
run_meta logInfo m!"degree {← coreDegreeUncharged}"

/--
error: (deterministic) timeout at `sqfCore`, maximum number of heartbeats (8000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 8000 in
run_meta discard coreDegree

/-- info: degree 10 -/
#guard_msgs in
set_option maxHeartbeats 60000 in
run_meta logInfo m!"degree {← coreDegree}"

/-- A factor with `k` coefficients: `1 + x + ... + x ^ (k - 1)`. -/
meta def ones (k : Nat) : ZPoly := DensePoly.ofCoeffs (Array.replicate k 1)

/-- A wide factor that is packed unless the other factor is small. -/
meta def wide : ZPoly := DensePoly.ofCoeffs ((Array.range 40).map fun (i : Nat) => (i : Int) * 2 ^ 100 - 7)

-- The product replay at the boundary of its direct route: a factor of `directLimit = 8`
-- coefficients goes through `mulM`, one of 9 is packed; both agree with `mulEqPacked`.
#guard ZPoly.directLimit == 8
#guard [8, 9].all fun k =>
  let p := ones k
  Id.run (ZPoly.mulEqM (pure ()) p wide (p * wide)) &&
    !Id.run (ZPoly.mulEqM (pure ()) p wide (p * wide + 1)) &&
    ZPoly.mulEqPacked p wide (p * wide) && !ZPoly.mulEqPacked p wide (p * wide + 1)

end HexPolyZGcd.ChargeTests
