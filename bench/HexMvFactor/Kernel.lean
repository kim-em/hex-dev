/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexMvFactor

/-!
Kernel-only replay probes for the `hex-mv-factor` checkers.

Each case replays valid data through `decide +kernel` beside a copy with one
changed field that the checker must reject: a decomposition with three
factors and mixed multiplicities, a `degreeOne` certificate, an `image`
certificate, an `embed` certificate, and a decomposition whose product
identity is off by one coefficient. No producer runs and nothing is
evaluated natively.

The kernel does not reduce `MvPoly.leadingTerm` (it is the maximum-key query
of the term map), which `polyNormalize` calls. The valid replays therefore
unfold the checker and rewrite each `leadingTerm` with a lemma proved from
`leadingTerm_eq_some_iff`, whose two sides the kernel does reduce; the same
device `bench/HexMvGcd/Kernel.lean` uses for `polyNormalize` on constants.
Every other step, including the products and the content folds, is kernel
reduction. Rejections need no rewriting: they fail before normalization.
-/

namespace Hex.MvFactorBench.Kernel

open Hex
open Hex.MvPoly
open Hex.MvFactor

private abbrev P0 := MvPoly 0 Int Mono.lex
private abbrev P1 := MvPoly 1 Int Mono.lex
private abbrev P2 := MvPoly 2 Int Mono.lex

private def x : P2 := X 0
private def y : P2 := X 1

private theorem leadingXY : (x + y).leadingTerm = some (#v[1, 0], 1) := by
  rw [leadingTerm_eq_some_iff]; exact ⟨by decide +kernel, by decide +kernel⟩

private theorem leadingX1 : (x + 1).leadingTerm = some (#v[1, 0], 1) := by
  rw [leadingTerm_eq_some_iff]; exact ⟨by decide +kernel, by decide +kernel⟩

private theorem leadingY2 : (y + 2).leadingTerm = some (#v[0, 1], 1) := by
  rw [leadingTerm_eq_some_iff]; exact ⟨by decide +kernel, by decide +kernel⟩

private theorem normalizeOne : polyNormalize (1 : P0) == 1 := by
  change polyNormalize (C 1 : P0) == C 1
  unfold polyNormalize polyNormUnit
  rw [leadingTerm_C (by decide : (1 : Int) ≠ 0)]
  decide +kernel

/-! # Three factors, mixed multiplicities -/

private def subject : P2 := C 6 * (x + y) ^ 2 * (x + 1) * (y + 2) ^ 3

private def decomp : Decomp 2 Mono.lex :=
  ⟨6, [⟨x + y, 2⟩, ⟨x + 1, 1⟩, ⟨y + 2, 3⟩]⟩

theorem decompValid : checkDecomp subject decomp = true := by
  simp only [checkDecomp, decomp, List.all_cons, List.all_nil, checkFactor,
    polyNormalize, polyNormUnit, leadingXY, leadingX1, leadingY2]
  decide +kernel

/-- Exchanging two multiplicities keeps every factor valid but breaks the
product identity. -/
theorem decompSwapped :
    checkDecomp subject ⟨6, [⟨x + y, 1⟩, ⟨x + 1, 2⟩, ⟨y + 2, 3⟩]⟩ = false := by
  decide +kernel

/-! # Product off by one coefficient -/

theorem decompOffByOne : checkDecomp (subject + 1) decomp = false := by
  decide +kernel

/-! # Content certificates for the univariate cases -/

private def xu : P1 := X 0

/-- `gcd(acc, q) = g` with `g·cofL = acc` and `g·cofR = q`. -/
private def step (g l r : Int) : GcdCert 0 Int Mono.lex := .mk (C g) (C l) (C r) .unit

/-- Content fold of the coefficients `[1, 1]` of `x + 1`. -/
private def contentXPlusOne : ContentCert 0 Int Mono.lex :=
  .ofSteps 1 [step 1 0 1, step 1 1 1]

/-- Content fold of the coefficients `[1, 0, 1]` of `x² + 1`. -/
private def contentSquarePlusOne : ContentCert 0 Int Mono.lex :=
  .ofSteps 1 [step 1 0 1, step 1 1 0, step 1 1 1]

private theorem viewXPlusOne :
    (toUnivariate 0 Mono.lex (xu + 1)).toArray.toList = [1, 1] := by
  unfold xu; decide +kernel

private theorem viewSquarePlusOne :
    (toUnivariate 0 Mono.lex (xu ^ 2 + 1)).toArray.toList = [1, 0, 1] := by
  unfold xu; decide +kernel

private theorem stepOne : (C 1 : P0) = 1 := rfl

/-! # `degreeOne` -/

private def degreeOne : IrredCert 1 Mono.lex :=
  .degreeOne 0 Mono.lex contentXPlusOne

theorem degreeOneValid : checkIrred (xu + 1) degreeOne = true := by
  simp only [checkIrred, checkPrimitive, degreeOne, viewXPlusOne]
  unfold checkContent checkOps
  dsimp only
  unfold checkContentUsing checkContentSteps checkGcdUsing contentXPlusOne step
  dsimp only
  simp only [checkContentSteps, ContentCert.ofSteps, stepOne, normalizeOne]
  decide +kernel

/-- The same certificate does not certify `x² + x`, of degree two. -/
theorem degreeOneWrongDegree : checkIrred (xu ^ 2 + xu) degreeOne = false := by
  decide +kernel

/-! # `image` -/

private def noPoint : Fin 0 → Int := fun i => nomatch i

private def image : IrredCert 1 Mono.lex :=
  .image 0 Mono.lex noPoint contentSquarePlusOne

theorem imageValid : checkIrred (xu ^ 2 + 1) image = true := by
  simp only [checkIrred, checkPrimitive, image, viewSquarePlusOne]
  unfold checkContent checkOps
  dsimp only
  unfold checkContentUsing checkContentSteps checkGcdUsing contentSquarePlusOne step
  dsimp only
  simp only [checkContentSteps, ContentCert.ofSteps, stepOne, normalizeOne]
  decide +kernel

theorem imageObligation :
    obligations (xu ^ 2 + 1) image = [DensePoly.ofList [1, 0, 1]] := by
  decide +kernel

/-- The content fold of `x² + 1` does not replay against `2x² + 2`. -/
theorem imageWrongContent : checkIrred (C 2 * xu ^ 2 + C 2) image = false := by
  decide +kernel

/-! # `embed` -/

private def embedded : P2 := constIn (cmp := Mono.lex) 1 Mono.lex (xu + 1)

private def embed : IrredCert 2 Mono.lex :=
  .embed 1 Mono.lex (xu + 1) degreeOne

theorem embedValid : checkIrred embedded embed = true := by
  have hsub := degreeOneValid
  simp only [checkIrred, embed] at hsub ⊢
  rw [hsub, Bool.and_true]
  decide +kernel

/-- Embedding at the variable the polynomial does contain is rejected. -/
theorem embedWrongVariable :
    checkIrred embedded (.embed 0 Mono.lex (xu + 1) degreeOne) = false := by
  decide +kernel

end Hex.MvFactorBench.Kernel
