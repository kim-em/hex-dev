/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexMvGcd

/-!
Kernel-only replay probes for the recursive `hex-mv-gcd` certificate checker.

Each certificate branch has a valid example and a companion whose one changed
field must be rejected. The examples use `decide +kernel`; they do not run a
candidate producer or depend on native evaluation. The nested content example
checks that an outer coefficient fold can replay a lower-arity Bézout split.
-/

namespace Hex.MvGcdBench.Kernel

open Hex
open Hex.MvPoly

private abbrev P0 := MvPoly 0 Int Mono.lex
private abbrev P1 := MvPoly 1 Int Mono.lex
private abbrev Q0 := MvPoly 0 Rat Mono.lex

private def x : P1 := X 0

private def zeroZeroStep : GcdCert 0 Int Mono.lex :=
  .mk 0 1 1 .unit

private def zeroOneStep : GcdCert 0 Int Mono.lex :=
  .mk 1 0 1 .unit

private def oneOneStep : GcdCert 0 Int Mono.lex :=
  .mk 1 1 1 .unit

private def xContent : ContentCert 0 Int Mono.lex :=
  .ofSteps 1 [zeroZeroStep, zeroOneStep]

private def xPlusOneContent : ContentCert 0 Int Mono.lex :=
  .ofSteps 1 [zeroOneStep, oneOneStep]

private def primeTwo : ZMod64.Prime where
  m := 2
  bounds := inferInstance
  prime := by decide

private def noPoint (i : Fin 0) : @ZMod64 primeTwo.m primeTwo.bounds :=
  Fin.elim0 i

private def modularSplit : CoprimeCert 1 Int Mono.lex :=
  .split 0 Mono.lex primeTwo (intCoeffHom primeTwo) noPoint
    1 1 xContent xPlusOneContent .unit

private def badModularSplit : CoprimeCert 1 Int Mono.lex :=
  .split 0 Mono.lex primeTwo (intCoeffHom primeTwo) noPoint
    1 0 xContent xPlusOneContent .unit

theorem modularSplitValid : checkCoprime x (x + 1) modularSplit = true := by
  decide +kernel

theorem modularSplitCorrupt :
    checkCoprime x (x + 1) badModularSplit = false := by
  decide +kernel

private def bezoutSplit : CoprimeCert 1 Int Mono.lex :=
  .splitBezout 0 Mono.lex (-1) 1 1
    xContent xPlusOneContent .unit

private def badBezoutSplit : CoprimeCert 1 Int Mono.lex :=
  .splitBezout 0 Mono.lex (-1) 1 2
    xContent xPlusOneContent .unit

theorem bezoutSplitValid : checkCoprime x (x + 1) bezoutSplit = true := by
  decide +kernel

theorem bezoutSplitCorrupt :
    checkCoprime x (x + 1) badBezoutSplit = false := by
  decide +kernel

private abbrev P2 := MvPoly 2 Int Mono.lex

private def zeroPoint (_ : Fin 1) : @ZMod64 primeTwo.m primeTwo.bounds :=
  letI := primeTwo.bounds
  ZMod64.ofNat primeTwo.m 0

/-- `x + y + 1` and `x + y` are coprime: both probes at the zero point have
images of full degree with a constant gcd modulo `2`, and the constant
coefficient `1` of the first input is the scalar weight. -/
private def probePair : P2 × P2 := (X 0 + X 1 + 1, X 0 + X 1)

private def probeCert : CoprimeCert 2 Int Mono.lex :=
  .probes Mono.lex primeTwo (intCoeffHom primeTwo) [some zeroPoint, some zeroPoint]
    [(Mono.zero, 1)] []

private def badProbeCert : CoprimeCert 2 Int Mono.lex :=
  .probes Mono.lex primeTwo (intCoeffHom primeTwo) [some zeroPoint, some zeroPoint]
    [(Mono.zero, 2)] []

theorem probesValid : checkCoprime probePair.1 probePair.2 probeCert = true := by
  decide +kernel

theorem probesCorrupt : checkCoprime probePair.1 probePair.2 badProbeCert = false := by
  decide +kernel

private def strippedReplay (cert : CoprimeCert 1 Int Mono.lex) : Bool :=
  match Cert.stripCoprime? cert with
  | none => false
  | some ordinary =>
      (Cert.checkOps (S := Int) (E := Cert.NoLeaves)
        (fun _ _ _ _ _ impossible => nomatch impossible) 1).coprime
          Mono.lex x (x + 1) ordinary

/-- Extraction preserves modular replay, including both content folds. -/
theorem stripModularValid : strippedReplay modularSplit = true := by
  change checkCoprime x (x + 1) modularSplit = true
  exact modularSplitValid

/-- Extraction preserves Bézout replay, including both content folds. -/
theorem stripBezoutValid : strippedReplay bezoutSplit = true := by
  change checkCoprime x (x + 1) bezoutSplit = true
  exact bezoutSplitValid

private def directBezout : CoprimeCert 1 Int Mono.lex :=
  .bezout (-1) 1

private def badDirectBezout : CoprimeCert 1 Int Mono.lex :=
  .bezout 0 1

theorem directBezoutValid :
    checkCoprime x (x + 1) directBezout = true := by
  unfold checkCoprime checkOps succCheckCoprime directBezout
  unfold x
  decide +kernel

theorem directBezoutCorrupt :
    checkCoprime x (x + 1) badDirectBezout = false := by
  unfold checkCoprime checkOps succCheckCoprime badDirectBezout
  unfold x
  decide +kernel

private def baseCert : GcdCert 0 Int Mono.lex :=
  .mk (C 6) (C 2) (C 3) (.base (-1) 1)

private def badBaseCert : GcdCert 0 Int Mono.lex :=
  .mk (C 6) (C 2) (C 3) (.base 0 1)

theorem baseValid : checkGcd (C 12 : P0) (C 18) baseCert = true := by
  decide +kernel

theorem baseCorrupt : checkGcd (C 12 : P0) (C 18) badBaseCert = false := by
  decide +kernel

private def ratLift : CoprimeCert 0 Rat Mono.lex :=
  .ratLift 2 3 1 1 .unit

private def badRatLift : CoprimeCert 0 Rat Mono.lex :=
  .ratLift 2 4 1 1 .unit

theorem ratLiftValid : checkCoprime (C 2 : Q0) (C 3) ratLift = true := by
  decide +kernel

theorem ratLiftCorrupt :
    checkCoprime (C 2 : Q0) (C 3) badRatLift = false := by
  decide +kernel

private def firstNestedStep : GcdCert 1 Int Mono.lex :=
  .mk x 0 1 .unit

private def secondNestedStep : GcdCert 1 Int Mono.lex :=
  .mk 1 x (x + 1) bezoutSplit

private def nestedContent : ContentCert 1 Int Mono.lex :=
  .ofSteps 1 [firstNestedStep, secondNestedStep]

private def badNestedContent : ContentCert 1 Int Mono.lex :=
  .ofSteps 2 [firstNestedStep, secondNestedStep]

theorem nestedContentValid :
    checkContent [x, x + 1] nestedContent = true := by
  decide +kernel

theorem nestedContentCorrupt :
    checkContent [x, x + 1] badNestedContent = false := by
  decide +kernel

private def zeroCert : GcdCert 0 Int Mono.lex :=
  .mk 0 1 1 .unit

private def badZeroCert : GcdCert 0 Int Mono.lex :=
  .mk 1 1 1 .unit

theorem zeroValid : checkGcd (0 : P0) 0 zeroCert = true := by
  decide +kernel

theorem zeroCorrupt : checkGcd (0 : P0) 0 badZeroCert = false := by
  decide +kernel

private def unitCert : GcdCert 1 Int Mono.lex :=
  .mk 1 1 (x + 1) .unit

private def badUnitCert : GcdCert 1 Int Mono.lex :=
  .mk 1 1 x .unit

theorem unitValid : checkGcd 1 (x + 1) unitCert = true := by
  decide +kernel

theorem unitCorrupt : checkGcd 1 (x + 1) badUnitCert = false := by
  decide +kernel

section ConstructionApi

universe u

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp]
  [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
  [Dvd R] [BezoutOps R] [GcdProducer R]

/-- Executable construction does not require either checker proof package. -/
example (f h : MvPoly n R cmp) : GcdCert n R cmp :=
  prsCert f h

example (cfg : GcdConfig) (f h : MvPoly n R cmp) : GcdRun n R cmp :=
  gcdCertWith cfg f h

example : GcdOps (MvPoly n R cmp) := inferInstance

end ConstructionApi

private def orderedProducer (_ q : P0) : GcdCert 0 Int Mono.lex :=
  .mk q 0 0 .unit

private def orderedContent : ContentCert 0 Int Mono.lex :=
  contentCertWith orderedProducer [C 2, C 3, C 5]

/-- Producer accumulation preserves coefficient order in the public steps. -/
theorem orderedContentSteps :
    orderedContent.steps.map GcdCert.gcd = [C 2, C 3, C 5] := by
  decide +kernel

private def flatRatLift : RatLiftCert 0 Mono.lex where
  scaleL := 2
  scaleR := 3
  left := 1
  right := 1
  cert := .unit

theorem flatRatLiftValid : checkRatLift (C 2) (C 3) flatRatLift = true := by
  decide +kernel

/-- Integer coefficients cannot supply a rational-lift representation. -/
theorem noIntegerLift (model : RatModel Int) : False :=
  model.not_int

end Hex.MvGcdBench.Kernel
