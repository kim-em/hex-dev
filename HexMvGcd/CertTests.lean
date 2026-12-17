/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcd.Cert
public meta import HexMvGcd.Brown
public meta import HexMvGcd.Instances
public meta import HexMvPoly.Operations
import all HexMvGcd.Cert
import all HexMvGcd.CertData
import all HexMvGcd.Normalize
import all HexMvGcd.View
import all HexMvPoly.Recursive
import all HexMvPoly.Basic
import all HexMvPoly.Ring
import all HexPoly.Dense
import all HexPoly.Operations

@[expose] public section

/-! Kernel regressions for canonical integer replay inside rational lifts. -/

namespace Hex.MvPoly.CertTests

open Hex

/-- The univariate integer polynomial ring used by these tests. -/
abbrev P := MvPoly 1 Int Mono.lex
/-- The univariate rational polynomial ring used by these tests. -/
abbrev Q := MvPoly 1 Rat Mono.lex

/-- The integer polynomial `2 * x + 2`. -/
def left : P := C 2 * X 0 + C 2
/-- The integer polynomial `2 * x + 4`, which shares the factor `2` with `left`. -/
def right : P := C 2 * X 0 + C 4

/-- Operations that would accept every scalar as a unit. These must never
be captured by a rational certificate or used for its integer replay. -/
@[instance_reducible] def badOps : GcdOps Int where
  gcd := fun _ _ => 1
  exactDiv := Int.ediv
  isUnit := fun _ => true
  normUnit := fun _ => 1

/-- A content certificate with value `2` for the coefficients of `left`. -/
def leftContent : Cert.Content Int Cert.NoLeaves 0 Mono.lex :=
  .ofSteps (C 2) [.mk (C 2) 0 1 .unit, .mk (C 2) 1 1 .unit]

/-- A content certificate with value `2` for the coefficients of `right`. -/
def rightContent : Cert.Content Int Cert.NoLeaves 0 Mono.lex :=
  .ofSteps (C 2) [.mk (C 2) 0 (C 2) .unit, .mk (C 2) 1 1 .unit]

/-- The Bézout equation is valid, but the two contents are not coprime. -/
def badSource : IntCoprimeCert 1 Mono.lex :=
  .splitBezout 0 Mono.lex (C (-1)) 1 (C 2) leftContent rightContent .unit

/-- A rational coprimality certificate for `left` and `right` lifted from `badSource`
while `badOps` is in scope. -/
def forged : CoprimeCert 1 Rat Mono.lex := by
  letI : GcdOps Int := badOps
  exact .ratLift 1 1 left right badSource

/-- Rational replay rejects `forged`. -/
theorem forged_rejected :
    checkCoprime (intModelToRat left) (intModelToRat right) forged = false := by
  decide +kernel

/-- Integer replay rejects `badSource` for `left` and `right`. -/
theorem source_rejected :
    (Cert.checkOps (S := Int) (E := Cert.NoLeaves)
      (fun _ _ _ _ _ impossible => nomatch impossible) 1).coprime
        Mono.lex left right badSource = false := by
  decide +kernel

/-- `left` and `right` are not coprime: both are divisible by the nonunit `2`. -/
theorem not_coprime : ¬ CoprimeCofactors left right := by
  intro h
  have hl : (C 2 : P) ∣ left := ⟨X 0 + 1, by decide +kernel⟩
  have hr : (C 2 : P) ∣ right := ⟨X 0 + C 2, by decide +kernel⟩
  have hu := (polyIsUnit_iff (C 2 : P)).mpr (h (C 2) hl hr)
  have hn : polyIsUnit (C 2 : P) = false := by decide +kernel
  rw [hn] at hu
  contradiction

/-- A valid rational lift certificate with scales `2` and `3`, primitive models `x + 1` and
`x + 2`, and a Bézout identity for the models. -/
def goodLift : RatLiftCert 1 Mono.lex :=
  ⟨2, 3, X 0 + 1, X 0 + C 2, .bezout (C (-1)) 1⟩

/-- The rational polynomial `2 * (x + 1)`. -/
def scaledLeft : Q := C 2 * (X 0 + 1)
/-- The rational polynomial `3 * (x + 2)`. -/
def scaledRight : Q := C 3 * (X 0 + C 2)

/-- `checkRatLift` accepts `goodLift` for `scaledLeft` and `scaledRight`. -/
theorem lift_accepted : checkRatLift scaledLeft scaledRight goodLift = true := by
  decide +kernel

/-- `checkCoprime` accepts the `.ratLift` certificate built from the `goodLift` data. -/
theorem wrapper_accepted : checkCoprime scaledLeft scaledRight
    (.ratLift 2 3 (X 0 + 1) (X 0 + C 2) (.bezout (C (-1)) 1)) = true := by
  decide +kernel

/-- A lift with left scale `0` is rejected. -/
theorem zero_scale_rejected :
    checkRatLift 0 scaledRight { goodLift with scaleL := 0 } = false := by
  decide +kernel

/-- A lift whose right scale does not reproduce `scaledRight` is rejected. -/
theorem wrong_scale_rejected :
    checkRatLift scaledLeft scaledRight { goodLift with scaleR := 4 } = false := by
  decide +kernel

/-- A lift whose integer coprimality evidence is `.unit` for nonunit models is rejected. -/
theorem bad_evidence_rejected :
    checkRatLift scaledLeft scaledRight { goodLift with cert := .unit } = false := by
  decide +kernel

/-- Even a dictionary in the caller's scope cannot change integer replay. -/
theorem local_ops_rejected :
    letI : GcdOps Int := badOps
    checkRatLift scaledLeft scaledRight { goodLift with cert := .unit } = false := by
  decide +kernel

/-- Primitive but noncoprime models must fail even when a caller claims
that every integer polynomial is a unit. -/
def repeatedLift : CoprimeCert 1 Rat Mono.lex := by
  letI : GcdOps Int := badOps
  exact .ratLift 1 1 (X 0 + 1) (X 0 + 1) .unit

/-- Replay rejects `repeatedLift`. -/
theorem repeated_rejected :
    checkCoprime (X 0 + 1) (X 0 + 1) repeatedLift = false := by
  decide +kernel

/-! Direct regressions for the modular `split` constructor. -/

/-- The prime `3`. -/
def prime3 : ZMod64.Prime where
  m := 3
  bounds := { pPos := by omega, pLtR := by decide }
  prime := Hex.Nat.isPrimeTrial_isPrime (by decide)

/-- Reduction of integers modulo `3` as a coefficient homomorphism. -/
def intMod3 : @CoeffHom Int prime3.m _ _ _ _ prime3.bounds := by
  letI : ZMod64.Bounds prime3.m := prime3.bounds
  exact
    { toField := ZMod64.intCast prime3.m
      map_zero := by exact Lean.Grind.Ring.intCast_zero
      map_one := by exact Lean.Grind.Ring.intCast_one
      map_add := by intro a b; exact Lean.Grind.Ring.intCast_add a b
      map_mul := by intro a b; exact Lean.Grind.Ring.intCast_mul a b }

/-- The gcd certificate for the constants `0` and `0`. -/
def gcd00 : GcdCert 0 Int Mono.lex := .mk 0 1 1 .unit
/-- The gcd certificate for the constants `0` and `1`. -/
def gcd01 : GcdCert 0 Int Mono.lex := .mk 1 0 1 .unit
/-- The gcd certificate for the constants `1` and `1`. -/
def gcd11 : GcdCert 0 Int Mono.lex := .mk 1 1 1 .unit

/-- The content certificate for the coefficients `[0, 1]` of `x`. -/
def xContent : ContentCert 0 Int Mono.lex :=
  .ofSteps 1 [gcd00, gcd01]

/-- The content certificate for the coefficients `[1, 1]` of `x + 1`. -/
def xPlusOneContent : ContentCert 0 Int Mono.lex :=
  .ofSteps 1 [gcd01, gcd11]

/-- A modular `split` coprimality certificate for `x` and `x + 1` at the prime `3`. -/
def directSplit : CoprimeCert 1 Int Mono.lex :=
  .split 0 Mono.lex prime3 intMod3 (fun j => nomatch j)
    (-1) 1 xContent xPlusOneContent .unit

#guard checkCoprime (X 0 : P) (X 0 + 1) directSplit

-- A modular Bézout identity cannot compensate for a vanished leading
-- coefficient: the checked recursive and image degrees must agree.
#guard !checkCoprime (C 3 * X 0 + 1 : P) (X 0) directSplit

/-- A leaf family with a single `Unit` leaf at every arity. -/
abbrev TestLeaves : Cert.Leaves := fun _ _ _ _ => Unit

/-- A `splitBezout` coprimality certificate containing a leaf inside a content step. -/
def nestedLeaf : Cert.Coprime Int TestLeaves 1 Mono.lex :=
  .splitBezout 0 Mono.lex 0 1 1
    (.ofSteps 1 [.mk 1 0 1 (.leaf ())]) (.ofSteps 1 []) .unit

/-- `Cert.stripCoprime?` rejects a top-level leaf. -/
theorem leaf_rejected :
    Cert.stripCoprime? (.leaf () : Cert.Coprime Int TestLeaves 0 Mono.lex) = none := by
  rfl

/-- `Cert.stripCoprime?` rejects a leaf nested inside a content certificate. -/
theorem nested_leaf_rejected : Cert.stripCoprime? nestedLeaf = none := by
  rfl

/-- No ordinary integer certificate admits a rational-representation leaf. -/
theorem no_integer_lift (model : RatModel Int) : False := model.not_int

/-- info: 'Hex.MvPoly.CertTests.forged_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forged_rejected

/-- info: 'Hex.MvPoly.CertTests.not_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_coprime

/-- info: 'Hex.MvPoly.CertTests.wrapper_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapper_accepted

/-- info: 'Hex.MvPoly.CertTests.repeated_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms repeated_rejected

/-- info: 'Hex.MvPoly.CertTests.no_integer_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_integer_lift

/-- info: 'Hex.MvPoly.checkCoprime_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.MvPoly.checkCoprime_sound

/-- info: 'Hex.MvPoly.checkContent_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.MvPoly.checkContent_sound

/-- info: 'Hex.MvPoly.checkGcd_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.MvPoly.checkGcd_greatest

/-- info: 'Hex.MvPoly.prsCert_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.MvPoly.prsCert_checks

/-- info: 'Hex.MvPoly.intArityOneCert_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.MvPoly.intArityOneCert_checks

end Hex.MvPoly.CertTests
