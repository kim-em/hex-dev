/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexMvHensel.Lift
public meta import HexMvHensel.Lift
public meta import HexMvHensel.Shift
public meta import HexMvPoly.Mono
public meta import HexMvPoly.Basic
public meta import HexMvPoly.Operations
public meta import HexMvPoly.Query
public meta import HexMvPoly.Recursive
public meta import HexMvPoly.Ring

section

/-!
Regression checks for the input contract and the certificate checker. `valid`
accepts a well-formed input. Each other fixture is built so that `failure?`
reports a given diagnostic first in validation order: the arity, a degree drop
at the point, the image and leading products, a leading image, a prime dividing
a leading coefficient, coprimality, and a witness degree. Some fixtures
violate later conditions too. The public route reports the same diagnostics.
`check` accepts a correct certificate and rejects an empty one.
-/

namespace Hex.MvHensel.CertTests

open Hex
open Hex.MvPoly
open scoped Hex

/-- The prime `5`, the modulus of every fixture. -/
def prime5 : ZMod64.Prime where
  m := 5
  bounds := { pPos := by omega, pLtR := by decide }
  prime := Hex.Nat.isPrimeTrial_isPrime (by decide)

/-- The empty evaluation point of an arity-zero setup. -/
def point0 : Fin 0 → Int := fun j => nomatch j

/-- Integer polynomials in the main variable alone. -/
abbrev P0 := MvPoly 1 Int Mono.lex
/-- Leading-coefficient polynomials of an arity-zero setup: integers in no variables. -/
abbrev L0 := MvPoly 0 Int Mono.lex

/-- The main variable of `P0`. -/
def x0 : P0 := X 0
/-- The univariate image `x`. -/
def ux : ZPoly := DensePoly.ofCoeffs #[0, 1]
/-- The univariate image `x + 1`. -/
def uxPlusOne : ZPoly := DensePoly.ofCoeffs #[1, 1]
/-- The univariate image `2 x`. -/
def twoX : ZPoly := DensePoly.ofCoeffs #[0, 2]

/-- The arity-zero setup modulo `5` at exponent `1`. -/
def setup0 : Setup 0 :=
  { main := 0, point := point0, prime := prime5, exponent := 1 }

/-- A well-formed input: the target `x` with the single image `x`, leading coefficient `1` and
witness `1`. -/
def good : Input 0 Mono.lex Mono.lex :=
  { setup := setup0
    target := x0
    images := [ux]
    leading := [(1 : L0)]
    witness := [1] }

#guard valid good

/-- `good` with no leading coefficients, so the leading list does not match the images. -/
def arityInput : Input 0 Mono.lex Mono.lex :=
  { good with leading := [] }

#guard failure? arityInput == some .arity

/-- `good` with the image `x + 1`, whose product is not the target's image. -/
def imageProductInput : Input 0 Mono.lex Mono.lex :=
  { good with images := [uxPlusOne] }

#guard failure? imageProductInput == some .imageProduct

/-- `good` with leading coefficient `2`, whose product is not the target's leading coefficient. -/
def leadingProductInput : Input 0 Mono.lex Mono.lex :=
  { good with leading := [(2 : L0)] }

#guard failure? leadingProductInput == some .leadingProduct

/-- The target `2 x ^ 2` with images `2 x` and `x` and leading coefficients `1` and `2`: the
products agree, but the leading coefficient `2` of the first image is not the image of `1`. -/
def leadingImageInput : Input 0 Mono.lex Mono.lex :=
  { setup := setup0
    target := (2 : P0) * x0 ^ 2
    images := [twoX, ux]
    leading := [(1 : L0), (2 : L0)]
    witness := [0, 0] }

#guard failure? leadingImageInput == some (.leadingImage 0)

/-- The target `5 x` with leading coefficient `5`, which the prime `5` divides. -/
def primeDividesInput : Input 0 Mono.lex Mono.lex :=
  { setup := setup0
    target := (5 : P0) * x0
    images := [DensePoly.ofCoeffs #[0, 5]]
    leading := [(5 : L0)]
    witness := [1] }

#guard failure? primeDividesInput == some (.primeDividesLc 0)

/-- The target `x ^ 2` with the two images `x` and `x`, which are not coprime modulo `5`. -/
def notCoprimeInput : Input 0 Mono.lex Mono.lex :=
  { setup := setup0
    target := x0 ^ 2
    images := [ux, ux]
    leading := [(1 : L0), (1 : L0)]
    witness := [0, 0] }

#guard failure? notCoprimeInput == some .notCoprime

/-- The witness `1 + 5 x`, whose degree is not below that of the image `x`. -/
def unreducedWitness : ZPoly :=
  DensePoly.ofCoeffs #[1, 5]

/-- The target `x (x + 1)` with images `x` and `x + 1`, whose first witness `unreducedWitness` has
too large a degree. -/
def witnessDegreeInput : Input 0 Mono.lex Mono.lex :=
  { setup := setup0
    target := x0 * (x0 + 1)
    images := [ux, uxPlusOne]
    leading := [(1 : L0), (1 : L0)]
    witness := [unreducedWitness, -1] }

#guard failure? witnessDegreeInput == some (.witnessDegree 0)

/-- Integer polynomials in the main variable `x` and the evaluated variable `y`. -/
abbrev P1 := MvPoly 2 Int Mono.lex
/-- Leading-coefficient polynomials of an arity-one setup: integers in `y`. -/
abbrev L1 := MvPoly 1 Int Mono.lex

/-- The main variable `x` of `P1`. -/
def x1 : P1 := X 0
/-- The evaluated variable `y` of `P1`. -/
def y1 : P1 := X 1
/-- The variable `y` as a leading coefficient. -/
def ly : L1 := X 0
/-- The evaluation point `y = 0`. -/
def pointZero : Fin 1 → Int := fun _ => 0

/-- An input whose target drops degree at the point. Degree drop needs a genuine second variable:
`y x + 1` becomes the constant `1` at `y = 0`. -/
def degreeDropInput : Input 1 Mono.lex Mono.lex :=
  { setup :=
      { main := 0, point := pointZero, prime := prime5, exponent := 1 }
    target := y1 * x1 + 1
    images := [ux]
    leading := [ly]
    witness := [1] }

#guard failure? degreeDropInput == some .degreeDrop

/-- The diagnostic that the public route `lift` reports for an arity-zero input, if it fails.
The public route preserves every validation diagnostic rather than collapsing malformed inputs
to one generic failure. -/
def reported0 (inp : Input 0 Mono.lex Mono.lex) : Option Failure :=
  match lift inp with
  | .error failure => some failure
  | .ok _ => none

/-- The diagnostic that the public route `lift` reports for an arity-one input, if it fails. -/
def reported1 (inp : Input 1 Mono.lex Mono.lex) : Option Failure :=
  match lift inp with
  | .error failure => some failure
  | .ok _ => none

#guard reported0 arityInput == some .arity
#guard reported0 imageProductInput == some .imageProduct
#guard reported0 leadingProductInput == some .leadingProduct
#guard reported0 leadingImageInput == some (.leadingImage 0)
#guard reported0 primeDividesInput == some (.primeDividesLc 0)
#guard reported0 notCoprimeInput == some .notCoprime
#guard reported0 witnessDegreeInput == some (.witnessDegree 0)
#guard reported1 degreeDropInput == some .degreeDrop

/-- The certificate of `good`: its single factor is the target `x`. -/
def goodCert : Cert 0 Mono.lex := { factors := [x0] }

#guard check good goodCert

example : check good { factors := [] } = false := by
  decide +kernel

end Hex.MvHensel.CertTests
