/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexMvHensel.Lift
public meta import HexMvHensel.Lift
public meta import HexMvHensel.Shift
import all HexMvPoly.Mono
import all HexMvPoly.Basic
import all HexMvPoly.Operations
import all HexMvPoly.Query
import all HexMvPoly.Recursive
import all HexMvPoly.Ring
import all HexPoly.Dense
import all HexPoly.Operations
import all HexPoly.Euclid.DivGcd
import all HexPoly.Euclid.MulRing
import all HexPolyFp.Field
import all HexModArith.Residue
import all HexModArith.Ring
import all HexModArith.Prime
import all HexArith.ExtGcd
import all HexModular.SymMod

section

/-!
Evaluated checks of the lift. They cover the complements that drive the
correction equations, a successful lift, an input whose leading coefficients
must be installed, a lift over two non-main variables, and a reconstruction
failure where the point splits the image but no integer factorization exists.
They also cover the retry path: a coefficient that the first modulus
reconstructs wrongly, the exponent doubling, and the lift that succeeds after
one doubling.
-/

namespace Hex.MvHensel.LiftTests

open Hex
open Hex.MvPoly
open scoped Hex

#check applyCorrections_frame
#check seedTuple_stage
#check liftStage_spec
#check liftShifted_some

/-- The prime `5`, the residue prime of every setup. -/
def prime5 : ZMod64.Prime where
  m := 5
  bounds := { pPos := by omega, pLtR := by decide }
  prime := Hex.Nat.isPrimeTrial_isPrime (by decide)

/-- Integer polynomials in the main variable `x` and the non-main variable `y`. -/
abbrev P := MvPoly 2 Int Mono.lex
/-- Leading-coefficient polynomials: integers in `y`. -/
abbrev L := MvPoly 1 Int Mono.lex

/-- The main variable `x`. -/
def x : P := X 0
/-- The non-main variable `y`. -/
def y : P := X 1
/-- The univariate image `x + 2`. -/
def uxPlusTwo : ZPoly := DensePoly.ofCoeffs #[2, 1]
/-- The univariate image `x + 1`. -/
def uxPlusOne : ZPoly := DensePoly.ofCoeffs #[1, 1]
/-- The univariate image `x`. -/
def ux : ZPoly := DensePoly.ofCoeffs #[0, 1]

/-- The evaluation point `y = 2`. -/
def pointTwo : Fin 1 → Int := fun _ => 2
/-- The evaluation point `y = 0`. -/
def pointZero : Fin 1 → Int := fun _ => 0

/- Multivariate complements use the same linear prefix/suffix construction. -/
#guard mvComplements [x] == [1]
#guard mvComplements [x, y, x + y] ==
  [y * (x + y), x * (x + y), x * y]

/-- The target `(x + y) (x + 1)` at the point `y = 2`, with images `x + 2` and `x + 1`. A
nonzero evaluation point exercises both coordinate transforms. -/
def successInput : Input 1 Mono.lex Mono.lex :=
  { setup :=
      { main := 0, point := pointTwo, prime := prime5, exponent := 1 }
    target := (x + y) * (x + 1)
    images := [uxPlusTwo, uxPlusOne]
    leading := [(1 : L), (1 : L)]
    witness := [-1, 1] }

/-- The expected certificate of `successInput`: the factors `x + y` and `x + 1`. -/
def successCert : Cert 1 Mono.lex :=
  { factors := [x + y, x + 1] }

#guard valid successInput
/-- Whether `lift` returns the factors of `successCert` on `successInput`. -/
def successWorks : Bool :=
  match lift successInput with
  | .ok cert => cert.factors == successCert.factors
  | .error _ => false

#guard successWorks
#guard check successInput successCert

/-- The target `((y + 1) x + y) (x + 1)` at `y = 0` with prescribed leading coefficients
`y + 1` and `1`. The stage must install the nonconstant prescribed leading coefficient before
solving the lower-degree correction. -/
def leadingInput : Input 1 Mono.lex Mono.lex :=
  { setup :=
      { main := 0, point := pointZero, prime := prime5, exponent := 1 }
    target := ((y + 1) * x + y) * (x + 1)
    images := [ux, uxPlusOne]
    leading := [(X 0 + 1 : L), (1 : L)]
    witness := [1, -1] }

/-- Whether `lift` recovers the factors `(y + 1) x + y` and `x + 1` of `leadingInput`. -/
def leadingWorks : Bool :=
  match lift leadingInput with
  | .ok cert => cert.factors == [((y + 1) * x + y), x + 1]
  | .error _ => false

#guard leadingWorks

/-- Integer polynomials in the main variable `x` and two non-main variables `y` and `z`. -/
abbrev P2 := MvPoly 3 Int Mono.lex
/-- Leading-coefficient polynomials for `P2`: integers in `y` and `z`. -/
abbrev L2 := MvPoly 2 Int Mono.lex

/-- The main variable `x` of `P2`. -/
def x2 : P2 := X 0
/-- The non-main variable `y` of `P2`. -/
def y2 : P2 := X 1
/-- The non-main variable `z` of `P2`. -/
def z2 : P2 := X 2
/-- The origin of the two non-main variables. -/
def pointZero2 : Fin 2 → Int := fun _ => 0

/-- The target `(x + y + z) (x + 1)` at the origin. Two non-main variables exercise the outer
stage fold as well as the recursive diophantine solver used inside each stage. -/
def twoStageInput : Input 2 Mono.lex Mono.lex :=
  { setup :=
      { main := 0, point := pointZero2, prime := prime5, exponent := 1 }
    target := (x2 + y2 + z2) * (x2 + 1)
    images := [ux, uxPlusOne]
    leading := [(1 : L2), (1 : L2)]
    witness := [1, -1] }

/-- Whether `lift` recovers the factors `x + y + z` and `x + 1` of `twoStageInput`. -/
def twoStagesWork : Bool :=
  match lift twoStageInput with
  | .ok cert => cert.factors == [x2 + y2 + z2, x2 + 1]
  | .error _ => false

#guard twoStagesWork

/-- The evaluation point `y = -1`. -/
def pointNegOne : Fin 1 → Int := fun _ => -1
/-- The univariate image `x - 1`. -/
def uxMinusOne : ZPoly := DensePoly.ofCoeffs #[-1, 1]

/-- The target `x^2 + y` at `y = -1`. The point splits `x^2 + y` into `x - 1` and `x + 1`,
although no compatible integer factorization exists. Full box precision therefore ends in the
distinct reconstruction failure. -/
def reconstructInput : Input 1 Mono.lex Mono.lex :=
  { setup :=
      { main := 0, point := pointNegOne, prime := prime5, exponent := 1 }
    target := x ^ 2 + y
    images := [uxMinusOne, uxPlusOne]
    leading := [(1 : L), (1 : L)]
    witness := [DensePoly.C (-2), DensePoly.C 2] }

#guard valid reconstructInput
/-- Whether `lift` fails on `reconstructInput` with the reconstruction failure at modulus `5`. -/
def reconstructionFails : Bool :=
  match lift reconstructInput with
  | .error (.reconstruct 5) => true
  | _ => false

#guard reconstructionFails

/-- The target `(x + 3 y) (x + 1)` at `y = 0`. The coefficient `3` is reconstructed as `-2`
modulo five, but correctly after one exponent doubling to modulus twenty-five. -/
def retryInput : Input 1 Mono.lex Mono.lex :=
  { setup :=
      { main := 0, point := pointZero, prime := prime5, exponent := 1 }
    target := (x + 3 * y) * (x + 1)
    images := [ux, uxPlusOne]
    leading := [(1 : L), (1 : L)]
    witness := [1, -1] }

/-- The expected certificate of `retryInput`: the factors `x + 3 y` and `x + 1`. -/
def retryCert : Cert 1 Mono.lex :=
  { factors := [x + 3 * y, x + 1] }

/-- Whether the single checked `lift` at exponent `1` fails on `retryInput` with the
reconstruction failure at modulus `5`. -/
def firstRetryFails : Bool :=
  match lift retryInput with
  | .error (.reconstruct 5) => true
  | _ => false

/-- Whether `liftWith` allowing one exponent doubling returns the factors of `retryCert` on
`retryInput`. -/
def retryWorks : Bool :=
  match liftWith { doublings := 1 } retryInput with
  | .ok cert => cert.factors == retryCert.factors
  | .error _ => false

#guard firstRetryFails
#guard retryWorks

/-- Whether `raiseExponent?` rebuilds `retryInput` at the doubled exponent `2`. -/
def exponentDoubles : Bool :=
  (raiseExponent? retryInput).map (fun inp => inp.setup.exponent) == some 2

#guard exponentDoubles

/-- Whether the ticked `liftM` agrees with `lift` on `inp`: `true` when both succeed with the
same factors or both fail at reconstruction with the same error data, and `false` for every
other pair of outcomes, including two matching failures of any other kind. -/
def tickedAgrees (inp : Input k Mono.lex Mono.lex) : Bool :=
  match lift inp, Id.run (liftM (pure PUnit.unit) inp) with
  | .ok a, .ok b => a.factors == b.factors
  | .error (.reconstruct a), .error (.reconstruct b) => a == b
  | _, _ => false

#guard tickedAgrees successInput
#guard tickedAgrees leadingInput
#guard tickedAgrees twoStageInput
#guard tickedAgrees reconstructInput
#guard tickedAgrees retryInput

end Hex.MvHensel.LiftTests
