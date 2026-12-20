/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Hex.Conformance.Emit
public import HexMvFactor

public section

/-!
Deterministic public-answer and point-route fixtures for `HexMvFactor`.

Factorization results retain the integer content and multiplicities, while
factor order is deliberately left to the oracle's comparator-aware
normalization. Irreducibility fixtures record the certificate producer used
by Lean; the Boolean decision alone is compared with SymPy. Point fixtures
exercise the caller-selected Wang point before search can recover at another
point.
-/

namespace Hex.MvFactorEmit

open Hex
open Hex.Conformance.Emit
open Hex.MvPoly
open Hex.MvFactor
open scoped Hex

private def lib : String := "HexMvFactor"

private def wireTerms {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Int cmp) : List (List Nat × Int) :=
  p.termsList.map fun term => (term.1.toList, term.2)

private def coefficients (p : ZPoly) : List Int :=
  p.toArray.toList

private def constructorName {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] : IrredCert n cmp → String
  | @IrredCert.degreeOne _ _ _ _ _ _ _ _ => "degreeOne"
  | @IrredCert.image _ _ _ _ _ _ _ _ _ => "image"
  | @IrredCert.embed _ _ _ _ _ _ _ _ _ => "embed"
  | @IrredCert.kronecker _ _ _ _ _ _ => "kronecker"

private def emitFactor {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (case order : String) (subject : MvPoly n Int cmp) :
    IO Unit := do
  emitMvFactorFixture lib case n order (wireTerms subject)
  match factor? subject with
  | .error _ => throw <| IO.userError s!"factor search exhausted for {case}"
  | .ok answer =>
      let factors := answer.raw.factors.map fun entry =>
        (wireTerms entry.factor, entry.multiplicity)
      emitResult lib case "mvfactor"
        (mvFactorValue answer.raw.content factors)

private def emitIrred {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (case order : String) (subject : MvPoly n Int cmp) :
    IO Unit := do
  emitMvIrredFixture lib case n order (wireTerms subject)
  let cfg := { Config.default with kronecker := true }
  match irredCert? cfg subject with
  | .ok (cert, _) =>
      emitResult lib case "mvirred"
        (mvIrredValue true (constructorName cert))
  | .error _ =>
      match kronDecide subject with
      | .reducible split =>
          if checkSplit subject split then
            emitResult lib case "mvirred" (mvIrredValue false "split")
          else
            throw <| IO.userError s!"unchecked reducibility split for {case}"
      | .irreducible cert =>
          if checkIrred subject cert then
            emitResult lib case "mvirred"
              (mvIrredValue true (constructorName cert))
          else
            throw <| IO.userError s!"unchecked irreducibility certificate for {case}"

private def pointRejectName : PointReject → String
  | .degreeDrop => "degreeDrop"
  | .notSquarefree => "notSquarefree"
  | .leadingSplit => "leadingSplit"

private def emitPoint (case : String) (point : Fin 1 → Int)
    (subject : MvPoly 2 Int Mono.lex) : IO Unit := do
  emitMvPointFixture lib case 2 "lex" (wireTerms subject) 0 (List.ofFn point)
  let leadingCoeff := MvHensel.lcIn 0 Mono.lex subject
  match factor? leadingCoeff with
  | .error _ => throw <| IO.userError s!"leading factorization failed for {case}"
  | .ok leading =>
      match probe Config.default 0 Mono.lex point subject leading.raw
          (Rand.ofSeed 0) with
      | .error reject =>
          emitResult lib case "mvpoint"
            (mvPointRejectValue (pointRejectName reject))
      | .ok (accepted, _) =>
          emitResult lib case "mvpoint"
            (mvPointSuccessValue (accepted.images.map coefficients)
              (accepted.leading.map wireTerms))

private def emitStructural : IO Unit := do
  let x : MvPoly 2 Int Mono.lex := X 0
  let y : MvPoly 2 Int Mono.lex := X 1
  emitFactor "structural/zero" "lex" (0 : MvPoly 2 Int Mono.lex)
  emitFactor "structural/one" "lex" (1 : MvPoly 2 Int Mono.lex)
  emitFactor "structural/negative-one" "lex" (-1 : MvPoly 2 Int Mono.lex)
  emitFactor "structural/six" "lex" (C 6 : MvPoly 2 Int Mono.lex)
  emitFactor "structural/twelve-x" "lex" (C 12 * x)
  emitFactor "structural/x2-y3" "lex" (x ^ 2 * y ^ 3)
  emitFactor "structural/six-x2-y" "lex" (C 6 * x ^ 2 * y)

private def emitFactorCases : IO Unit := do
  let x : MvPoly 2 Int Mono.lex := X 0
  let y : MvPoly 2 Int Mono.lex := X 1
  let g := x + y + 1
  let h := x + 1
  emitFactor "factor/repeated-3-1" "lex" (g ^ 3 * h)
  emitFactor "factor/repeated-2-5" "lex" (g ^ 2 * h ^ 5)
  emitFactor "factor/nonconstant-shared-leading" "lex"
    (((y + 1) * x + 1) * ((y + 1) * x + 2))
  emitFactor "factor/split-leading-content" "lex"
    ((C 2 * y * x + 1) * (C 3 * x + y))
  emitFactor "factor/three-way" "lex" ((x + 1) * (x + y + 2) * (x - y + 3))
  emitFactor "factor/sparse-dense-lift" "lex"
    ((x + y ^ 2 + 1) * (x - y ^ 2 + 2))

  let x3 : MvPoly 3 Int Mono.lex := X 0
  emitFactor "factor/arity-three" "lex"
    ((x3 + X 1 + 1) * (x3 + X 2 + 2))
  let x4 : MvPoly 4 Int Mono.lex := X 0
  emitFactor "factor/arity-four" "lex"
    ((x4 + X 1 + X 2 + 1) * (x4 + X 3 + 2))
  let x5 : MvPoly 5 Int Mono.lex := X 0
  emitFactor "factor/arity-five" "lex"
    ((x5 + X 1 + X 2 + 1) * (x5 + X 3 + X 4 + 2))

  /- The repeated factor `(y + 1)²` lies entirely in the content in `x`. -/
  emitFactor "factor/repeated-in-content" "lex" ((y + 1) ^ 2 * (x + y))
  /- Recombination: at every shell point one of the factors
  `x² - g_j(y)·x - c_j` has a split image, so the shell images have more
  factors than the product (two factors with three images, three with up to
  five). The prime-coordinate phase then finds a point with exactly as many
  images as factors. -/
  let r1 := x ^ 2 - (y ^ 3 - y) * x - 1
  let r2 := x ^ 2 - C 2 * (y ^ 2 - 4) * x - 4
  let r3 := x ^ 2 - C 3 * (y ^ 2 - 1) * x - 9
  emitFactor "factor/recombination-two" "lex" (r1 * r2)
  emitFactor "factor/recombination-three" "lex" (r1 * r2 * r3)
  /- Coefficients beyond the starting modulus estimate's comfortable range. -/
  let big : Int := 2 ^ 70
  emitFactor "factor/large-coefficients" "lex"
    ((x + C big * y + 1) * (x - y + C (big + 3)))
  /- Every point with `|y| ≤ 6` has a non-squarefree image, so the point
  search must reach the outermost default shells. -/
  let g := (List.range 6).foldl
    (fun acc k => acc * (y * y - C (Int.ofNat ((k + 1) * (k + 1))))) y
  emitFactor "factor/far-points" "lex" (((x + 1) ^ 2 + g * (x + 3)) * (x + y + 2))

  /- Wang's assignment counted against the image content: the second factor's
  image content is even whenever `u, v, t` are odd, and so is the value of
  the leading-coefficient factor `uv - t`. -/
  let w7 : Fin 7 → MvPoly 7 Int Mono.lex := fun j => X j
  let (x7, u7, v7, t7, s7, ww7, z7) := (w7 0, w7 1, w7 2, w7 3, w7 4, w7 5, w7 6)
  emitFactor "factor/image-content" "lex"
    ((x7 * u7 * v7 - s7 * v7 * t7 + s7 * t7) *
      (x7 ^ 2 * ww7 * (u7 * v7 - t7) - x7 * z7 * v7 * (u7 * v7 - t7) +
        z7 * v7 * t7 * s7 * (v7 - 1)))

  /- Repeated dense factors: the squarefree decomposition's gcds that find
  them are not coprime. -/
  let f2 := x ^ 2 * y ^ 2 - C 3 * x * y ^ 2 + C 2 * x ^ 2 * y + y ^ 2 - x + 5
  let g2 := x ^ 2 * y - C 2 * x * y + y ^ 2 + C 3 * x - 4
  emitFactor "factor/repeated-dense-square" "lex" (f2 ^ 2 * g2)
  let a3 : MvPoly 3 Int Mono.lex := X 0
  let b3 : MvPoly 3 Int Mono.lex := X 1
  let c3 : MvPoly 3 Int Mono.lex := X 2
  let f3 := a3 * b3 * c3 + C 2 * a3 * b3 - b3 * c3 + C 3 * a3 * c3 + a3 - c3 + 2
  let g3 := a3 * b3 * c3 - a3 * b3 + C 2 * b3 * c3 + a3 * c3 + b3 + 3
  let h3 := a3 * b3 * c3 + C 3 * a3 * b3 + b3 * c3 - C 2 * a3 * c3 - a3 + b3 - 1
  emitFactor "factor/repeated-dense-square-arity-three" "lex" (f3 ^ 2 * g3)
  emitFactor "factor/repeated-dense-cube-arity-three" "lex" (f3 ^ 3)
  emitFactor "factor/repeated-dense-mixed-arity-three" "lex" (f3 * g3 ^ 2 * h3 ^ 3)
  let a4 : MvPoly 4 Int Mono.lex := X 0
  let b4 : MvPoly 4 Int Mono.lex := X 1
  let c4 : MvPoly 4 Int Mono.lex := X 2
  let d4 : MvPoly 4 Int Mono.lex := X 3
  let f4 := a4 * b4 * c4 * d4 + C 2 * a4 * b4 - c4 * d4 + a4 * d4 + b4 - c4 + 3
  let g4 := a4 * b4 * c4 * d4 - a4 * c4 + C 2 * b4 * d4 + a4 + d4 - 2
  emitFactor "factor/repeated-dense-square-arity-four" "lex" (f4 ^ 2 * g4)

  let gx : MvPoly 2 Int Mono.grlex := X 0
  let gy : MvPoly 2 Int Mono.grlex := X 1
  emitFactor "factor/grlex-order" "grlex"
    ((gx - gy) * (gx + gy + 1))
  let rx : MvPoly 2 Int Mono.grevlex := X 0
  let ry : MvPoly 2 Int Mono.grevlex := X 1
  emitFactor "factor/grevlex-order" "grevlex"
    ((rx - ry) * (rx + ry + 1))

private def emitIrredCases : IO Unit := do
  let x : MvPoly 2 Int Mono.lex := X 0
  let y : MvPoly 2 Int Mono.lex := X 1
  emitIrred "irred/degree-one" "lex" (x + y + 1)
  emitIrred "irred/constant-leading" "lex" (x ^ 2 + y ^ 2 + 1)
  emitIrred "irred/monomial-leading" "lex" (y * x ^ 2 + x + y + 1)
  emitIrred "irred/nonconstant-leading" "lex" ((y + 1) * x ^ 2 + x + y)
  emitIrred "irred/reducible" "lex" ((x + 1) * (y + 1))
  /- Irreducible, but its image is `x² - 1` at every point the image route
  scouts, so only the Kronecker route certifies it. -/
  emitIrred "irred/kronecker-only" "lex"
    (x ^ 2 - y * (y * y - 1) * (y * y - 4) * x - 1)
  let x3 : MvPoly 3 Int Mono.lex := X 0
  emitIrred "irred/arity-three" "lex" (x3 + X 1 + X 2 + 1)
  /- Degree two in every variable, so no `degreeOne` certificate applies. -/
  emitIrred "irred/arity-three-monomial-leading" "lex"
    (X 1 ^ 2 * x3 ^ 2 + x3 + X 2 ^ 2 + 1)
  emitIrred "irred/arity-three-nonconstant-leading" "lex"
    ((X 1 ^ 2 + X 2 ^ 2) * x3 ^ 2 + x3 + X 1 ^ 2 + 1)
  let x4 : MvPoly 4 Int Mono.lex := X 0
  emitIrred "irred/arity-four" "lex" (x4 + X 1 + X 2 + X 3 + 1)
  let x5 : MvPoly 5 Int Mono.lex := X 0
  emitIrred "irred/arity-five" "lex" (x5 + X 1 + X 2 + X 3 + X 4 + 1)

private def emitPointCases : IO Unit := do
  let x : MvPoly 2 Int Mono.lex := X 0
  let y : MvPoly 2 Int Mono.lex := X 1
  let atZero : Fin 1 → Int := fun _ => 0
  let atNegOne : Fin 1 → Int := fun _ => -1
  let atOne : Fin 1 → Int := fun _ => 1
  let atFive : Fin 1 → Int := fun _ => 5
  emitPoint "point/degree-drop" atZero (y * x + 1)
  emitPoint "point/not-squarefree" atZero ((x + 1) ^ 2 + y)
  emitPoint "point/unlucky-split" atNegOne (x ^ 2 + y)
  emitPoint "point/unlucky-recovery" atOne (x ^ 2 + y)
  /- The leading coefficients `y + 1` and `y + 2` evaluate to `1` and `2` at
  the origin; the unit value cannot carry Wang's non-divisor condition. -/
  emitPoint "point/leading-unit-value" atZero
    (((y + 1) * x + 1) * ((y + 2) * x + 3))
  emitFactor "factor/leading-unit-value" "lex"
    (((y + 1) * x + 1) * ((y + 2) * x + 3))
  /- One image factor needs no assignment, although the leading
  coefficient `y + 1` evaluates to the unit `1`. -/
  emitPoint "point/one-factor-unit-value" atZero ((y + 1) * x + 1)
  emitPoint "point/split-leading-content" atFive
    ((C 2 * y * x + 1) * (C 3 * x + y))

end Hex.MvFactorEmit

def main : IO Unit := do
  Hex.MvFactorEmit.emitStructural
  Hex.MvFactorEmit.emitFactorCases
  Hex.MvFactorEmit.emitIrredCases
  Hex.MvFactorEmit.emitPointCases
