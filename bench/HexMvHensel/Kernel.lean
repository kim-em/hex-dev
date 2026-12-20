/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel

public section

/-!
Kernel-only replay probes for the `hex-mv-hensel` certificate checker.

`check` is the whole kernel closure: `r - 1` multiplications, `r` image
evaluations and `r` leading-coefficient extractions. Each case pairs a valid
certificate, replayed by `decide +kernel`, with a copy whose one changed field
the checker must reject: two factors, five factors, nonconstant leading
coefficients, and a certificate whose product identity is off by one
coefficient. No producer runs and nothing is evaluated natively.

The witness is not part of the replay closure, so the inputs carry an empty
witness list.
-/

namespace Hex.MvHenselBench.Kernel

open Hex
open Hex.MvPoly
open Hex.MvHensel

private abbrev P2 := MvPoly 2 Int Mono.lex
private abbrev P1 := MvPoly 1 Int Mono.lex

private def prime5 : ZMod64.Prime where
  m := 5
  bounds := { pPos := by omega, pLtR := by decide }
  prime := Hex.Nat.isPrimeTrial_isPrime (by decide)

private def x : P2 := X 0
private def y : P2 := X 1

private def atOne : Fin 1 → Int := fun _ => 1

private def setup : Setup 1 :=
  { main := 0, point := atOne, prime := prime5, exponent := 2 }

/-- An input whose target is the product of `factors`, with the images and
leading coefficients written out as the producer would supply them. -/
private def inputFor (factors : List P2) (images : List ZPoly)
    (leading : List P1) : Input 1 Mono.lex Mono.lex :=
  { setup := setup
    target := mvProduct factors
    images := images
    leading := leading
    witness := [] }

/-! # Two factors -/

private def two : List P2 := [x + y, x - y + 3]

private def twoInput : Input 1 Mono.lex Mono.lex :=
  inputFor two [DensePoly.ofCoeffs #[1, 1], DensePoly.ofCoeffs #[2, 1]] [1, 1]

example : check twoInput ⟨two⟩ = true := by decide +kernel

/-- Swapping the factors breaks the per-index image condition. -/
example : check twoInput ⟨two.reverse⟩ = false := by decide +kernel

/-! # Five factors -/

private def five : List P2 :=
  [x + y, x + C 2 * y, x - y, x + 3, x + y + 1]

private def fiveInput : Input 1 Mono.lex Mono.lex :=
  inputFor five
    [DensePoly.ofCoeffs #[1, 1], DensePoly.ofCoeffs #[2, 1],
     DensePoly.ofCoeffs #[-1, 1], DensePoly.ofCoeffs #[3, 1],
     DensePoly.ofCoeffs #[2, 1]]
    [1, 1, 1, 1, 1]

example : check fiveInput ⟨five⟩ = true := by decide +kernel

/-- Dropping a factor breaks the length condition. -/
example : check fiveInput ⟨five.take 4⟩ = false := by decide +kernel

/-! # Nonconstant leading coefficients -/

private def yl : P1 := X 0

private def leading : List P2 := [(y + 1) * x + 1, (y + 2) * x + y]

private def leadingInput : Input 1 Mono.lex Mono.lex :=
  inputFor leading [DensePoly.ofCoeffs #[1, 2], DensePoly.ofCoeffs #[1, 3]]
    [yl + 1, yl + 2]

example : check leadingInput ⟨leading⟩ = true := by decide +kernel

/-- Moving a unit between the factors keeps the product and the images up to
sign but changes both leading coefficients. -/
example : check leadingInput ⟨[-((y + 1) * x + 1), -((y + 2) * x + y)]⟩ = false := by
  decide +kernel

/-! # Product off by one coefficient -/

/-- The certificate's factors multiply to a target one larger in the
constant coefficient than the input's. -/
private def offInput : Input 1 Mono.lex Mono.lex :=
  { twoInput with target := mvProduct two + 1 }

example : check offInput ⟨two⟩ = false := by decide +kernel

end Hex.MvHenselBench.Kernel
