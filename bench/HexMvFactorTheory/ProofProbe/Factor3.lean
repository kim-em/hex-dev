/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactorTheory.FactorTactic
public meta import HexMvFactorTheory.FactorTactic

public section

/-!
`factor_poly` on a trivariate `MvPoly` with three factors, one repeated, and
a nonconstant leading coefficient, and on the same polynomial written as an
`MvPolynomial (Fin 3) ℤ` expression.
-/

namespace HexMvFactorTheory.ProofProbe.Factor3

open Hex

abbrev P := MvPoly 3 Int Mono.grevlex

def x : P := MvPoly.X 0
def y : P := MvPoly.X 1
def z : P := MvPoly.X 2

def f : P :=
  MvPoly.C 3 * (x * y + z + 1) ^ 2 * (x ^ 2 - y * z + 2) * (y * z ^ 2 - x + 3)

def facF := factor_poly f

example : facF.scalar = 3 := rfl
example : facF.factors.length = 3 := rfl

open MvPolynomial in
noncomputable def facM :=
  factor_poly (C 3 * (X 0 * X 1 + X 2 + 1) ^ 2 * (X 0 ^ 2 - X 1 * X 2 + 2) *
    (X 1 * X 2 ^ 2 - X 0 + 3) : MvPolynomial (Fin 3) ℤ)

example : facM.factors.length = 3 := rfl

end HexMvFactorTheory.ProofProbe.Factor3
