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
`irreducibility` on dense trivariate inputs: an `MvPoly` certified by an
irreducible image, and an `MvPolynomial (Fin 3) ℤ` goal.
-/

namespace HexMvFactorTheory.ProofProbe.Irreducible3

open Hex

abbrev P := MvPoly 3 Int Mono.lex

def x : P := MvPoly.X 0
def y : P := MvPoly.X 1
def z : P := MvPoly.X 2

def g : P := x ^ 3 * y + y ^ 2 * z ^ 2 + x * z ^ 3 + 2 * x * y * z + 5

theorem g_irred : MvHensel.Irred g := irreducibility g

open MvPolynomial in
theorem h_irred :
    Irreducible (X 0 ^ 4 + X 1 ^ 3 * X 2 + X 2 ^ 2 - 7 * X 0 * X 1 + 1 :
      MvPolynomial (Fin 3) ℤ) := by
  irreducibility

end HexMvFactorTheory.ProofProbe.Irreducible3
