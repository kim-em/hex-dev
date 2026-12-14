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
The expression arm of `factor_poly` over four atoms of an arbitrary
commutative ring, one of them compound.
-/

namespace HexMvFactorTheory.ProofProbe.Expr4

def fac {R : Type} [CommRing R] (a b c : R) (s : R → R) :=
  factor_poly (a * b - s c + 1) * (a + b * s c) ^ 2 * (a ^ 2 * c - b + 2)

example {R : Type} [CommRing R] (a b c : R) (s : R → R) :
    (fac a b c s).n = 4 := rfl

example {R : Type} [CommRing R] (a b c : R) (s : R → R) :
    (fac a b c s).decomp.factors.length = 3 := rfl

end HexMvFactorTheory.ProofProbe.Expr4
