/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcdTheory.Decide
public import HexMvGcdTheory.Gcd
public import HexMvGcdTheory.Squarefree

public section

/-!
`HexMvGcdTheory` transports the checked multivariate gcd, content, exact
division, and characteristic-zero squarefree surfaces of `HexMvGcd` to
Mathlib's `MvPolynomial (Fin n) R`, and supplies the corresponding
decision procedures.
-/
