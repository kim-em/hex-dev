/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHenselTheory.Irred
public import HexMvHenselTheory.Coordinates
public import HexMvHenselTheory.Ideal
public import HexMvHenselTheory.Correspondence
public import HexMvHenselTheory.Bound

public section

/-!
`HexMvHenselTheory` states the multivariate Hensel lifting objects in
Mathlib's language: Mathlib-free irreducibility is `Irreducible`, the
evaluation and box ideals are Mathlib ideals, and the checked lift statements
are transported to `MvPolynomial (Fin (n + 1)) ℤ`.
-/
