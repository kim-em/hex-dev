/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactorTheory.Correspondence
public import HexMvFactorTheory.FactoredExpr
public import HexMvFactorTheory.FactorTactic
public meta import HexMvFactorTheory.FactorTactic
public import HexMvFactorTheory.Irreducible
public import HexMvFactorTheory.Unique

public section

/-!
`HexMvFactorTheory` identifies the checked multivariate integer
factorization with Mathlib's: it discharges the univariate obligations of
produced certificates, transports the decomposition and irreducibility
checkers to `MvPolynomial (Fin n) ℤ`, proves uniqueness against
`UniqueFactorizationMonoid`, decides `Irreducible` on
`MvPolynomial (Fin n) ℤ`, and registers the multivariate extension of the
`factor_poly` and `irreducibility` tactics.
-/
