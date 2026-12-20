/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexPoly.Dense
public import HexPoly.Euclid
public import HexPoly.Lcm
public import HexPoly.Field
public import HexPoly.Coprime
public import HexPoly.Instances
public import HexPoly.Monic
public import HexPoly.Operations
public import HexPoly.Interpret
public import HexPoly.PseudoDiv
public import HexPoly.PseudoGcd
public import HexPoly.PseudoInterpret
public import HexPoly.Charge
public import HexPoly.Tick

public section

/-! Dense polynomial support for the Hex project. The library exposes the normalized
array-backed representation together with basic constructors, structural queries, arithmetic,
Euclidean-algorithm helpers, and CRT/content operations. -/
