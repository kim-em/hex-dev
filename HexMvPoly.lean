/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.Mono
public import HexMvPoly.BlockOrder
public import HexMvPoly.Basic
public import HexMvPoly.DenseMul
public import HexMvPoly.Operations
public import HexMvPoly.Query
public import HexMvPoly.Eval
public import HexMvPoly.Structural
public import HexMvPoly.Recursive
public import HexMvPoly.Ring
public import HexMvPoly.Heap
public import HexMvPoly.HeapMul
public import HexMvPoly.HeapDiv
public import HexMvPoly.Kernel
public import HexMvPoly.KernelMap
public import HexMvPoly.KernelResidue
public import HexMvPoly.KernelResidue.Denote

public section

/-!
Canonical distributed multivariate polynomials with a fixed finite arity
and an explicit monomial comparator.
-/
