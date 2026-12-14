/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.RootIndex
public import HexCoveringsTheory.Cell
public import HexCoveringsTheory.Chain
public import HexCoveringsTheory.Kron
public import HexCoveringsTheory.Resultant
public import HexCoveringsTheory.Coordinates
public import HexCoveringsTheory.Ambient
public import HexCoveringsTheory.Enclose
public import HexCoveringsTheory.Model
public import HexCoveringsTheory.Cover
public import HexCoveringsTheory.ResCerts
public import HexCoveringsTheory.Order
public import HexCoveringsTheory.Split
public import HexCoveringsTheory.Analytic
public import HexCoveringsTheory.Lazard
public import HexCoveringsTheory.McCallum
public import HexCoveringsTheory.CoveringMcCallum
public import HexCoveringsTheory.Tactic
public import HexCoveringsTheory.TacticTests

public section

/-! Glue between Hex covering cells and Tau Ceti's Collins delineability theorem, and soundness
of model and refutation certificates, and the `nra` tactic. -/
