/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexGraphIso.SparseProofProbe.Support
public meta import HexGraphIso.SparseProofProbe.Support

public section

/-! Optional manual negative CFI replay, with the dense probe's larger limits. -/

set_option maxRecDepth 4000000
set_option maxHeartbeats 40000000

open Hex.GraphIso Hex.GraphIso.SparseProofProbe in
theorem Hex.GraphIso.Diagnostics.sparseCfi : ¬ Sparse.Isomorphic (cfi false) (cfi true) := by
  graph_iso (maxSearchNodes := 100000000) (maxCertRecords := 100000000)

/-- info: 'Hex.GraphIso.Diagnostics.sparseCfi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.GraphIso.Diagnostics.sparseCfi
