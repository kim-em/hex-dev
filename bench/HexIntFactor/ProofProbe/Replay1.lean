/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexIntFactor.ProofProbe.Support

public section
namespace Hex.IntFactor.ProofProbe
theorem replay1 : Hex.Nat.checkFactorization (replayCase 1) = true := by
  decide +kernel

/-- info: 'Hex.IntFactor.ProofProbe.replay1' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms replay1
end Hex.IntFactor.ProofProbe
