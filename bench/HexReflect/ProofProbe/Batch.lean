/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.ProofProbe.Support

public section

/-!
A batch of 64 constant-size inputs over four shared atoms, the input shape of
the `runSession` benchmark family: entry `i` is
`x_(i % 4) * x_((i + 1) % 4) + (i + 1)`. One sealed environment serves every
entry, and every proof is kernel-checked.
-/

namespace Hex.Reflect.ProofProbe

open Lean Meta

/-- info: entries 64, terms per entry [2] -/
#guard_msgs in
run_meta withAtoms 4 fun xs => do
  let mut inputs := #[]
  for i in [0:64] do
    inputs := inputs.push (← add (← mul xs[i % 4]! xs[(i + 1) % 4]!) (← intLit (i + 1)))
  let counts ← proveBatch `Hex.Reflect.ProofProbe.batch xs inputs
  logInfo m!"entries {counts.size}, terms per entry {counts.toList.eraseDups}"

/--
info: 'Hex.Reflect.ProofProbe.batch.e63' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms batch.e63

end Hex.Reflect.ProofProbe
