/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexReflect.ProofProbe.Support

/-!
Literal powers and a product with many monomials, whose proofs the kernel
replays: a monomial power, powers of sums (powered by squaring in the kernel
replay), and the product `(x₀ + 1) ⋯ (x₇ + 1)` of the `runConvert` family at
`n = 8`, with 256 terms.
-/

namespace Hex.Reflect.ProofProbe

open Lean Meta

/-- info: terms [1, 31, 66, 256] -/
#guard_msgs in
run_meta withAtoms 8 fun xs => do
  let x := xs[0]!
  let y := xs[1]!
  let one ← intLit 1
  let product ← (xs.extract 1 8).foldlM (fun acc v => do mul acc (← add v one))
    (← add x one)
  let inputs := #[← pow x 4096, ← pow (← add x one) 30,
    ← pow (← add (← add x y) one) 10, product]
  let counts ← proveBatch `Hex.Reflect.ProofProbe.power xs inputs
  logInfo m!"terms {counts.toList}"

end Hex.Reflect.ProofProbe
