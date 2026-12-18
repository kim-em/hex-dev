/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexReflect.ProofProbe.Support

/-!
Literal powers and a product with many monomials, whose proofs the kernel
replays: a monomial power, powers of sums, and the product
`(x₀ + 1) ⋯ (x₇ + 1)` of the `runConvert` family at `n = 8`, with 256 terms.

The last two probes are regressions for powers whose kernel replay through
core's `Poly.pow` nests one product per unit of the exponent and stops with
`(kernel) deep recursion detected`. At the default `maxRecDepth` of 512, core's
`Expr.toPoly` replays `(x₀ * x₁) ^ n` and `(x₀ + 1) ^ n` over `Int` at `n = 350`
and stops at `n = 400`, and core's `Expr.toPolyC` replays `(1 + x₀) ^ n` over
`ZMod64 2` at `n = 450` and stops at `n = 512`, and `(x₀ * x₁) ^ n` stops at
`n = 600`. `normalize` squares a base with one term, so `(x₀ * x₁) ^ 1000` over
`Int` and `(x₀ * x₁) ^ 600` over `ZMod64 2` replay at the default limit. It
multiplies any other base in runs of `powRun` products, so its depth does not
grow with the exponent: `(1 + x₀) ^ 128` over `ZMod64 2` replays at
`maxRecDepth` 128, and at 80, where core's `Expr.toPolyC` needs 256 (at 128 it
replays `n = 120` and stops from `n = 128`). The lowered limit keeps that probe
under a second; a base with several terms past `n = 400` at the default limit
costs tens of seconds in the kernel either way.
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

/-- info: terms [1] -/
#guard_msgs in
run_meta withAtoms 2 fun xs => do
  let counts ← proveBatch `Hex.Reflect.ProofProbe.monomialPower xs
    #[← pow (← mul xs[0]! xs[1]!) 1000]
  logInfo m!"terms {counts.toList}"

/-- `ZMod64 2`. -/
def zmod2 : Expr := mkApp2 (mkConst ``Hex.ZMod64) (mkNatLit 2) (mkConst ``Hex.ZMod64.boundsTwo)

/-- info: terms [1] -/
#guard_msgs in
run_meta withAtomsOf zmod2 2 fun xs => do
  let counts ← proveBatch `Hex.Reflect.ProofProbe.residueMonomialPower xs
    #[← pow (← mul xs[0]! xs[1]!) 600]
  logInfo m!"terms {counts.toList}"

/-- info: terms [2] -/
#guard_msgs in
set_option maxRecDepth 128 in
run_meta withAtomsOf zmod2 1 fun xs => do
  let one ← mkAppOptM ``OfNat.ofNat #[zmod2, mkRawNatLit 1, none]
  let counts ← proveBatch `Hex.Reflect.ProofProbe.residueRunPower xs
    #[← pow (← add one xs[0]!) 128]
  logInfo m!"terms {counts.toList}"

end Hex.Reflect.ProofProbe
