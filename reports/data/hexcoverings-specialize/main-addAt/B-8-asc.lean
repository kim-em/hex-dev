/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.Coverings

/-- One pass over terms in increasing x-degree, building the coefficients reversed. -/
def goR : Nat → List ZPoly → List (List Nat × Int) → List ZPoly
  | _, acc, [] => acc
  | i, acc, (e, c) :: rest =>
    let d := e.headD 0
    if d + 1 = i then
      match acc with
      | a :: as => goR i ((a + LiteralSample.constZ c) :: as) rest
      | [] => goR i [LiteralSample.constZ c] rest
    else goR (d + 1) (LiteralSample.constZ c :: (List.replicate (d - i) 0 ++ acc)) rest

def bucket (f : KPoly) : BPoly := DensePoly.ofCoeffs (goR 0 [] f).reverse.toArray

def f : KPoly := [([0], -3), ([1], -2), ([2], -1), ([3], 1), ([4], 1), ([5], 2), ([6], 3), ([7], -3), ([8], -2)]
def expected : BPoly := DensePoly.ofCoeffs (#[-3, -2, -1, 1, 1, 2, 3, -3, -2].map LiteralSample.constZ)
theorem t : (bucket f) == expected := by decide +kernel
