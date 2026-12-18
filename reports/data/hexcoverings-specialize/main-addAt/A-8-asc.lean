/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.Coverings

def f : KPoly := [([0], -3), ([1], -2), ([2], -1), ([3], 1), ([4], 1), ([5], 2), ([6], 3), ([7], -3), ([8], -2)]
def expected : BPoly := DensePoly.ofCoeffs (#[-3, -2, -1, 1, 1, 2, 3, -3, -2].map LiteralSample.constZ)
theorem t : (LiteralSample.specialize [] 1 f) == expected := by decide +kernel
