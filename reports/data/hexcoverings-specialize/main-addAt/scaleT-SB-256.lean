/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.Coverings
def P : BPoly := DensePoly.ofCoeffs ((List.map LiteralSample.constZ [-3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1, 2, 3, -3, -2, -1, 1, 1]).toArray)
theorem t : ((DensePoly.ofCoeffs ((P.toArray.toList.map (LiteralSample.constZ 2 * ·)).toArray)).toArray.size == 257) = true := by decide +kernel
