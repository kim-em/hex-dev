/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.Coverings
set_option maxRecDepth 100000

def f : KPoly := [([8], -2), ([7], -3), ([6], 3), ([5], 2), ([4], 1), ([3], 1), ([2], -1), ([1], -2), ([0], -3)]
def expected : BPoly := DensePoly.ofCoeffs #[DensePoly.ofCoeffs #[-3], DensePoly.ofCoeffs #[-2], DensePoly.ofCoeffs #[-1], DensePoly.ofCoeffs #[1], DensePoly.ofCoeffs #[1], DensePoly.ofCoeffs #[2], DensePoly.ofCoeffs #[3], DensePoly.ofCoeffs #[-3], DensePoly.ofCoeffs #[-2]]
theorem t : BPoly.beq (LiteralSample.specialize [] 1 f) expected = true := by decide +kernel
