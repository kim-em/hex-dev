/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.Coverings
set_option maxRecDepth 100000

def f : KPoly := [([2, 8], -3), ([2, 7], 3), ([2, 6], 2), ([2, 5], 1), ([2, 4], 1), ([2, 3], -1), ([2, 2], -2), ([2, 1], -3), ([2, 0], 3), ([1, 8], 1), ([1, 7], 1), ([1, 6], -1), ([1, 5], -2), ([1, 4], -3), ([1, 3], 3), ([1, 2], 2), ([1, 1], 1), ([1, 0], 1), ([0, 8], -2), ([0, 7], -3), ([0, 6], 3), ([0, 5], 2), ([0, 4], 1), ([0, 3], 1), ([0, 2], -1), ([0, 1], -2), ([0, 0], -3)]
def expected : BPoly := DensePoly.ofCoeffs #[DensePoly.ofCoeffs #[-7, 8, 3], DensePoly.ofCoeffs #[-9, -4, -3], DensePoly.ofCoeffs #[-2, 0, -2], DensePoly.ofCoeffs #[9, 4, -1], DensePoly.ofCoeffs #[-1, -4, 1], DensePoly.ofCoeffs #[5, -2, 1], DensePoly.ofCoeffs #[12, 2, 2], DensePoly.ofCoeffs #[-7, 8, 3], DensePoly.ofCoeffs #[-9, -4, -3]]
theorem t : BPoly.beq (LiteralSample.specialize [(DensePoly.ofCoeffs #[1, 1], 2)] 2 f) expected = true := by decide +kernel
