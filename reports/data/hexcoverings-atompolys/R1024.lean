/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.Coverings Hex.RealFormula

/-- A right-deep conjunction of `n + 1` atoms. -/
def chain : Nat → Kernel.Body
  | 0 => .atom [([1], 1)] .lt
  | n + 1 => .and (.atom [([n + 2], 1)] .lt) (chain n)

theorem t : (Kernel.atomPolys (chain 1023)).length == 1024 := by decide +kernel
