/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealRoots.Basic
open Hex
def p : ZPoly := DensePoly.ofCoeffs ((List.range 1025).map fun i => ((i % 7 : Nat) : Int) - 3).toArray
theorem t : dyadicSign (ZPoly.evalDyadic p ((Dyadic.ofInt 1) >>> (1 : Int))) = -1 := by decide +kernel
