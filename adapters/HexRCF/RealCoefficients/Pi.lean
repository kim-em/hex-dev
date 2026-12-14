/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.RealCoefficients
public import Mathlib.Analysis.Real.Pi.Bounds

public section

/-! An `rcf_constant` registration of `Real.pi` from Mathlib's twenty-digit
bounds `Real.pi_gt_d20` and `Real.pi_lt_d20`. The enclosure has width `10⁻²⁰`
at every request. Import this module to use `π` in `rcf` goals; it is not
imported by `HexRCF.RealCoefficients`, since a second registration of `π`
would be rejected as a duplicate. -/

namespace Hex.RCF.RealCoefficients

open Hex.OrderedFn.Oracle

/-- `π` lies in `[3.14159265358979323846, 3.14159265358979323847]`. -/
@[expose] def piBounds (_ : Rat) : Bounds :=
  ⟨mkRat 314159265358979323846 (10 ^ 20), mkRat 314159265358979323847 (10 ^ 20), by
    norm_num⟩

@[rcf_constant, expose] def pi : Registration Real.pi where
  version := 1
  approximation := piBounds
  containment _ _ := by
    norm_num [Contains, piBounds]
    constructor
    · linarith [Real.pi_gt_d20]
    · linarith [Real.pi_lt_d20]

end Hex.RCF.RealCoefficients
