/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib
public import HexRealCoefficients

public section

/-! Checks that all of Mathlib can be imported alongside `HexRealCoefficients`, which brings
in the `rcf` front end and its closed coefficients, as a user's file does. This file is not a `module`, so it loads
every transitive import, private ones included: a Tau Ceti or Hex declaration that duplicates
a Mathlib one fails here. -/

namespace Hex.RealTactic.MathlibImport

example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf
example : √2 < (1.4143 : ℝ) := by rcf
example : (3.14 : ℝ) < Real.pi := by rcf

end Hex.RealTactic.MathlibImport
