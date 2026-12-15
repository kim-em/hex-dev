/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Mathlib
import HexRealTactic
import HexRCF.RealCoefficients
import HexRCF.RealCoefficients.Pi

/-! Checks that all of Mathlib can be imported alongside the `rcf` front end and its
closed-coefficient adapters, as a user's file does. This file is not a `module`, so it loads
every transitive import, private ones included: a Tau Ceti or Hex declaration that duplicates
a Mathlib one fails here. -/

namespace Hex.RealTactic.MathlibImport

example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf
example : √2 < (1.4143 : ℝ) := by rcf
example : (3.14 : ℝ) < Real.pi := by rcf

end Hex.RealTactic.MathlibImport
