/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Basic.Sign.Defs

/-!
# Integer signs

The native layers record the sign of a value as an integer in `{-1, 0, 1}`.
`cast_sign_eq_zero` reads a zero integer sign as equality to zero.
-/

public section

namespace Hex.RealClosure

/-- The integer sign of `a` is zero exactly when `a` is zero. -/
theorem cast_sign_eq_zero {A : Type*} [Zero A] [LinearOrder A] (a : A) :
    (SignType.sign a : Int) = 0 ↔ a = 0 := by
  constructor
  · intro zero
    apply sign_eq_zero_iff.mp
    cases sign : SignType.sign a <;> simp_all
  · rintro rfl
    simp

end Hex.RealClosure
