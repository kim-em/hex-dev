/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IsRealClosed.Real

public section

/-! Real-closedness of ℝ. Mathlib's `IsRealClosed ℝ` instance from
`Mathlib.FieldTheory.IsRealClosed.Real` is re-exported for the real-root companions. -/

example : IsRealClosed ℝ := inferInstance
