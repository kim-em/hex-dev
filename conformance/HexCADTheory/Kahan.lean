/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Tactic

/-! Kahan's ellipse problem by the `cad` tactic. A manual target outside CI: the kernel
evaluation of its certificate takes several minutes, far past the default heartbeat
budget. -/

set_option maxHeartbeats 0 in
/-- Kahan's ellipse with centre `(c, 0)` and semi-axes `1/4`, `1/8` lies in the unit circle
exactly when `|c| ≤ 3/4`. -/
theorem kahan_centre (c : ℝ) :
    (∀ x y : ℝ, 16 * (x - c) ^ 2 + 64 * y ^ 2 ≤ 1 → x ^ 2 + y ^ 2 ≤ 1) ↔ 16 * c ^ 2 ≤ 9 := by
  cad
