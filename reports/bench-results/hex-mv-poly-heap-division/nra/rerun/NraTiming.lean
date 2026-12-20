/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoveringsTheory.Tactic

set_option profiler true
set_option profiler.threshold 0

theorem nra_g1_0 : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by nra
theorem nra_g1_1 : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by nra
theorem nra_g1_2 : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by nra
theorem nra_g1_3 : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by nra
theorem nra_g1_4 : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by nra
theorem nra_g2_0 : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra
theorem nra_g2_1 : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra
theorem nra_g2_2 : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra
theorem nra_g2_3 : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra
theorem nra_g2_4 : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra
theorem nra_g3_0 : ∀ x : ℝ, x * x * x * x * x * x + 2 > 0 := by nra
theorem nra_g3_1 : ∀ x : ℝ, x * x * x * x * x * x + 2 > 0 := by nra
theorem nra_g3_2 : ∀ x : ℝ, x * x * x * x * x * x + 2 > 0 := by nra
theorem nra_g3_3 : ∀ x : ℝ, x * x * x * x * x * x + 2 > 0 := by nra
theorem nra_g3_4 : ∀ x : ℝ, x * x * x * x * x * x + 2 > 0 := by nra
