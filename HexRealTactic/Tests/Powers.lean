/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-! # Tests of the `rcf` front-end: large literal powers -/

namespace Hex.RealTactic.Tests

set_option rcf.times false

/-! ## Large literal powers

The kernel checks each proof. A numeral with thousands of bits once sent its
definitional-equality checks past the kernel's recursion limit (#11669). -/

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (2000 : ℕ) > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (200 : ℕ) > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + ((3 : ℝ) ^ (500 : ℕ)) ^ 4 > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (10337 : ℕ) > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (41348 : ℕ) > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (41348 : ℕ) > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + ((3 : ℝ) ^ (2584 : ℕ)) ^ 4 > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, 0 < x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) ≥ 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, 0 ≤ x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) ≠ 0 := by rcf
set_option maxHeartbeats 1000 in
example : ∃ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) = (3 : ℝ) ^ (10337 : ℕ) := by rcf

/-- An order instance definitionally equal to Mathlib's but written differently. The reifier
relates the two instances, not the two comparisons. -/
@[reducible] def etaLT : LT ℝ := ⟨fun a b => b > a⟩

set_option maxHeartbeats 1000 in
example : ∀ x : ℝ, @LT.lt ℝ etaLT 0 (x ^ 2 + (3 : ℝ) ^ (8202 : ℕ)) := by rcf

/-- The real line under another name. -/
abbrev Line := ℝ

set_option maxHeartbeats 1000 in
example : ∀ x : ℝ, @LT.lt Line etaLT (0 : ℝ) (x ^ 2 + (3 : ℝ) ^ (8202 : ℕ)) := by
  rcf (method := .virtualSubst)

-- `((2 ^ 64) ^ 64) ^ 64` is `2 ^ 262144`, of 262145 bits, above the default coefficient-bit limit
-- of `2 ^ 18`. Only `2 ^ 64` is a literal power; the outer two are powers of a constant base,
-- which normalization squares without charging the limit, so `psatz` and virtual substitution
-- reach the goal, and virtual substitution finds it false.
/--
error: virtual_subst: the closed computation is false
Counterexample (checked by norm_num): x = a rational of 262146 bits near -2^262144, too large to print
-/
#guard_msgs in
example : ∀ x : ℝ, x + (((2 : ℝ) ^ 64) ^ 64) ^ 64 ≥ 0 := by rcf (method := .virtualSubst)
-- The numeral `2 ^ 258048`, of 258049 bits, under the coefficient-bit limit: each product
-- coefficient converts to binary64 at once, so `psatz` ends within a small heartbeat allowance
-- (#12031).
/--
error: psatz: ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : ∀ x : ℝ, x + (((2 : ℝ) ^ 64) ^ 64) ^ 63 ≥ 0 := by rcf (method := .psatz)
/--
error: rcf: the goal is false, so no further method was tried.
  univariate     coefficient bits (fixed limit) exceeded: limit 262144, requested 262145
  psatz          coefficient bits exceeded: limit 262144, requested 262145; no Positivstellensatz certificate
  virtual_subst  the closed computation is false
Counterexample (checked by norm_num): x = a rational of 262146 bits near -2^262144, too large to print
-/
#guard_msgs in
example : ∀ x : ℝ, x + (((2 : ℝ) ^ 64) ^ 64) ^ 64 ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + (((2 : ℝ) ^ 64) ^ 64) ^ 64 > 0 := by rcf (method := .virtualSubst)

end Hex.RealTactic.Tests
