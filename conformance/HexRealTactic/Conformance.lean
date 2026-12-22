/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-!
# Conformance of `rcf`

**Oracle:** none. Each goal's truth value is derived by hand in the comment beside it, from the
algebra of the statement (a completed square, a discriminant, a sign table, an explicit witness or
counterexample), not from running `rcf`.

**Mode:** `always`.

**Covered operations:**
- `rcf` with dispatch (`.auto`);
- `rcf (method := .m)` for each of `.rcf`, `.psatz`, `.virtualSubst`, `.nra`, `.cad`;
- `rcf (methods := [...])`;
- `rcf [h₁, …]` hypothesis hints;
- `rcf (purify := false)`;
- goals over `ℚ` (§ Rational goals);
- universal conjunctions, proved one conjunct at a time.

**Covered properties:**
- soundness at the interface: a true goal is closed, and a false goal is never closed. Each false
  goal below fails, and each pinned method reports its own false verdict;
- a pinned method runs alone. Its error names that method only;
- `methods :=` excludes the methods not listed: a goal only an excluded method decides fails;
- every proof depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Covered edge cases:**
- closed goals with no quantifier;
- a single quantified variable, and the univariate method's coefficient bound;
- alternating quantifiers `∀ ∃`;
- contradictory hypotheses;
- strict and non-strict boundaries at a double root;
- a goal that is false only at one point;
- division, absolute value and `max` (purification);
- a comparison that is not between reals.
-/

namespace Hex.RealTactic.Conformance

set_option rcf.times false

/-! ## Dispatch on true goals -/

-- `x² - 2x + 1 = (x - 1)² ≥ 0`.
public theorem square_nonneg' : ∀ x : ℝ, x ^ 2 - 2 * x + 1 ≥ 0 := by rcf

-- The discriminant of `x² + x + 1` is `1 - 4 < 0`, so it has no real root and is positive.
public theorem no_root : ∀ x : ℝ, x ^ 2 + x + 1 > 0 := by rcf

-- `x² + y² - 2xy = (x - y)² ≥ 0`.
public theorem amgm2 : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf

-- `x = 1` is a witness.
example : ∃ x : ℝ, x ^ 3 - x ^ 2 + x - 1 = 0 := by rcf

-- For every `a`, `y = a` gives `y - a = 0`.
example : ∀ a : ℝ, ∃ y : ℝ, y - a = 0 := by rcf

-- For every `x`, `y = x² + 1` is a witness of `y > x²`.
example : ∀ x : ℝ, ∃ y : ℝ, y > x ^ 2 := by rcf

-- Closed: `2 · 3 = 6 < 7`.
example : (2 : ℝ) * 3 < 7 := by rcf

-- From `0 < a` and `a < b`, `a² < b²` since `b² - a² = (b - a)(b + a)` with both factors positive.
example (a b : ℝ) (ha : 0 < a) (hab : a < b) : a ^ 2 < b ^ 2 := by rcf

-- The hypotheses `x < 0` and `x > 0` are contradictory.
example (x : ℝ) (h₁ : x < 0) (h₂ : x > 0) : x ^ 2 < -1 := by rcf

/-! ## Each method pinned, on a goal it decides -/

-- `(x - 1)² + 1 > 0`.
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .rcf)
-- Pins a current limitation of `psatz`, not intended behaviour: its pool holds the inequality
-- factors and the squares of variable differences only (hex-virtual-subst § Positivstellensatz),
-- so it has no `(x - c)²` term, and with one variable no square at all. Products of the negated
-- goal alone cannot cancel `x²`. If `psatz` learns this goal, flip the case to positive. The other
-- methods pinned above and below prove it.
/-- error: psatz: ladder exhausted -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .psatz)

-- A goal in its pool's reach: the negated goal `2xy - x² - y² > 0` plus the square
-- `(x - y)² ≥ 0` sums to the constant `0` with a strict product.
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf (method := .psatz)
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .virtualSubst)
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .nra)
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .cad)

/-! ## False goals are not closed

`x² - 2x + 1 = (x - 1)²` vanishes at `x = 1`, so the strict inequality fails there. -/

/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 - 2 * x + 1 > 0 := by rcf

-- No real `x` has `x² + 1 ≤ 0`: each pinned method reports its own false verdict.
/-- error: nra: the goal is false -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ, x ^ 2 + 1 ≤ 0 := by rcf (method := .nra)

/-- error: cad: the goal is false -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ, x ^ 2 + 1 ≤ 0 := by rcf (method := .cad)

/-- error: virtual_subst: the closed computation is false -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ, x ^ 2 + 1 ≤ 0 := by rcf (method := .virtualSubst)

-- `y² = x` has no solution at `x = -1`.
/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 2 = x := by rcf

/-! ## Restricting and hinting -/

-- Two quantified variables, so the univariate method does not apply, and it is the only one
-- allowed.
/-- error: rcf: no method proved the goal. -/
#guard_msgs (substring := true) in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 0 := by rcf (methods := [.rcf])

-- `x² + y² ≥ 0` as a sum of squares.
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 0 := by rcf (methods := [.psatz, .cad])

-- From `h : 1 ≤ x`, `x² ≥ x` since `x² - x = x(x - 1) ≥ 0`.
example (x : ℝ) (h : 1 ≤ x) : x ^ 2 ≥ x := by rcf [h]

/-! ## Purification -/

-- `|x| ≥ x` for every real `x`.
example : ∀ x : ℝ, |x| ≥ x := by rcf

-- `max x y ≥ x`.
example : ∀ x y : ℝ, max x y ≥ x := by rcf

-- For `x > 0`, `1 / x > 0`.
example : ∀ x : ℝ, x > 0 → 1 / x > 0 := by rcf

-- Without purification, the absolute value is not polynomial and no method reads the goal.
/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, |x| ≥ x := by rcf (purify := false)

/-! ## Rational goals -/

-- Over `ℚ`: `x < y` gives `(x + y) / 2` strictly between them.
example : ∀ x y : ℚ, x < y → ∃ z : ℚ, x < z ∧ z < y := by rcf

-- Over `ℚ`, a nonlinear goal: `x² = 2` has no rational solution, but `rcf` transfers only linear
-- sentences, so it declines.
/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ¬∃ x : ℚ, x ^ 2 = 2 := by rcf

/-! ## Universal conjunctions -/

-- Both conjuncts hold: `x² + 1 > 0`, and `(x - y)² ≥ 0`.
example : ∀ x y : ℝ, x ^ 2 + 1 > 0 ∧ x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf

-- The second conjunct fails at `x = 0`.
/-- error: rcf: conjunct 2 of 2 -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 ∧ x ^ 2 > 0 := by rcf

/-! ## A comparison that is not real -/

/-- error: rcf: the goal has a comparison whose sides are not real numbers -/
#guard_msgs (substring := true) in
example : (0 : ℕ) = 1 := by rcf

/-! ## Axioms -/

/-- info: 'Hex.RealTactic.Conformance.no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_root

/-- info: 'Hex.RealTactic.Conformance.amgm2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amgm2

end Hex.RealTactic.Conformance
