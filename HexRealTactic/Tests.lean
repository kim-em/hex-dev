/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-!
# Tests of the `rcf` front-end

Representative goals of each method, the `method`, `methods` and hint options, and the errors
when no method proves the goal. Goals with closed real coefficients need the development adapter
`HexRCF.RealCoefficients`; they are tested in `conformance/HexRealTactic/Coefficients.lean`. -/

namespace Hex.RealTactic.Tests

/-! ## The univariate method -/

example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf
example : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = 2 := by rcf
example : ∀ x : ℝ, x ^ 6 - 3 * x ^ 2 + 3 > 0 := by rcf
/-! ## Virtual substitution -/

public theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by rcf
example : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by rcf
/-- Hypotheses are hints for `virtual_subst`. -/
example (b : ℝ) (h : b ^ 2 < 4) : ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by rcf [h]
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by rcf [h]

/-! ## Coverings -/

public theorem two_circles :
    ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 := by rcf
example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by rcf
example (x : ℝ) (hx : x * x = 1) : ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by rcf
example (n : Nat) (_hn : n = 0) (x : ℝ) (hx : x * x < 0) : x > 5 := by rcf

/-! ## Cylindrical algebraic decomposition -/

public theorem sqrt_exists : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf
example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by rcf
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by rcf
example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by rcf

/-! ## Pinning and restricting the method

A pinned method runs even where the shape pass would skip it, and its own error is reported
verbatim. Each method's false verdict below has its own wording, so each test shows that its
method, and only it, ran. -/

/-- error: rcf: the existential sentence is false. Every relevant decomposition
cell was checked and found false, so there is no witness -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .rcf)

/-- error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only) -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .virtualSubst)

/-- error: nra: the goal is false; the formula has no real solution -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .nra)

/-- error: cad: the goal is false -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .cad)

-- Each method proves a univariate goal when pinned.
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .rcf)
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .virtualSubst)
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .nra)
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .cad)

/-- error: nra: the goal body is not quantifier-free -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf (method := .nra)

example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf (methods := [.cad])

/-! ## Errors -/

/-- error: rcf: the goal is false, so no other method was tried.
rcf: failed: rcf: the existential sentence is false. Every relevant decomposition
cell was checked and found false, so there is no witness -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf

/-- error: rcf: no method proved the goal.
rcf: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not applicable: it needs one block of quantifiers that are all `∀` or all `∃`
cad: not allowed by `methods` -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf (methods := [.nra])

/-- error: rcf: no method proved the goal.
rcf: not applicable: it needs exactly one quantified real variable, and the goal has 2
virtual_subst: failed: virtual_subst: degreeExceeded: `y` has degree 5, above the quadratic bound 2; residual prefix `∀ ∃`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 5, above the quadratic bound 2. The rcf fallback declined: it needs exactly one remaining quantifier.
nra: not applicable: it needs one block of quantifiers that are all `∀` or all `∃`
cad: failed: cad: failed: projection exceeds the degree budget -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0 := by rcf

/-! ## Shapes and hypotheses -/

/-- An antecedent between two universal binders keeps one block, so `nra` applies. -/
example : ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < x + y ^ 2 := by rcf (methods := [.nra])

/-- The univariate method ignores `h` and finds the goal false; since it did not see every
hypothesis, dispatch goes on, and `virtual_subst` proves the goal from `h`. -/
example (h : (1 : ℝ) < 0) : ∀ x : ℝ, x ^ 2 < 0 := by rcf

/-- `virtual_subst` fails with the cubic hypothesis `h` and succeeds without it. -/
example (x y : ℝ) (_h : y ^ 3 = x) : x ^ 2 + 1 > 0 := by rcf (methods := [.virtualSubst])

/-- A local definition is unfolded before the shape is read. -/
example : ∀ x : ℝ, let c := (2 : ℝ); x ^ 2 + c > 0 := by rcf

-- Dispatch bounds the determinant size of `nra`, so this hopeless search refuses at once
-- instead of running for over a minute, and `cad` still runs.
/-- error: rcf: no method proved the goal.
rcf: not applicable: it needs exactly one quantified real variable, and the goal has 2
virtual_subst: failed: virtual_subst: degreeExceeded: `y` has degree 4, above the quadratic bound 2; residual prefix `∀ ∀`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 4, above the quadratic bound 2. The rcf fallback declined: it needs exactly one remaining quantifier.
nra: failed: nra: failed: projection determinant budget exhausted (dispatch limits `nra` to determinant size 6; `(method := .nra)` runs it with the default determinant size)
cad: failed: cad: failed: projection exceeds the degree budget -/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by rcf

-- `cells` reaches the coverings search.
/-- error: nra: failed: cell budget exhausted -/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by rcf (method := .nra) (cells := 1)

example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by rcf (method := .nra) (cells := 20000)

/-! ## The method tactics remain available -/

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by nra
example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by cad

/-- info: 'Hex.RealTactic.Tests.amGm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amGm

/-- info: 'Hex.RealTactic.Tests.two_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_circles

/-- info: 'Hex.RealTactic.Tests.sqrt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_exists

end Hex.RealTactic.Tests
