/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory
meta import HexVirtualSubstTheory.Meta

public section

/-! Goals closed by `virtual_subst`, and its refusals. -/

namespace Hex.VirtualSubst.Tests

-- SPEC example 1.
theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst

-- SPEC example 2, by the nested route: each existential is eliminated with
-- `a, b, c` as parameters before the outer universals.
theorem quadRoot : ∀ a b c : ℝ, (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔
    (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by virtual_subst

example : ∀ a : ℝ, (∃ x : ℝ, x ^ 2 = a) ↔ a ≥ 0 := by virtual_subst
-- Quantifier-free biconditionals, closed and under a free parameter.
example : True ↔ (1 : ℝ) < 2 := by virtual_subst
example (x : ℝ) : (x > 0 ↔ 0 < x) ∧ (x = 1 → x ≥ 1) := by virtual_subst
example : (∃ x : ℝ, x ^ 2 < 0) ∨ ∀ y : ℝ, y ^ 2 + 1 > 0 := by virtual_subst

-- SPEC example 3.
theorem halfBound : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst

-- Free real locals are closed universally; selected hypotheses become antecedents.
example (b : ℝ) (h : b ^ 2 < 4) : ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by virtual_subst [h]
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by virtual_subst [h]
example (a b : ℝ) : ∃ x : ℝ, x ^ 2 + a * x - 1 = 0 ∨ b = 7 := by virtual_subst
example : ∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0 := by virtual_subst
example : ∀ x : ℝ, ∃ y : ℝ, y > x ∧ y ^ 2 > 2 := by virtual_subst
example : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by virtual_subst
example : ∃ x : ℝ, x ^ 2 = 2 ∧ x > 0 := by virtual_subst

-- Local definitions are unfolded; only genuine real locals become parameters.
example (x : ℝ) : let y := x + 1; y ^ 2 ≥ 0 := by intro y; virtual_subst
example : let x : ℝ := 1; x = 1 := by intro x; virtual_subst

-- `virtual_subst?` suggests the plain invocation with its options and hypotheses.
/--
info: Try this:
  [apply] virtual_subst (maxSteps := 100) [h]
---
info: route: reflect (nested); 1 parameter(s) closed, 2 binder(s), 6 node(s)
-/
#guard_msgs in
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by virtual_subst? (maxSteps := 100) [h]

/--
info: 'Hex.VirtualSubst.Tests.amGm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amGm

-- SPEC example 4: a one-quantifier residual without parameters goes to `rcf`;
-- with the symbolic parameter `y` it is refused.
theorem cubeRoot : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex) + rcf; 0 parameter(s) closed, 1 binder(s), 1 node(s)
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst?
/--
error: virtual_subst: degreeExceeded: `x` has degree 3, above the quadratic bound 2; residual prefix `∀ ∃`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 3, above the quadratic bound 2. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by virtual_subst
-- Inner quadratic quantifiers are eliminated first; the cubic residual goes to `rcf`.
example : ∃ x : ℝ, (∀ y : ℝ, y ^ 2 + x * y + 1 > 0) ∧ x ^ 3 = 2 := by virtual_subst
example : ∀ x : ℝ, (∃ y : ℝ, y ^ 2 = x) → x ^ 3 + x ≥ 0 := by virtual_subst
example : ∀ x : ℝ, (∃ y : ℝ, x * y ^ 2 + y + 1 = 0) ∨ x ^ 3 > 0 := by virtual_subst
example : ∃ x : ℝ, (∀ y : ℝ, y ^ 2 + x * y + 1 > 0) ∧ x ^ 5 - x - 1 = 0 := by virtual_subst
example (h : (2 : ℝ) > 1) : ∃ x : ℝ, x ^ 3 - 3 * x + 1 = 0 ∧ x > 1 := by virtual_subst [h]
-- A power of a variable is one monomial for the reifier, so `x ^ 1000000000` reaches
-- elimination, and the rcf fallback declines it at the dense-residual guard before the dense
-- translation allocates its coefficients.
/--
error: virtual_subst: degreeExceeded: `x` has degree 1000000000, above the quadratic bound 2; residual prefix `∃`. The nested route also declined: degreeExceeded: the binder at depth 0 has degree 1000000000, above the quadratic bound 2. The rcf fallback declined: dense residual coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 1000000002; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000.
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 1000000000 = 2 := by virtual_subst
-- An exponent of `2 ^ 32` or more on a variable: the reifier's denominator is `1`,
-- whose power the kernel is never asked to evaluate. A denominator above `1` is charged
-- to `coefficientBits` before any power is computed.
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by virtual_subst
/--
error: real-formula: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 20000000000
-/
#guard_msgs in
example : ∃ x y : ℝ, (x / 2) ^ 10000000000 + y < 0 := by virtual_subst
-- A power of the literal `1` or `-1` to an exponent of `2 ^ 32` or more: normalization
-- computes it without `Nat.pow`, so the kernel is not asked for one.
#guard_msgs in
example : ∃ y : ℝ, (1 : ℝ) ^ 10000000000 + y < 0 := by virtual_subst
#guard_msgs in
example : ∃ y : ℝ, (-1 : ℝ) ^ 10000000001 + y < 0 := by virtual_subst
#guard_msgs in
example : ∃ x y : ℝ, (-x) ^ 10000000000 + y < 0 := by virtual_subst
-- A base with a coefficient above one bit is declined before it is squared when its result
-- is past the kernel's numeral limit, and a product of variables to that exponent is declined
-- by degree.
/--
error: real-formula: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 1073741824, requested 10000000001 by a power of a 2-bit coefficient to the exponent 10000000000: its result has more than 1073741824 bits, which the kernel refuses in a numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
example : ∃ x y : ℝ, (2 * x) ^ 10000000000 + y < 0 := by virtual_subst
/--
error: virtual_subst: degreeExceeded: `y` has degree 10000000000, above the quadratic bound 2; residual prefix `∃ ∃`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 10000000000, above the quadratic bound 2. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∃ x y : ℝ, (x * y) ^ 10000000000 - 1 < 0 := by virtual_subst
-- The dense-residual guard counts `e + 1` coefficients per term of exponent `e`.
run_meta do
  let n := Hex.VirtualSubst.Tactic.denseCount (.atom [([1000000000], 1), ([], -2)] .eq)
  unless n == 1000000002 do throwError "denseCount {n}"
  let guard ← Hex.VirtualSubst.Tactic.denseGuard
  unless guard == 200000000 do throwError "denseGuard {guard}"
-- Under an unlimited `maxHeartbeats` the guard is the default limit's, not unbounded.
set_option maxHeartbeats 0 in
run_meta do
  let guard ← Hex.VirtualSubst.Tactic.denseGuard
  unless guard == 200000000 do throwError "denseGuard {guard} under maxHeartbeats 0"
-- SPEC example 1 still closes under an unlimited `maxHeartbeats`.
set_option maxHeartbeats 0 in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst
-- A false residual is reported by `rcf`'s verdict, not proved.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 3 = 2 ∧ x < 0 := by virtual_subst
/--
info: 'Hex.VirtualSubst.Tests.cubeRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cubeRoot

-- Gauss pivots: an equation linear in the eliminated variable, with a constant
-- coefficient, substitutes its root exactly, at any degree.
theorem cubeSubst : ∀ x y : ℝ, y = 2 * x + 1 → y ^ 3 = (2 * x + 1) ^ 3 := by virtual_subst
example : ∀ x : ℝ, ∃ y : ℝ, 3 * y = x ^ 5 := by virtual_subst
-- The kernel replays `2⁶⁴ * (1/2)⁶⁴` and the power by repeated squaring.
example : ∀ x : ℝ, 2 * x = 1 → x ^ 64 > 0 := by virtual_subst
-- The pivot `x = y` leaves `x² = 2 ∧ x³ = 3` in one binder, which goes to `rcf`.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex) + rcf; 0 parameter(s) closed, 2 binder(s), 3 node(s)
-/
#guard_msgs in
example : ∀ x y : ℝ, ¬ (x ^ 2 = 2 ∧ y ^ 3 = 3 ∧ x = y) := by virtual_subst?
-- A false conclusion after the substitution is reported.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x y : ℝ, y = x → y ^ 3 ≥ x := by virtual_subst
/--
info: 'Hex.VirtualSubst.Tests.cubeSubst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cubeSubst

-- Within a block of like quantifiers the pivot variable is eliminated first:
-- `x = 0` leaves `y² = 1`, while `y` innermost has degree three.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex); 0 parameter(s) closed, 2 binder(s), 3 node(s)
-/
#guard_msgs in
example : ∃ x y : ℝ, x = 0 ∧ x * y ^ 3 + y ^ 2 = 1 := by virtual_subst?
-- With `virtual_subst.trace false` the prenex route closes by `Kernel.decide?` instead of the
-- per-step trace.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex); 0 parameter(s) closed, 2 binder(s), 3 node(s)
-/
#guard_msgs in
set_option virtual_subst.trace false in
example : ∃ x y : ℝ, x = 0 ∧ x * y ^ 3 + y ^ 2 = 1 := by virtual_subst?
-- When the ranked order stalls with more than one binder, the reified order is
-- tried: pivoting on `x` leaves `(yz)³ = 1` in two binders, while eliminating
-- `z` and `y` first leaves a cubic in `x` for `rcf`.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex) + rcf; 0 parameter(s) closed, 3 binder(s), 5 node(s)
-/
#guard_msgs in
example : ∃ x y z : ℝ, x = y * z ∧ x ^ 3 = 1 := by virtual_subst?
-- Simplification after each elimination step merges repeated atoms, so the
-- residual handed to `rcf` has 115 nodes rather than 1882, and the kernel
-- replays it in seconds (miniF2F `amc12a_2017_p2`, purified).
/--
info: Try this:
  [apply] virtual_subst [h₂, hρ, hσ]
---
info: route: reflect (prenex) + rcf; 4 parameter(s) closed, 4 binder(s), 115 node(s)
-/
#guard_msgs in
example (x y ρ σ : ℝ) (h₂ : x + y = 4 * (x * y)) (hρ : x ≠ 0 ∧ ρ * x = 1)
    (hσ : y ≠ 0 ∧ σ * y = 1) : ρ + σ = 4 := by
  virtual_subst? [h₂, hρ, hσ]
-- A residual names the source binder of the refused coordinate after a swap.
/--
error: virtual_subst: degreeExceeded: `z` has degree 3, above the quadratic bound 2; residual prefix `∃ ∃`. The nested route also declined: degreeExceeded: the binder at depth 2 has degree 3, above the quadratic bound 2. The rcf fallback declined: it needs exactly one remaining quantifier.
With the reified elimination order (reorder := false): virtual_subst: degreeExceeded: `z` has degree 3, above the quadratic bound 2; residual prefix `∃ ∃ ∃`. The nested route also declined: degreeExceeded: the binder at depth 2 has degree 3, above the quadratic bound 2. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∃ x y z : ℝ, x = 0 ∧ y ^ 4 + z ^ 3 = 1 := by virtual_subst

-- A false goal is reported, not proved.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y := by virtual_subst

-- An unselected hypothesis is not used, so a false computation leaves the goal undecided.
/--
error: virtual_subst: could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
_h : y ≠ 0
  it is not selected: `virtual_subst [h₁, …]` uses only the listed hypotheses
-/
#guard_msgs in
example (y : ℝ) (_h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by virtual_subst

/--
error: virtual_subst: could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
h₁ : (x - 9) / (x + 1) = 2
  it is not selected: `virtual_subst [h₁, …]` uses only the listed hypotheses
-/
#guard_msgs in
example (x : ℝ) (h₀ : x ≠ -1) (h₁ : (x - 9) / (x + 1) = 2) : x = -11 := by virtual_subst [h₀]

/--
error: virtual_subst: stepBudget: more than maxSteps = 1 test points; residual prefix `∀ ∀`. The nested route also declined: stepBudget: more than maxSteps = 1 test points. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (maxSteps := 1)

-- The node and term limits are named with their values when they end an elimination.
/--
error: virtual_subst: sizeEstimate: every binder of the block is estimated to exceed maxNodes = 1 or maxTerms = 1000000 when eliminated; residual prefix `∀ ∀`. The nested route also declined: nodeBudget: the eliminated formula built so far exceeds maxNodes = 1. The rcf fallback declined: it needs exactly one remaining quantifier.
With the reified elimination order (reorder := false): virtual_subst: nodeBudget: the eliminated formula built so far exceeds maxNodes = 1; residual prefix `∀ ∀`. The nested route also declined: nodeBudget: the eliminated formula built so far exceeds maxNodes = 1. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by virtual_subst (maxNodes := 1)

/--
error: virtual_subst: sizeEstimate: every binder of the block is estimated to exceed maxNodes = 1000000 or maxTerms = 1 when eliminated; residual prefix `∀ ∀`. The nested route also declined: termBudget: the eliminated formula built so far exceeds maxTerms = 1. The rcf fallback declined: it needs exactly one remaining quantifier.
With the reified elimination order (reorder := false): virtual_subst: termBudget: the eliminated formula built so far exceeds maxTerms = 1; residual prefix `∀ ∀`. The nested route also declined: termBudget: the eliminated formula built so far exceeds maxTerms = 1. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by virtual_subst (maxTerms := 1)

-- A cubic coordinate with a Gauss pivot that `maxTerms` refuses declines as `pivotBudget`,
-- naming the budgets, not the degree bound; the default budget substitutes the pivot.
/--
error: virtual_subst: pivotBudget: `x` has degree 3 and a Gauss pivot, but every pivot's estimated work exceeds what remains of maxTerms = 1 or its result exceeds maxNodes = 1000000 or maxTerms = 1; residual prefix `∀ ∃`. The nested route also declined: pivotBudget: the binder at depth 1 has degree 3 and a Gauss pivot, but every pivot's estimated work exceeds what remains of maxTerms = 1 or its result exceeds maxNodes = 1000000 or maxTerms = 1. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ y : ℝ, ∃ x : ℝ, 2 * x = y ∧ 8 * x ^ 3 = y ^ 3 := by virtual_subst (maxTerms := 1)
example : ∀ y : ℝ, ∃ x : ℝ, 2 * x = y ∧ 8 * x ^ 3 = y ^ 3 := by virtual_subst

-- The certificate route: the kernel replays each elimination against a
-- simplified proposal.
example : ∀ x : ℝ, x ^ 2 ≥ 0 := by virtual_subst (mode := .certificate)
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by
  virtual_subst (mode := .certificate)
/--
info: Try this:
  [apply] virtual_subst (mode := .certificate)
---
info: route: certificate; 0 parameter(s) closed, 2 binder(s), 2 node(s)
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst? (mode := .certificate)

-- Above the replay budget the producer proposes the exact output, which needs
-- no sign table.
example : ∀ a : ℝ, a = 0 ∨ ∃ x : ℝ, a * x = 1 := by
  virtual_subst (mode := .certificate) (maxReplay := 1)
example : ∀ a : ℝ, a = 0 ∨ ∃ x : ℝ, a * x = 1 := by virtual_subst (mode := .certificate)

/--
error: virtual_subst: degreeExceeded: `x` has degree 3, above the quadratic bound 2; the certificate producer declined
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst (mode := .certificate)

-- The refutation route: the kernel checks a refutation of the negated matrix.
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (mode := .refute)
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by virtual_subst (mode := .refute)
-- The innermost coordinate is cubic; the producer eliminates `x` by its pivot first.
example : ∀ x y : ℝ, x = 0 → x * y ^ 3 + y ^ 2 ≥ 0 := by virtual_subst (mode := .refute)
example : (0 : ℝ) = 0 := by virtual_subst (mode := .refute)
example : ∀ x : ℝ, x = x := by virtual_subst (mode := .refute) (maxSteps := 1)
example (b : ℝ) (h : b ^ 2 < 4) : ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by
  virtual_subst (mode := .refute) [h]
/--
info: Try this:
  [apply] virtual_subst (mode := .refute)
---
info: route: refute; 0 parameter(s) closed, 1 binder(s), 0 node(s)
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 ≥ 0 := by virtual_subst? (mode := .refute)

/--
error: virtual_subst: the refutation route needs a universal sentence
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 = 2 := by virtual_subst (mode := .refute)

/--
error: virtual_subst: no refutation found within maxSearch = 100000 nodes; the sentence may be false or an elimination declined
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 > 0 := by virtual_subst (mode := .refute)

/-! # The meta-level API -/

open Lean Meta in
/-- Eliminate quantifiers from `body a` over a fresh real parameter `a`, and
check the returned equivalence with the kernel. -/
meta def eliminateAt (body : Expr → MetaM Expr) : MetaM MessageData :=
  withLocalDeclD `a (mkConst ``Real) fun a => do
    let e ← VirtualSubst.Meta.eliminate (← body a) #[a]
    discard <| mkAuxLemma [] (← inferType e.proof) e.proof (cache := false)
    return m!"{e.route}: {repr e.formula}, {repr e.quantifiers}"

-- `∃ x, x² = a` eliminates to `4a ≥ 0 ∨ 4a ≥ 0`, which simplifies to `a ≥ 0`.
/--
info: nested: Hex.RealFormula.Kernel.Body.atom [([1], 1)] (Hex.RealFormula.Cmp.ge), []
-/
#guard_msgs in
open Lean Meta Elab Term in
run_meta do
  logInfo (← eliminateAt fun a => do
    TermElabM.run' do
      let f ← elabTerm (← `(fun a : ℝ => ∃ x : ℝ, x ^ 2 = a)) none
      synthesizeSyntheticMVarsNoPostponing
      whnfCore (mkApp (← instantiateMVars f) a))

-- A residual keeps its prefix and matrix, with its own equivalence.
/--
info: prenex: Hex.RealFormula.Kernel.Body.atom
  [([1, 0, 0], -1), ([0, 1, 0], -1), ([0, 0, 3], 1)]
  (Hex.RealFormula.Cmp.eq), [Hex.RealFormula.Quantifier.forallReal, Hex.RealFormula.Quantifier.existsReal]
-/
#guard_msgs in
open Lean Meta Elab Term in
run_meta do
  logInfo (← eliminateAt fun a => do
    TermElabM.run' do
      let f ← elabTerm (← `(fun a : ℝ => ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y + a)) none
      synthesizeSyntheticMVarsNoPostponing
      whnfCore (mkApp (← instantiateMVars f) a))

/-! The compiled eliminator checks heartbeats and cancellation before every test point of an
elimination step. This goal declines on the node budget after several seconds of compiled
elimination; with a small budget it stops inside `virtual_subst`, rather than finishing the
elimination and timing out afterwards. -/

/--
error: (deterministic) timeout at `virtual_subst`, maximum number of heartbeats (10000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 10000 in
example : ∀ a b c d : ℝ, ∃ x y z w : ℝ,
    x + y > a ∧ y + z > b ∧ z + w > c ∧ w + x > d ∧
      x < y + 1 ∧ y < z + 1 ∧ z < w + 1 ∧ w < x + 1 := by
  virtual_subst

-- Trace batching: the composed exchange agrees with the exchanges in turn, also on
-- short exponent vectors, where it falls back to them.
private def swapsRef (ps : List (Nat × Nat)) (φ : Formula) : Formula :=
  ps.foldl (fun ψ (j, t) => Formula.swapTo j t ψ) φ
private def swapsLong : Formula :=
  .and (.atom [([1, 2, 3, 4], 1), ([0, 0, 5, 1], -2)] .gt) (.not (.atom [([7, 0, 0, 2], 3)] .eq))
private def swapsShort : Formula := .and (.atom [([1, 2], 1)] .gt) (.atom [([1, 2, 3, 4], 1)] .lt)
private def swapsPs : List (Nat × Nat) := [(0, 3), (1, 2), (3, 3), (0, 1)]
#guard Meta.swapAll swapsPs swapsLong == swapsRef swapsPs swapsLong
#guard Meta.swapAll swapsPs swapsShort == swapsRef swapsPs swapsShort
#guard Meta.swapAll [] swapsLong == swapsLong
#guard Meta.swapAll [(2, 2)] swapsLong == swapsRef [(2, 2)] swapsLong
private def swapsWide : Formula := .or (.atom [([1, 2, 3, 4, 5, 6], 1)] .ge) swapsLong
#guard Meta.swapAll swapsPs swapsWide == swapsRef swapsPs swapsWide
#guard Meta.swapAll [(0, 1000000)] (.and .tt (.not .ff)) == swapsRef [(0, 1000000)] (.and .tt (.not .ff))
#guard Meta.swapAll [(0, 1000000)] (.atom [] .gt) == swapsRef [(0, 1000000)] (.atom [] .gt)
-- `placements` against its list form.
private def placementsRef (m : Nat) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  let k := ps.length
  let labels := ps.foldl (fun l (j, t) => swapList 0 j t l) (List.range m)
  let cs := labels.drop (m - k)
  let outside := cs.filter (· < m - k)
  let free := ((List.range k).map (m - k + ·)).filter fun p => !cs.contains p
  outside.zip free
#guard [(5, [(0, 4), (1, 3)]), (5, [(4, 4), (3, 3)]), (4, [(0, 3), (0, 2), (1, 1)]),
    (2, [(0, 1), (1, 1), (0, 0)]), (3, [(7, 2)])].all fun (m, ps) =>
  Meta.placements m ps == placementsRef m ps

-- A left-nested chain of quantifier-free biconditionals under one quantifier.
example : ∃ x : ℝ,
    ((((((((((((x > 0 ↔ x > 1) ↔ x > 2) ↔ x > 3) ↔ x > 4) ↔ x > 5) ↔ x > 6) ↔ x > 7) ↔ x > 8) ↔
    x > 9) ↔ x > 10) ↔ x > 11) ↔ x > 12) := by
  virtual_subst
example : ∃ x : ℝ,
    ((((((((((((((((x > 0 ↔ x > 1) ↔ x > 2) ↔ x > 3) ↔ x > 4) ↔ x > 5) ↔ x > 6) ↔ x > 7) ↔
    x > 8) ↔ x > 9) ↔ x > 10) ↔ x > 11) ↔ x > 12) ↔ x > 13) ↔ x > 14) ↔ x > 15) ↔ x > 16) := by
  virtual_subst

-- Deep formulas through the compiled conversions, which hold their pending work on lists.
private def deep : Nat := 1000000
private def scopedNots : Hex.RealFormula.Scoped 0 :=
  (List.range deep).foldl (fun p _ => .not p) (.matrix .tt)
private def scopedAnd : Hex.RealFormula.Scoped 0 :=
  .quant .existsReal ((List.range deep).foldl (fun p _ => .and p (.matrix .tt)) (.matrix .tt))
#guard (toTree scopedNots).nodeCount == deep + 1 && (toTree scopedAnd).nodeCount == 2 * deep + 2
private def qfAnd : Hex.RealFormula.QF 1 := (List.range deep).foldl (fun p _ => .and p .tt) .tt
#guard RCF.toFormula qfAnd matches .and ..
#guard Tactic.denseCount ((List.range deep).foldl (fun φ _ => .and φ (.atom [([3], 1)] .gt))
  (.atom [([3], 1)] .gt)) == 4 * (deep + 1)

-- Biconditional chains under a quantifier (#11859): `x > 0 ↔ x > 1 ↔ ⋯ ↔ x > h` is decided
-- with each biconditional kept, at a cost polynomial in `h`.
private def iffLeaf (c : Int) : Kernel.Tree := .body (.atom [([1], 1), ([0], -c)] .gt)
private def iffChain : Nat → Kernel.Tree
  | 0 => iffLeaf 0
  | k + 1 => .iff (iffChain k) (iffLeaf (k + 1))
example : Kernel.decideTree (.quant .existsReal (iffChain 9)) {} = some true := by decide +kernel
example : Kernel.decideTree (.quant .existsReal (iffChain 12)) {} = some true := by decide +kernel
example : Kernel.decideTree (.quant .existsReal (iffChain 16)) {} = some true := by decide +kernel
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (nested); 0 parameter(s) closed, 1 binder(s), 20 node(s)
-/
#guard_msgs in
example : ∃ x : ℝ, (((((((((x > 0 ↔ x > 1) ↔ x > 2) ↔ x > 3) ↔ x > 4) ↔ x > 5) ↔ x > 6) ↔
    x > 7) ↔ x > 8) ↔ x > 9) := by virtual_subst?

-- The Positivstellensatz producer splits a biconditional conjunct:
-- `(x > 0 ↔ y > 0) ∧ x > 0 ∧ xy < 0`.
private def iffProduct : Formula :=
  .and (.iff (.atom [([1, 0], 1)] .gt) (.atom [([0, 1], 1)] .gt))
    (.and (.atom [([1, 0], 1)] .gt) (.atom [([1, 1], 1)] .lt))
#guard (Psatz.produce 2 (expand [nnf true iffProduct])).toOption.map (Kernel.checkRefute 1 iffProduct)
  == some true

end Hex.VirtualSubst.Tests
