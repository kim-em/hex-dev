/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexVirtualSubstTheory

/-!
# HexVirtualSubstTheory conformance

The contract of `HexVirtualSubst/SPEC/hex-virtual-subst.md`, sections
"Composition and tactic surface" and "Design sanity checks". Every success is
a kernel-checked proof; every refusal is pinned by `#guard_msgs`.

**Oracle:** none. Expected outcomes are committed; the exact eliminator these
proofs replay is cross-checked against Z3 on the fixtures emitted by
`conformance/HexVirtualSubst/EmitFixtures.lean`, which
`scripts/oracle/virtual_subst_z3.py` checks.

**Mode:** `always`.

**Covered operations:**

* `virtual_subst` with default and explicit reflection on the routes
  `reflect (nested)`, `reflect (prenex)` with `virtual_subst.trace` true and false,
  `reflect (prenex) + rcf`, `(mode := .certificate)` and `(mode := .refute)`;
* `virtual_subst?` route and size reports for each route;
* `Hex.VirtualSubst.Meta.eliminate` with `trace := true` and `trace := false`;
* `RCF.toCmp`, `RCF.residue?` and `RCF.check`.

**Covered properties:**

* SPEC acceptance examples 1–3 close on every applicable route, a quartic residual
  closes through `rcf`, and example 4
  goes to `rcf` without a parameter and is refused with `degreeExceeded` with one;
* the tactic proves the closed specializations of example 2 for both signs of
  `a`, all three signs of the discriminant, a linear equation, `a = b = c = 0`
  and `a = b = 0 ≠ c`, as well as the two goals with a symbolic leading
  coefficient constrained by `a > 0` or `a < 0`;
* a closed computation of `false` is reported as an error, not a proof, on the
  nested, fully eliminated prenex, prenex + `rcf` and certificate routes; with
  unselected hypotheses present the goal is reported undecided, naming them, and
  after the caught failure the target is unchanged (`guard_target`);
* diagnostics name the reason and its budget: `degreeExceeded`, `stepBudget`,
  `nodeBudget`, `termBudget` (from the nested route; on these goals the prenex
  size estimate declines first), `sizeEstimate`, the
  refutation route's universal-sentence and `maxSearch` refusals, and the
  reifier's non-polynomial and symbolic-denominator refusals;
* `Meta.eliminate` returns the same formula, prefix and reason under both
  `trace` settings, and its proof has the documented equivalence type for the
  returned prefix and formula against the input and is accepted by the kernel;
  two systems with linear pivots and a higher-degree innermost binder
  eliminate completely under both settings. The traced proofs use a Gauss batch;
* the `rcf` residue translation keeps the final coordinate and refuses a
  residual that still mentions a parameter.

**Covered edge cases:** closed and parameterized goals, a goal with no binders, a goal
with four binders and one with four universal binders outside an existential, a zero
step budget (which disables Gauss pivots but admits an empty elimination set, on the
nested route rather than through `rcf`), a zero replay budget, a linear Gauss pivot in a
matrix of degree three in the pivot coordinate, non-universal goals for the refutation
route, true goals the refutation search cannot reach, constant residues.

`replayBudget` and `certificateRejected` are not reachable from the tactic: above
`maxReplay` (even `0`) the producer proposes the exact output, which needs no sign
table, and the producer's certificates are accepted. The checker's own refusals of
both are covered in `HexVirtualSubst.Conformance`. SPEC example 2 is outside the
certificate route, which works on the prenex form: there the biconditional
duplicates the existential into both polarities and the elimination reaches
degree 5 in `a`.
-/

namespace Hex.VirtualSubst.TheoryConformance

/-! # Acceptance examples on each route -/

-- Example 1: the nested route and the refutation route.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (nested); 0 parameter(s) closed, 2 binder(s), 3 node(s)
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst?
/--
info: Try this:
  [apply] virtual_subst (mode := .refute)
---
info: route: refute; 0 parameter(s) closed, 2 binder(s), 0 node(s)
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst? (mode := .refute)
-- A zero replay budget: the producer proposes the exact output.
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  virtual_subst (mode := .certificate) (maxReplay := 0)

-- Example 2: the existential is eliminated as a subformula.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (nested); 0 parameter(s) closed, 4 binder(s), 15 node(s)
-/
#guard_msgs in
example : ∀ a b c : ℝ, (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔
    (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by virtual_subst?
/--
error: virtual_subst: degreeExceeded: `a` has degree 5, above the quadratic bound 2; the certificate producer declined
-/
#guard_msgs in
example : ∀ a b c : ℝ, (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔
    (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by
  virtual_subst (mode := .certificate)

-- Example 3: nested, certificate; not universal, so not refutable.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (nested); 0 parameter(s) closed, 2 binder(s), 8 node(s)
-/
#guard_msgs in
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst?
/--
info: Try this:
  [apply] virtual_subst (mode := .certificate)
---
info: route: certificate; 0 parameter(s) closed, 2 binder(s), 2 node(s)
-/
#guard_msgs in
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst? (mode := .certificate)
/-- error: virtual_subst: the refutation route needs a universal sentence -/
#guard_msgs in
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by virtual_subst (mode := .refute)

-- Example 4: without a parameter the cubic goes to `rcf`; with one it is refused.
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
/--
error: virtual_subst: degreeExceeded: `x` has degree 3, above the quadratic bound 2; the certificate producer declined
-/
#guard_msgs in
example : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by virtual_subst (mode := .certificate)

/-! # Specializations of example 2

For `a ≠ 0`, the existence of a real root is determined by the sign of
`D = b² - 4ac`. For `a = 0`, it is determined by `b ≠ 0 ∨ c = 0`.
`HexVirtualSubst.Conformance` checks the generic eliminator's output at
samples from these coefficient classes. Here the tactic proves the
corresponding concrete and symbolic propositions. -/

-- `a = 2 > 0`, `D = 9 - 8 = 1 > 0`: two roots, `x = -1` and `x = -1/2`.
example : ∃ x : ℝ, 2 * x ^ 2 + 3 * x + 1 = 0 := by
  virtual_subst (mode := .reflect)
-- `a = -1 < 0`, `D = 4 - 4 = 0`: the polynomial is `-(x - 1)²`, with the repeated root `1`.
example : ∃ x : ℝ, -x ^ 2 + 2 * x - 1 = 0 := by virtual_subst
-- `a = 1`, `D = 1 - 4 = -3 < 0`: no real root.
example : ¬∃ x : ℝ, x ^ 2 + x + 1 = 0 := by virtual_subst
-- `a = 0`, `b = 3 ≠ 0`: the linear root `x = -2/3`.
example : ∃ x : ℝ, 0 * x ^ 2 + 3 * x + 2 = 0 := by virtual_subst
-- `a = b = c = 0`: every `x` is a root.
example : ∃ x : ℝ, 0 * x ^ 2 + 0 * x + 0 = 0 := by
  virtual_subst (mode := .reflect)
-- `a = b = 0`, `c = 1`: the constant `1` has no root.
example : ¬∃ x : ℝ, 0 * x ^ 2 + 0 * x + 1 = 0 := by virtual_subst
-- A symbolic leading coefficient of either sign: for `a > 0`, `x = 1/√a` is a root of
-- `a*x² - 1`; for `a < 0`, `a*x² ≤ 0 < 1` at every `x`.
example : ∀ a : ℝ, a > 0 → ∃ x : ℝ, a * x ^ 2 - 1 = 0 := by virtual_subst
example : ∀ a : ℝ, a < 0 → ¬∃ x : ℝ, a * x ^ 2 - 1 = 0 := by virtual_subst

/-! # The prenex route without step traces -/

set_option virtual_subst.trace false

-- The nested route does not read the option.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (nested); 0 parameter(s) closed, 2 binder(s), 3 node(s)
-/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, 3 * y = x ^ 5 := by virtual_subst?
-- A Gauss pivot on `x` first, then a quadratic in `y`; the kernel reduces `Kernel.decide?`.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex); 0 parameter(s) closed, 2 binder(s), 3 node(s)
-/
#guard_msgs in
example : ∃ x y : ℝ, x = 0 ∧ x * y ^ 3 + y ^ 2 = 1 := by virtual_subst?
-- The ranked order stalls; the reified order leaves a cubic for `rcf`.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex) + rcf; 0 parameter(s) closed, 3 binder(s), 5 node(s)
-/
#guard_msgs in
example : ∃ x y z : ℝ, x = y * z ∧ x ^ 3 = 1 := by virtual_subst?
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x y : ℝ, y = x → y ^ 3 ≥ x := by virtual_subst

set_option virtual_subst.trace true

/-! # Gauss pivots -/

/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (nested); 0 parameter(s) closed, 2 binder(s), 6 node(s)
-/
#guard_msgs in
example : ∀ x y : ℝ, y = 2 * x + 1 → y ^ 3 = (2 * x + 1) ^ 3 := by virtual_subst?
-- `maxSteps = 0` disables pivots, so the cubic is refused.
/--
error: virtual_subst: degreeExceeded: `y` has degree 3, above the quadratic bound 2; residual prefix `∀ ∀`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 3, above the quadratic bound 2. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ x y : ℝ, y = 2 * x + 1 → y ^ 3 = (2 * x + 1) ^ 3 := by
  virtual_subst (maxSteps := 0)
-- A pivot is attempted whatever the size estimate, and its output fits.
example : ∃ x y : ℝ, x = 1 ∧ x * y ^ 2 + y + x = 1 := by virtual_subst (maxNodes := 2)
-- The nested route declines on `z`. Prenex reflection pivots on `y` and `x`.
set_option virtual_subst.trace true in
example : ∀ a : ℝ, ∃ x y z : ℝ, x = a + z ^ 12 ∧ y = x + 1 := by
  virtual_subst (mode := .reflect)

/-! # Larger and degenerate goals -/

-- A closed goal with no binders: default reflection decides this closed atom on the
-- nested route.
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (nested); 0 parameter(s) closed, 0 binder(s), 1 node(s)
-/
#guard_msgs in
example : (2 : ℝ) > 1 := by virtual_subst?
-- Four binders: `x² + y² + z² + w² - xy - yz - zw - wx` is half the sum of the squares
-- of `x - y`, `y - z`, `z - w` and `w - x`, so it is nonnegative.
example : ∀ x y z w : ℝ,
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ≥ x * y + y * z + z * w + w * x := by virtual_subst
-- Four universal binders outside one existential: `x² + a*x + b` is unbounded above
-- in `x`.
example : ∀ a b c d : ℝ, ∃ x : ℝ, x ^ 2 + a * x + b ≥ c * d := by virtual_subst

/-! # Budgets and refusals -/

-- Under negation the equation is a restriction with constant coefficients and no
-- real root, so the elimination set is empty and fits a zero step budget.
/--
info: Try this:
  [apply] virtual_subst (maxSteps := 0)
---
info: route: reflect (nested); 0 parameter(s) closed, 1 binder(s), 2 node(s)
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 ≠ 0 := by virtual_subst? (maxSteps := 0)
/--
error: virtual_subst: stepBudget: more than maxSteps = 1 test points; the certificate producer declined
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (mode := .certificate) (maxSteps := 1)
-- The size estimate admits the step; its output exceeds the node budget.
/--
error: virtual_subst: nodeBudget: the eliminated formula built so far exceeds maxNodes = 10; residual prefix `∀ ∀`. The nested route also declined: nodeBudget: the eliminated formula built so far exceeds maxNodes = 10. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by virtual_subst (maxNodes := 10)
/--
error: virtual_subst: sizeEstimate: every binder of the block is estimated to exceed maxNodes = 3 or maxTerms = 1000000 when eliminated; residual prefix `∀ ∀`. The nested route also declined: nodeBudget: the eliminated formula built so far exceeds maxNodes = 3. The rcf fallback declined: it needs exactly one remaining quantifier.
With the reified elimination order (reorder := false): virtual_subst: nodeBudget: the eliminated formula built so far exceeds maxNodes = 3; residual prefix `∀ ∀`. The nested route also declined: nodeBudget: the eliminated formula built so far exceeds maxNodes = 3. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by virtual_subst (maxNodes := 3)
/--
error: virtual_subst: sizeEstimate: every binder of the block is estimated to exceed maxNodes = 1000000 or maxTerms = 3 when eliminated; residual prefix `∀ ∀`. The nested route also declined: termBudget: the eliminated formula built so far exceeds maxTerms = 3. The rcf fallback declined: it needs exactly one remaining quantifier.
With the reified elimination order (reorder := false): virtual_subst: termBudget: the eliminated formula built so far exceeds maxTerms = 3; residual prefix `∀ ∀`. The nested route also declined: termBudget: the eliminated formula built so far exceeds maxTerms = 3. The rcf fallback declined: it needs exactly one remaining quantifier.
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by virtual_subst (maxTerms := 3)
/--
error: virtual_subst: nodeBudget: the eliminated formula built so far exceeds maxNodes = 1; the certificate producer declined
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by virtual_subst (mode := .certificate) (maxNodes := 1)
-- A quartic residual is beyond the quadratic eliminations and closes through the rcf fallback.
example : ∃ x : ℝ, x ^ 4 - 2 = 0 ∧ x > 1 := by virtual_subst
-- A true sentence the search cannot reach is not reported false.
/--
error: virtual_subst: no refutation found within maxSearch = 1 nodes; the sentence may be false or an elimination declined
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (mode := .refute) (maxSearch := 1)
/--
error: virtual_subst: no refutation found within maxSearch = 100000 nodes; the sentence may be false or an elimination declined
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 3 ≥ 0 := by virtual_subst (mode := .refute)
/-- error: virtual_subst: the refutation route needs a universal sentence -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, x ^ 2 + y ^ 2 = 1 := by virtual_subst (mode := .refute)
/--
error: real-formula: division by a non-constant expression is unsupported
  x / y
-/
#guard_msgs in
example : ∀ x y : ℝ, x / y ≥ 0 := by virtual_subst
/--
error: real-formula: unsupported polynomial expression: `Real.sqrt` is not a polynomial operation
  √x
-/
#guard_msgs in
example : ∀ x : ℝ, Real.sqrt x ≥ 0 := by virtual_subst
/--
error: virtual_subst: the goal depends on a local that is neither real nor a selected hypothesis: n : ℕ
-/
#guard_msgs in
example (n : ℕ) : ∀ x : ℝ, x ^ 2 + n ≥ 0 := by virtual_subst

/-! # False verdicts -/

-- A free parameter is closed universally; the closure is false at `a = 1`.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example (a : ℝ) : ∃ x : ℝ, x ^ 2 + a * x + 1 = 0 ∨ a = 0 := by virtual_subst
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y := by virtual_subst (mode := .certificate)
-- The prenex route eliminates every quantifier and evaluates to `false`.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∃ x y : ℝ, x = 0 ∧ x * y ^ 3 + y ^ 2 = -1 := by virtual_subst
-- The cubic residual reaches `rcf`; a negative `x` has a negative cube.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 3 = 2 ∧ x < 0 := by virtual_subst
-- The undecided verdict is an error; after it the target is unchanged.
example (h : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y) : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y := by
  fail_if_success virtual_subst
  guard_target =ₛ ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y
  exact h
/--
error: virtual_subst: could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
h₂ : b > 0
  it is not selected: `virtual_subst [h₁, …]` uses only the listed hypotheses
-/
#guard_msgs in
example (a b : ℝ) (h₁ : a > 0) (h₂ : b > 0) : a * b > 0 := by virtual_subst [h₁]
example (a b : ℝ) (h₁ : a > 0) (h₂ : b > 0) : a * b > 0 := by virtual_subst [h₁, h₂]

/-! # `Meta.eliminate` -/

open Lean Meta Elab Term in
/-- Eliminate `body a` for `body : ℝ → Prop` over a fresh parameter `a`, check
that the proof has the documented type
`∀ ρ, Kernel.prenexToProp 1 quantifiers formula ρ ↔ body (ρ 0)` for the returned
prefix and formula, check the proof in the kernel, and print the route, prefix,
reason and formula. -/
def eliminateAt (stx : Term) (trace : Bool)
    (check : Meta.Elimination → TermElabM Unit := fun _ => pure ()) :
    TermElabM MessageData := do
  let f ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let f ← instantiateMVars f
  withLocalDeclD `a (mkConst ``Real) fun a => do
    let r ← Meta.eliminate (← whnfCore (mkApp f a)) #[a] (trace := trace)
    let ty ← mkArrow (mkApp (mkConst ``Fin) (mkNatLit 1)) (mkConst ``Real)
    let expected ← withLocalDeclD `ρ ty fun ρ => do
      let qs ← mkListLit (mkConst ``Hex.RealFormula.Quantifier)
        (r.quantifiers.map Meta.quoteQuantifier)
      let lhs := mkApp4 (mkConst ``Kernel.prenexToProp) (mkNatLit 1) qs
        (Meta.quoteFormula r.formula) ρ
      let rhs := mkApp f (mkApp ρ (toExpr (0 : Fin 1)))
      mkForallFVars #[ρ] (mkApp2 (mkConst ``Iff) lhs rhs)
    unless ← isDefEq (← inferType r.proof) expected do
      throwError "the equivalence proof does not have the documented type {expected}"
    discard <| mkAuxLemma [] expected r.proof (cache := false)
    check r
    return m!"{r.route} {repr r.quantifiers} {repr r.reason}: {repr r.formula}"

-- Both `trace` settings give the same result; it is printed once.
/--
info: nested [] none: Hex.RealFormula.Kernel.Body.atom [([2], 1), ([0], -4)] (Hex.RealFormula.Cmp.ge)
---
info: prenex [] none: Hex.RealFormula.Kernel.Body.atom [([1], 1)] (Hex.RealFormula.Cmp.ge)
---
info: prenex [Hex.RealFormula.Quantifier.forallReal,
 Hex.RealFormula.Quantifier.existsReal] some (Hex.VirtualSubst.Reason.degreeExceeded
  2
  3
  2): Hex.RealFormula.Kernel.Body.atom [([1, 0, 0], -1), ([0, 1, 0], -1), ([0, 0, 3], 1)] (Hex.RealFormula.Cmp.eq)
-/
#guard_msgs in
open Lean Elab Term in
#eval show TermElabM Unit from do
  for stx in [← `(fun a : ℝ => ∃ x : ℝ, x ^ 2 + a * x + 1 = 0),
      ← `(fun a : ℝ => ∃ x y : ℝ, x = 0 ∧ x * y ^ 3 + y ^ 2 = a),
      ← `(fun a : ℝ => ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y + a)] do
    let traced ← eliminateAt stx true
    let replayed ← eliminateAt stx false
    unless (← traced.toString) == (← replayed.toString) do
      throwError "trace settings disagree: {traced} vs {replayed}"
    logInfo traced

-- The innermost `z` exceeds the quadratic bound and has no pivot.
-- Ranked elimination pivots on `y` and `x`, leaving `z` vacuous.
-- For each `a`, take `z = 0` and solve the two linear equations.
#guard_msgs in
open Lean Elab Term in
#eval show TermElabM Unit from do
  for stx in [← `(fun a : ℝ => ∃ x y z : ℝ, x = a + z ^ 12 ∧ y = x + 1),
      ← `(fun a : ℝ => ∃ x y z : ℝ, 2 * x = a + z ^ 8 ∧ 3 * y = x)] do
    for trace in [true, false] do
      discard <| eliminateAt stx trace fun r => do
        unless r.route == "prenex" && r.quantifiers.isEmpty &&
            r.reason.isNone && r.formula == .tt do
          throwError "expected complete prenex elimination to true"
        unless (r.proof.find? (·.isConstOf ``Kernel.traceBatch)).isSome == trace do
          throwError "unexpected Gauss batch replay with trace := {trace}"

/-! # The `rcf` residue -/

open Hex.RealFormula

-- `toCmp` keeps the relation of `p ⋈ 0`: a strict order (typical), equality (edge),
-- and the non-strict orders, which a translation moving `p` to the right side would
-- exchange (adversarial). The last check covers every relation.
#guard RCF.toCmp .lt == .lt
#guard RCF.toCmp .eq == .eq
#guard RCF.toCmp .ge == .ge && RCF.toCmp .le == .le
#guard [Cmp.eq, .ne, .lt, .le, .gt, .ge].map RCF.toCmp == [.eq, .ne, .lt, .le, .gt, .ge]
-- The absent parameter is dropped; a present one is refused.
#guard (Kernel.Body.decode 2 (.atom [([0, 3], 1), ([0, 0], -2)] .eq)).bind
    (RCF.residue? .existsReal) ==
  some (.existsReal (.atom ⟨DensePoly.ofCoeffs #[-2, 0, 0, 1], .eq⟩))
#guard match Kernel.Body.decode 2 (.atom [([1, 3], 1), ([0, 0], -2)] .eq) with
  | some u => (RCF.residue? .existsReal u).isNone
  | none => false
#guard (Kernel.Body.decode 1 (.atom [([0], 5)] .gt)).bind (RCF.residue? .forallReal) ==
  some (.forallReal (.atom ⟨DensePoly.ofCoeffs #[5], .gt⟩))
-- `check` accepts the `rcf` certificate of the residue, not for another
-- one-quantifier residual, and only for a one-quantifier residual.
#guard let φ : Formula := .atom [([3], 1), ([0], -2)] .eq
  match Hex.RCF.build? (.existsReal (.atom ⟨DensePoly.ofCoeffs #[-2, 0, 0, 1], .eq⟩)) with
  | some b => RCF.check [.existsReal] φ {} b.certificate &&
      !RCF.check [.existsReal] (.atom [([3], 1), ([0], -3)] .eq) {} b.certificate &&
      !RCF.check [.forallReal, .existsReal] (.atom [([0, 3], 1), ([1, 0], -1)] .eq) {}
        b.certificate
  | none => false

end Hex.VirtualSubst.TheoryConformance
