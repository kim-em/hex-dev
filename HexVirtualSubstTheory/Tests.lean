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
-- with the symbolic parameter `y` it goes to `cad`.
theorem cubeRoot : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex) + rcf; 0 parameter(s) closed, 1 binder(s), 1 node(s)
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst?
theorem cubeRoots : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by virtual_subst
example (a : ℝ) : ∃ x : ℝ, x ^ 3 = a := by virtual_subst
-- Inner quadratic quantifiers are eliminated first; the cubic residual goes to `rcf`.
example : ∃ x : ℝ, (∀ y : ℝ, y ^ 2 + x * y + 1 > 0) ∧ x ^ 3 = 2 := by virtual_subst
example : ∀ x : ℝ, (∃ y : ℝ, y ^ 2 = x) → x ^ 3 + x ≥ 0 := by virtual_subst
example : ∀ x : ℝ, (∃ y : ℝ, x * y ^ 2 + y + 1 = 0) ∨ x ^ 3 > 0 := by virtual_subst
example : ∃ x : ℝ, (∀ y : ℝ, y ^ 2 + x * y + 1 > 0) ∧ x ^ 5 - x - 1 = 0 := by virtual_subst
example (h : (2 : ℝ) > 1) : ∃ x : ℝ, x ^ 3 - 3 * x + 1 = 0 ∧ x > 1 := by virtual_subst [h]
-- A residual above `maxDegree` is not translated.
/--
error: virtual_subst: degreeExceeded: `x` has degree 3, above the quadratic bound 2; residual prefix `∃`. The nested route also declined: degreeExceeded: the binder at depth 0 has degree 3, above the quadratic bound 2. The rcf fallback declined: the residual has degree 3, above maxDegree = 2.
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 3 = 2 := by virtual_subst (maxDegree := 2)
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

-- A degree refusal with two or more binders left goes to `cad`. Here virtual
-- substitution eliminates the quadratic `y` first, and `cad` decides the
-- residual `∀ a, ∃ x`.
theorem twoStage : ∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ ∃ y : ℝ, y ^ 2 = x ^ 2 + 1 := by
  virtual_subst
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex) + cad on residual `∀ ∃`; 0 parameter(s) closed, 3 binder(s), 7 node(s)
-/
#guard_msgs in
example : ∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ ∃ y : ℝ, y ^ 2 = x ^ 2 + 1 := by virtual_subst?
-- `cad` refuses a projection level above its degree budget before lifting;
-- here the quintic itself, and in the second goal the resultant
-- `a ^ 6 - 2 * a - 2` of two cubics' worth of atoms.
/--
error: virtual_subst: degreeExceeded: `y` has degree 5, above the quadratic bound 2; residual prefix `∀ ∃`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 5, above the quadratic bound 2. The cad fallback declined: projection exceeds the degree budget.
-/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0 := by virtual_subst
/--
error: virtual_subst: degreeExceeded: `x` has degree 3, above the quadratic bound 2; residual prefix `∀ ∃`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 3, above the quadratic bound 2. The cad fallback declined: projection exceeds the degree budget.
-/
#guard_msgs in
example : ∀ a : ℝ, ∃ x : ℝ, x ^ 3 = 2 * a + 2 ∨ x = a ^ 2 := by virtual_subst
-- An atom above `cad`'s factor degree budget is refused before factoring.
/--
error: virtual_subst: degreeExceeded: `x` has degree 49, above the quadratic bound 2; residual prefix `∀ ∃`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 49, above the quadratic bound 2. The cad fallback declined: an atom has total degree 49, above the factor degree budget 48.
-/
#guard_msgs in
example : ∀ y : ℝ, ∃ x : ℝ, x ^ 49 = y := by virtual_subst
-- Residuals with more than `maxCadVars` binders are refused without running `cad`.
/--
error: virtual_subst: degreeExceeded: `x` has degree 3, above the quadratic bound 2; residual prefix `∀ ∃`. The nested route also declined: degreeExceeded: the binder at depth 1 has degree 3, above the quadratic bound 2. The cad fallback declined: 2 binders remain, above maxCadVars = 1.
-/
#guard_msgs in
example : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by virtual_subst (maxCadVars := 1)
-- A false residual is reported by `cad`'s verdict, not proved.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ x > 0 := by virtual_subst
/--
info: 'Hex.VirtualSubst.Tests.twoStage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms twoStage

-- A false goal is reported, not proved.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y := by virtual_subst

-- An unselected hypothesis is not used.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example (y : ℝ) (_h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by virtual_subst

/--
error: virtual_subst: stepBudget: more than maxSteps = 1 test points; residual prefix `∀ ∀`. The nested route also declined: stepBudget: more than maxSteps = 1 test points. The cad fallback declined: it takes only degree refusals.
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst (maxSteps := 1)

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

-- `∃ x, x² = a` eliminates to `4a ≥ 0`.
/--
info: nested: Hex.RealFormula.Kernel.Body.or
  (Hex.RealFormula.Kernel.Body.atom [([1], 4)] (Hex.RealFormula.Cmp.ge))
  (Hex.RealFormula.Kernel.Body.atom [([1], 4)] (Hex.RealFormula.Cmp.ge)), []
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

end Hex.VirtualSubst.Tests
