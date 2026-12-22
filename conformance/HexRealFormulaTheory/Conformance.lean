/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealFormulaTheory

/-!
Scoped-normalization regressions and proved real-binder examples for
`HexRealFormulaTheory`.

Oracle: none. Quantified equivalence cannot be certified by sampling, so binder
semantics are checked by proved examples, and prenex matrices by exact rational
evaluation at hand-chosen points.
Mode: always (`core` profile).

The library's runtime is the shared reifier `Hex.RealFormula.Reify` and its local-context
helpers. Their conformance is in `ReifierConformance.lean` (reification, budgets,
diagnostics, coordinate maps and the `let` walkers), `Arithmetic.lean` (the rational
arithmetic views) and `DagWalks.lean` (walks over shared terms), all built with this
module.

Covered operations:
- `Scoped.toPrenex` on conjunction, negation, implication, biconditional and
  quantifiers, including binders under a free parameter;
- `Prenex.toProp` and `QF.toProp` at concrete valuations;
- the companion theorems `QF.evalRat_correct`, `QF.evalRat_closed`, `QF.nnf_correct`,
  `QF.rename_correct`, `Prenex.rename_correct`, `QF.lift_correct`, `QF.drop_correct`,
  `QF.kernel_correct` and `Prenex.swap_correct`, each at a concrete formula.

Covered properties:
- negated quantifiers dualize (`¬∃` becomes `∀¬`), and double negation is the identity;
- a `Scoped.iff` with a quantified operand normalizes exactly as its implication
  expansion, in both polarities, and its prefix duplicates each operand's binders;
- a `Scoped.iff` of quantifier-free operands stays one `QF.iff` matrix node, its
  negation complementing only the right operand;
- the prenex matrix of a quantified conjunct and of a negated biconditional of quantified
  operands reads each binder at its own coordinate, checked by evaluation;
- a quantifier prefix over one matrix unfolds by `whnf` to `.quant .existsReal
  (.matrix φ)`, with `φ` reducibly a `QF` at the matrix's arity and evaluating to the
  hand-derived matrix, for a plain atom, a negated atom and a conjunction; for the negated
  atom `φ` is a `QF.nnfWith` application, not a rebuilt term;
- binder order is semantic: `∀x ∃y, x = y` holds and `∃x ∀y, x = y` does not;
- rational evaluation transfers to the real semantics, in both truth values, also at
  arity zero;
- renaming reads the target coordinate, lifting ignores the appended one, and dropping an
  absent coordinate keeps the meaning;
- the list form and the `nnf` form mean the same as the formula, and the list form's
  exact rational evaluation agrees with `QF.evalRat` at each sampled point;
- dropping a coordinate is accepted exactly where the formula has degree zero in it, and
  the result reads the remaining coordinates in order;
- adjacent same-kind binders exchange, renaming the matrix by the exchange, and an
  alternation is refused.

Covered edge cases: a free parameter lifted past an appended binder, a negated
quantifier, implication with a quantified consequent, a negated biconditional of
oppositely quantified operands, left and right chains of quantified conjuncts, and a
nested binder after a quantified conjunct, a zero-arity formula, a rational point on
each side of `x² = 2`, a valuation with its coordinates exchanged, dropping the last
coordinate and a middle one, and a constant list form at arity zero.

Not covered: `QF.moveLast_correct` and `Poly.reorder_correct` have no concrete instance.
-/

namespace Hex.RealFormula.MathlibConformance

private def free : QF 1 := .atom ⟨MvPoly.X 0, .lt⟩
private def bound : QF 2 := .atom ⟨MvPoly.X 1, .ge⟩
private def nested : Scoped 1 := .and (.matrix free) (.quant .existsReal (.matrix bound))
private def negated : Scoped 1 := .not (.quant .existsReal (.matrix bound))

#guard nested.toPrenex == .quant .existsReal (.matrix (.and free.lift bound))
#guard negated.toPrenex == .quant .forallReal
  (.matrix (.atom ⟨MvPoly.X 1, .lt⟩))
#guard (Scoped.not (.not nested)).toPrenex == nested.toPrenex
#guard (nested.iff nested).toPrenex.toView.prefix ==
  [.forallReal, .existsReal, .forallReal, .existsReal]
-- The biconditional constructor normalizes exactly as its expansion, in both polarities.
#guard (nested.iff negated).toPrenex ==
  ((nested.imp negated).and (negated.imp nested)).toPrenex
#guard (Scoped.not (nested.iff negated)).toPrenex ==
  (Scoped.not ((nested.imp negated).and (negated.imp nested))).toPrenex
-- A quantifier-free biconditional is one matrix node in either polarity.
#guard (Scoped.iff (.matrix free) (.matrix free)).toPrenex == .matrix (.iff free free)
#guard (Scoped.not (.iff (.matrix free) (.matrix free))).toPrenex ==
  .matrix (.iff free (.atom ⟨MvPoly.X 0, .ge⟩))
#guard ((Scoped.matrix free).imp (.quant .forallReal (.matrix bound))).toPrenex ==
  .quant .forallReal (.matrix (.or (.atom ⟨MvPoly.X 0, .ge⟩) bound))

-- Chains of quantified conjuncts over a free parameter: binders in order of
-- occurrence, each read at its own final coordinate, the parameter fixed.
private def below : QF 2 := .atom ⟨MvPoly.X 0 - MvPoly.X 1, .lt⟩
private def some1 : Scoped 1 := .quant .existsReal (.matrix below)
private def all1 : Scoped 1 := .quant .forallReal (.matrix below)
private def below4 (i : Fin 4) (c : Cmp) : QF 4 := .atom ⟨MvPoly.X 0 - MvPoly.X i, c⟩

#guard (some1.and (all1.and some1)).toPrenex ==
  .quant .existsReal (.quant .forallReal (.quant .existsReal
    (.matrix (.and (below4 1 .lt) (.and (below4 2 .lt) (below4 3 .lt))))))
#guard ((some1.and all1).and some1).toPrenex ==
  .quant .existsReal (.quant .forallReal (.quant .existsReal
    (.matrix (.and (.and (below4 1 .lt) (below4 2 .lt)) (below4 3 .lt)))))
#guard (Scoped.not ((some1.or all1).or some1)).toPrenex ==
  .quant .forallReal (.quant .existsReal (.quant .forallReal
    (.matrix (.and (.and (below4 1 .ge) (below4 2 .ge)) (below4 3 .ge)))))
-- A binder after a quantified conjunct skips that conjunct's coordinate, below a
-- binder that does not.
#guard (Scoped.quant .forallReal (.and (.quant .existsReal (.matrix below))
    (.quant .forallReal (.matrix below)))).toPrenex ==
  .quant .forallReal (.quant .existsReal (.quant .forallReal
    (.matrix (.and (.atom ⟨MvPoly.X 0 - MvPoly.X 1, .lt⟩) (.atom ⟨MvPoly.X 0 - MvPoly.X 2, .lt⟩)))))
-- A nested binder moves past the binder of the conjunct before it, as its enclosing
-- binder does.
#guard (some1.and (.quant .forallReal (.and (.matrix below)
    (.quant .existsReal (.matrix (.atom ⟨MvPoly.X 1 - MvPoly.X 2, .lt⟩)))))).toPrenex ==
  .quant .existsReal (.quant .forallReal (.quant .existsReal
    (.matrix (.and (below4 1 .lt) (.and (below4 2 .lt)
      (.atom ⟨MvPoly.X 2 - MvPoly.X 3, .lt⟩))))))

private def equal : QF 2 := .atom ⟨MvPoly.X 0 - MvPoly.X 1, .eq⟩

private theorem equal_correct (ρ : Fin 2 → ℝ) : equal.toProp ρ ↔ ρ 0 = ρ 1 := by
  change MvPoly.eval₂ (Int.castRingHom ℝ) ρ (MvPoly.X 0 - MvPoly.X 1 : Poly 2) = 0 ↔ _
  rw [← HexMvPolyTheory.eval₂_toMvPolynomial]
  simp [sub_eq_zero]

-- Choosing the inner coordinate after the outer coordinate is essential.
example : (Prenex.quant .forallReal (.quant .existsReal (.matrix equal))).toProp Fin.elim0 := by
  intro x
  refine ⟨x, ?_⟩
  change equal.toProp _
  rw [equal_correct]
  rfl

example : ¬(Prenex.quant .existsReal (.quant .forallReal (.matrix equal))).toProp Fin.elim0 := by
  rintro ⟨x, hx⟩
  have h := (equal_correct _).mp (hx (x + 1))
  change x = x + 1 at h
  have hzero : (0 : ℝ) = 1 := add_left_cancel (show x + 0 = x + 1 by rw [add_zero]; exact h)
  exact zero_ne_one hzero

-- `nested` is `x₀ < 0 ∧ ∃ y, y ≥ 0`; its prenex matrix is `x₀ < 0 ∧ x₁ ≥ 0`, with the
-- binder at coordinate 1: true at `(-1, 0)`, false at `(1, 0)` and at `(-1, -1)`.
#guard nested.toPrenex.toView.matrix.evalRat fun i => [-1, 0].getD i.val 0
#guard !nested.toPrenex.toView.matrix.evalRat fun i => [1, 0].getD i.val 0
#guard !nested.toPrenex.toView.matrix.evalRat fun i => [-1, -1].getD i.val 0

private def biconditional : Scoped 1 := .not (.iff
  (.quant .existsReal (.matrix (.atom ⟨MvPoly.X 0 * MvPoly.X 1, .lt⟩)))
  (.quant .forallReal (.matrix (.atom ⟨MvPoly.X 1 ^ 2 - MvPoly.X 0, .ge⟩))))

-- `¬(P ↔ Q)` with `P = ∃ y, x₀ y < 0` and `Q = ∀ y, y² - x₀ ≥ 0` expands to
-- `¬((¬P ∨ Q) ∧ (¬Q ∨ P))`, that is `(P ∧ ¬Q) ∨ (Q ∧ ¬P)`. Its binders, in order of
-- occurrence, are `P`'s `∃`, the dual `∃` of `¬Q`, `Q`'s `∀` and the dual `∀` of `¬P`, at
-- coordinates 1 to 4, so the matrix is
-- `(x₀ x₁ < 0 ∧ x₂² - x₀ < 0) ∨ (x₃² - x₀ ≥ 0 ∧ x₀ x₄ ≥ 0)`.
#guard biconditional.toPrenex.toView.prefix ==
  [.existsReal, .existsReal, .forallReal, .forallReal]
-- At `(1, -1, 0, 0, -1)` the left disjunct holds: `-1 < 0` and `-1 < 0`.
#guard biconditional.toPrenex.toView.matrix.evalRat fun i => [1, -1, 0, 0, -1].getD i.val 0
-- At `(1, 1, 0, 2, 1)` the right disjunct holds: `3 ≥ 0` and `1 ≥ 0`.
#guard biconditional.toPrenex.toView.matrix.evalRat fun i => [1, 1, 0, 2, 1].getD i.val 0
-- At `(1, 1, 0, 0, 1)` neither does: `1 < 0` fails, and so does `-1 ≥ 0`.
#guard !biconditional.toPrenex.toView.matrix.evalRat fun i => [1, 1, 0, 0, 1].getD i.val 0
-- At `(1, -1, 2, 0, -1)` the left disjunct fails on `x₂² - x₀ = 3`, not `< 0`, and the
-- right on `x₃² - x₀ = -1`, not `≥ 0`.
#guard !biconditional.toPrenex.toView.matrix.evalRat fun i => [1, -1, 2, 0, -1].getD i.val 0
-- At `(1, 1, 0, 2, -1)` the left disjunct fails on `x₀ x₁ = 1`, not `< 0`, and the right,
-- where `x₃² - x₀ = 3 ≥ 0`, on `x₀ x₄ = -1`, not `≥ 0`.
#guard !biconditional.toPrenex.toView.matrix.evalRat fun i => [1, 1, 0, 2, -1].getD i.val 0

-- A prefix over a quantifier-free body unfolds by `whnf` to `.quant q (.matrix φ)`, with
-- `φ` reducibly of type `QF` at the matrix's arity: the real-coefficient frontends read
-- that matrix argument syntactically and rewrite the verdict about it with `simp`.
-- The matrix of `∃ y, ¬(y ≥ 0)` is the complemented `x₁ < 0`, and that of
-- `∃ y, y ≥ 0 ∧ ¬(y ≥ 0)` is `x₁ ≥ 0 ∧ x₁ < 0`, both under `∃`.

/-- The value of a matrix term of arity two. -/
private meta unsafe def matrixValue (φ : Lean.Expr) : Lean.MetaM (QF 2) :=
  Lean.Meta.evalExpr (QF 2) (Lean.mkApp (Lean.mkConst ``QF) (Lean.mkNatLit 2)) φ

open Lean Meta Elab Term in
run_elab do
  let negBound : QF 2 := .atom ⟨MvPoly.X 1, .lt⟩
  for (source, unchanged, expected) in [
      -- A plain atom: no negation to push and no coordinate to move, so `bound` itself.
      (← `(Scoped.toPrenex (n := 1) (.quant .existsReal (.matrix bound))), false, bound),
      (← `(Scoped.toPrenex (n := 1) (.quant .existsReal (.not (.matrix bound)))), true, negBound),
      (← `(Scoped.toPrenex (n := 1)
        (.quant .existsReal (.and (.matrix bound) (.not (.matrix bound))))), false,
        QF.and bound negBound)] do
    let w ← whnf (← instantiateMVars (← elabTerm source none))
    unless w.isAppOfArity ``Prenex.quant 3 do throwError "prefix not exposed: {w}"
    let m ← whnf w.appArg!
    unless m.isAppOfArity ``Prenex.matrix 2 do throwError "matrix not exposed: {m}"
    let φ := m.appArg!
    unless ← withReducible (isDefEq (← inferType φ) (mkApp (mkConst ``QF) m.getAppArgs[0]!)) do
      throwError "matrix type is not reducibly at its arity: {← inferType φ}"
    if unchanged && !φ.isAppOf ``QF.nnfWith then throwError "matrix not unchanged: {φ}"
    unless (← whnf w.getAppArgs[1]!).isConstOf ``Quantifier.existsReal do
      throwError "the quantifier is not `∃`: {w.getAppArgs[1]!}"
    unless (← matrixValue φ) == expected do throwError "unexpected matrix {φ}"


/-! Companion theorems at rational points. Each truth value is computed by hand, and the
kernel confirms the rational evaluation that `evalRat_correct` transfers to `ℝ`. -/

/-- `x₀² - 2 < 0`. -/
private def sq : QF 1 := .atom ⟨MvPoly.X 0 * MvPoly.X 0 - MvPoly.C 2, .lt⟩

-- `evalRat_correct`: `(7/5)² = 49/25 < 2` and `0² < 2` hold; `(3/2)² = 9/4 > 2` does not.
example : sq.toProp (fun _ => ((7 / 5 : ℚ) : ℝ)) :=
  (QF.evalRat_correct sq fun _ => 7 / 5).mp (by decide +kernel)
example : sq.toProp (fun _ => ((0 : ℚ) : ℝ)) :=
  (QF.evalRat_correct sq fun _ => 0).mp (by decide +kernel)
example : ¬sq.toProp (fun _ => ((3 / 2 : ℚ) : ℝ)) := fun h =>
  absurd ((QF.evalRat_correct sq fun _ => 3 / 2).mpr h) (by decide +kernel)

-- `evalRat_closed`: at arity zero, `True ↔ 1 > 0` holds and `True ↔ False` does not.
example (ρ : Fin 0 → ℝ) : (QF.iff .tt (.atom ⟨MvPoly.C 1, .gt⟩) : QF 0).toProp ρ :=
  (QF.evalRat_closed _ ρ).mp (by decide +kernel)
example (ρ : Fin 0 → ℝ) : ¬(QF.iff .tt .ff : QF 0).toProp ρ := fun h =>
  absurd ((QF.evalRat_closed _ ρ).mpr h) (by decide +kernel)

-- `nnf_correct`: `nnf` complements the negated `lt` atom to `ge`, and `x₀² - 2 ≥ 0`
-- holds at `3/2`.
example : (QF.not sq).nnf = .atom ⟨MvPoly.X 0 * MvPoly.X 0 - MvPoly.C 2, .ge⟩ := by
  decide +kernel
example : (QF.not sq).nnf.toProp (fun _ => ((3 / 2 : ℚ) : ℝ)) :=
  (QF.nnf_correct _ _).mpr ((QF.evalRat_correct _ fun _ => 3 / 2).mp (by decide +kernel))

-- `rename_correct`: after `x₀ ↦ x₁`, the atom reads coordinate 1 of the target valuation:
-- true at `(3, 7/5)`, false at `(7/5, 3)`.
example : (sq.rename fun _ => (1 : Fin 2)).toProp (fun i => ((![3, 7 / 5] i : ℚ) : ℝ)) :=
  (QF.rename_correct _ sq _).mpr ((QF.evalRat_correct sq fun _ => 7 / 5).mp (by decide +kernel))
example : ¬(sq.rename fun _ => (1 : Fin 2)).toProp (fun i => ((![7 / 5, 3] i : ℚ) : ℝ)) :=
  fun h => absurd ((QF.evalRat_correct sq fun _ => 3).mpr ((QF.rename_correct _ sq _).mp h))
    (by decide +kernel)

-- `Prenex.rename_correct`: `∀ y, x₀² - 2 < 0` renamed to read `x₁` past its binder holds
-- at `(3, 7/5)`, where `x₁² = 49/25 < 2`, and fails at `(7/5, 3)`, where `x₁² = 9 > 2`.
private def allSq : Prenex 1 := .quant .forallReal (.matrix sq.lift)
example : (allSq.rename fun _ => (1 : Fin 2)).toProp (fun i => ((![3, 7 / 5] i : ℚ) : ℝ)) :=
  (Prenex.rename_correct _ _ _).mpr fun y => (QF.lift_correct sq _ y).mpr
    ((QF.evalRat_correct sq fun _ => 7 / 5).mp (by decide +kernel))
example : ¬(allSq.rename fun _ => (1 : Fin 2)).toProp (fun i => ((![7 / 5, 3] i : ℚ) : ℝ)) :=
  fun h => absurd ((QF.evalRat_correct sq fun _ => 3).mpr
    ((QF.lift_correct sq _ 0).mp (((Prenex.rename_correct _ _ _).mp h) 0))) (by decide +kernel)

-- `lift_correct`: the appended coordinate is ignored, whatever its value.
example (x : ℝ) : sq.lift.toProp (append (fun _ => ((7 / 5 : ℚ) : ℝ)) x) :=
  (QF.lift_correct sq _ x).mpr ((QF.evalRat_correct sq fun _ => 7 / 5).mp (by decide +kernel))

-- `drop_correct`: `x₁² - 2 < 0` has degree zero in `x₀`; dropping `x₀` gives `sq`.
private def sq1 : QF 2 := .atom ⟨MvPoly.X 1 * MvPoly.X 1 - MvPoly.C 2, .lt⟩
private theorem sq1_degree : sq1.degree 0 = 0 := by decide +kernel
example : sq1.drop 0 sq1_degree = sq := by decide +kernel
example : sq1.toProp (fun i => ((![3, 7 / 5] i : ℚ) : ℝ)) :=
  (QF.drop_correct 0 sq1 sq1_degree _).mp
    ((QF.evalRat_correct (sq1.drop 0 sq1_degree) fun _ => 7 / 5).mp (by decide +kernel))

-- Dropping the last coordinate: `sq.lift` is `x₀² - 2 < 0` at arity two, of degree zero in
-- `x₁`, so dropping `x₁` gives back `sq`, and `(7/5, 3)` reads `x₀ = 7/5`, where
-- `49/25 < 2`.
private theorem liftSq_degree : sq.lift.degree 1 = 0 := by decide +kernel
example : sq.lift.drop 1 liftSq_degree = sq := by decide +kernel
example : sq.lift.toProp (fun i => ((![7 / 5, 3] i : ℚ) : ℝ)) := by
  refine (QF.drop_correct 1 sq.lift liftSq_degree _).mp ?_
  have h : ((fun i => ((![7 / 5, 3] i : ℚ) : ℝ)) ∘ Fin.succAbove 1) =
      fun i => ((![7 / 5] i : ℚ) : ℝ) := by
    funext j; fin_cases j; rfl
  rw [h]
  exact (QF.evalRat_correct _ ![7 / 5]).mp (by decide +kernel)

-- Dropping a middle coordinate the formula does not read: `x₀ - x₂ < 0` has degree 1 in
-- `x₀` and in `x₂` and degree 0 in `x₁`, so the checked `drop?` accepts only `x₁`, and the
-- result reads the old `x₂` as `x₁`. At `(1, 100, 2)` it holds since `1 < 2`; at
-- `(3, -100, 2)` it fails since `3 > 2`, though the dropped value `-100` is below both.
private def lt02 : QF 3 := .atom ⟨MvPoly.X 0 - MvPoly.X 2, .lt⟩
private theorem lt02_degree : lt02.degree 1 = 0 := by decide +kernel
example : lt02.degree 0 = 1 ∧ lt02.degree 2 = 1 := by decide +kernel
#guard (lt02.drop? 0).isNone && (lt02.drop? 2).isNone
#guard lt02.drop? 1 == some (.atom ⟨MvPoly.X 0 - MvPoly.X 1, .lt⟩)
example : lt02.toProp (fun i => ((![1, 100, 2] i : ℚ) : ℝ)) := by
  refine (QF.drop_correct 1 lt02 lt02_degree _).mp ?_
  have h : ((fun i => ((![1, 100, 2] i : ℚ) : ℝ)) ∘ Fin.succAbove 1) =
      fun i => ((![1, 2] i : ℚ) : ℝ) := by
    funext j; fin_cases j <;> rfl
  rw [h]
  exact (QF.evalRat_correct _ ![1, 2]).mp (by decide +kernel)
example : ¬lt02.toProp (fun i => ((![3, -100, 2] i : ℚ) : ℝ)) := by
  intro hp
  have h : ((fun i => ((![3, -100, 2] i : ℚ) : ℝ)) ∘ Fin.succAbove 1) =
      fun i => ((![3, 2] i : ℚ) : ℝ) := by
    funext j; fin_cases j <;> rfl
  have hd := (QF.drop_correct 1 lt02 lt02_degree _).mpr hp
  rw [h] at hd
  exact absurd ((QF.evalRat_correct _ ![3, 2]).mpr hd) (by decide +kernel)

-- `kernel_correct`: the list form of `sq` holds where `sq` does.
example : sq.toKernel.toProp (fun _ => ((7 / 5 : ℚ) : ℝ)) :=
  (QF.kernel_correct sq _).mpr ((QF.evalRat_correct sq fun _ => 7 / 5).mp (by decide +kernel))

-- At arity zero the list form of the constant `True ↔ False` fails, as the formula does.
example (ρ : Fin 0 → ℝ) : ¬(QF.iff .tt .ff : QF 0).toKernel.toProp ρ := fun h =>
  absurd ((QF.evalRat_closed _ ρ).mpr ((QF.kernel_correct _ ρ).mp h)) (by decide +kernel)

-- `mixed` is `(x₀ < x₁) ↔ ¬(x₁² - 2 ≥ 0)`, that is `(x₀ < x₁) ↔ (x₁² < 2)`, with a
-- negation, a biconditional and two coordinates in the list form. At `(0, 1)` both sides
-- hold; at `(1, 0)` only the right one (`0 < 2`); at `(0, 2)` only the left (`4 > 2`); at
-- `(3, 2)` neither.
private def mixed : QF 2 :=
  .iff (.atom ⟨MvPoly.X 0 - MvPoly.X 1, .lt⟩)
    (.not (.atom ⟨MvPoly.X 1 * MvPoly.X 1 - MvPoly.C 2, .ge⟩))
example : mixed.toKernel.toProp (fun i => ((![0, 1] i : ℚ) : ℝ)) :=
  (QF.kernel_correct mixed _).mpr ((QF.evalRat_correct mixed ![0, 1]).mp (by decide +kernel))
example : ¬mixed.toKernel.toProp (fun i => ((![1, 0] i : ℚ) : ℝ)) := fun h =>
  absurd ((QF.evalRat_correct mixed ![1, 0]).mpr ((QF.kernel_correct mixed _).mp h))
    (by decide +kernel)

-- Executable agreement: the list form passes validation at its arity, and its exact
-- rational evaluation on the point as a list matches `QF.evalRat` and the hand-derived
-- truth value at each point above, and for `sq` on each side of `x² = 2`.
#guard mixed.toKernel.validate.isSome && sq.toKernel.validate.isSome
#guard mixed.toKernel.body.evalRat [0, 1] && mixed.evalRat ![0, 1]
#guard !mixed.toKernel.body.evalRat [1, 0] && !mixed.evalRat ![1, 0]
#guard !mixed.toKernel.body.evalRat [0, 2] && !mixed.evalRat ![0, 2]
#guard mixed.toKernel.body.evalRat [3, 2] && mixed.evalRat ![3, 2]
#guard sq.toKernel.body.evalRat [7 / 5] && sq.evalRat ![7 / 5]
#guard !sq.toKernel.body.evalRat [3 / 2] && !sq.evalRat ![3 / 2]

-- `swap_correct`: adjacent universal binders exchange; the alternation `∀ ∃` is refused.
-- The exchange renames the matrix by `x₀ ↔ x₁`, so `x₀ - x₁ = 0` becomes `x₁ - x₀ = 0`,
-- which differs from the input.
#guard (Prenex.quant .forallReal (.quant .forallReal (.matrix equal)) : Prenex 0).swap? 0 ==
  some (.quant .forallReal (.quant .forallReal (.matrix (.atom ⟨MvPoly.X 1 - MvPoly.X 0, .eq⟩))))
#guard (Prenex.quant .forallReal (.quant .forallReal (.matrix equal)) : Prenex 0).swap? 0 !=
  some (.quant .forallReal (.quant .forallReal (.matrix equal)))
example : ((Prenex.quant .forallReal (.quant .existsReal (.matrix equal)) : Prenex 0).swap?
    0).isNone := by decide +kernel
example (ρ : Fin 0 → ℝ) :
    ∃ q, (Prenex.quant .forallReal (.quant .forallReal (.matrix equal)) : Prenex 0).swap? 0 =
      some q ∧ (q.toProp ρ ↔ (Prenex.quant .forallReal (.quant .forallReal (.matrix equal))).toProp ρ) := by
  obtain ⟨q, hq⟩ : ∃ q, (Prenex.quant .forallReal (.quant .forallReal (.matrix equal)) :
      Prenex 0).swap? 0 = some q := Option.isSome_iff_exists.mp (by decide +kernel)
  exact ⟨q, hq, Prenex.swap_correct 0 _ q ρ hq⟩

end Hex.RealFormula.MathlibConformance
