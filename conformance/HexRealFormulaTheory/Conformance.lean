/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory

public section

/-!
Scoped-normalization regressions and proved real-binder examples for
`HexRealFormulaTheory`.

Oracle: none. Quantified equivalence cannot be certified by sampling, so binder
semantics are checked by proved examples and by the normalization theorem.
Mode: always (`core` profile).

Covered operations:
- `Scoped.toPrenex` on conjunction, negation, implication, biconditional and
  quantifiers, including binders under a free parameter;
- `Prenex.toProp` and `QF.toProp` at concrete valuations.

Covered properties:
- negated quantifiers dualize (`¬∃` becomes `∀¬`), and double negation is the identity;
- a `Scoped.iff` with a quantified operand normalizes exactly as its implication
  expansion, in both polarities, and its prefix duplicates each operand's binders;
- a `Scoped.iff` of quantifier-free operands stays one `QF.iff` matrix node, its
  negation complementing only the right operand;
- `Scoped.toPrenex_correct` holds at an arbitrary free valuation;
- a quantifier prefix over one matrix unfolds by `whnf` with its matrix unchanged;
- binder order is semantic: `∀x ∃y, x = y` holds and `∃x ∀y, x = y` does not.

Covered edge cases: a free parameter lifted past an appended binder, a negated
quantifier, implication with a quantified consequent, a negated biconditional of
oppositely quantified operands, left and right chains of quantified conjuncts, and a
nested binder after a quantified conjunct.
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
  have hzero : (0 : ℝ) = 1 := add_left_cancel (show x + 0 = x + 1 by simpa using h)
  exact zero_ne_one hzero

-- The free coordinate remains arbitrary in the normalization theorem.
example (ρ : Fin 1 → ℝ) : nested.toPrenex.toProp ρ ↔ nested.toProp ρ :=
  nested.toPrenex_correct ρ

private def biconditional : Scoped 1 := .not (.iff
  (.quant .existsReal (.matrix (.atom ⟨MvPoly.X 0 * MvPoly.X 1, .lt⟩)))
  (.quant .forallReal (.matrix (.atom ⟨MvPoly.X 1 ^ 2 - MvPoly.X 0, .ge⟩))))

example (ρ : Fin 1 → ℝ) :
    biconditional.toPrenex.toProp ρ ↔ biconditional.toProp ρ :=
  biconditional.toPrenex_correct ρ

-- A prefix over a quantifier-free body unfolds by `whnf` to `.quant q (.matrix φ)`, with
-- `φ` reducibly of type `QF` at the matrix's arity: the real-coefficient frontends read
-- that matrix argument syntactically and rewrite the verdict about it with `simp`.
open Lean Meta Elab Term in
run_elab do
  for (source, unchanged) in [
      (← `(Scoped.toPrenex (n := 1) (.quant .existsReal (.not (.matrix bound)))), true),
      (← `(Scoped.toPrenex (n := 1)
        (.quant .existsReal (.and (.matrix bound) (.not (.matrix bound))))), false)] do
    let w ← whnf (← instantiateMVars (← elabTerm source none))
    unless w.isAppOfArity ``Prenex.quant 3 do throwError "prefix not exposed: {w}"
    let m ← whnf w.appArg!
    unless m.isAppOfArity ``Prenex.matrix 2 do throwError "matrix not exposed: {m}"
    let φ := m.appArg!
    unless ← withReducible (isDefEq (← inferType φ) (mkApp (mkConst ``QF) m.getAppArgs[0]!)) do
      throwError "matrix type is not reducibly at its arity: {← inferType φ}"
    if unchanged && !φ.isAppOf ``QF.nnfWith then throwError "matrix not unchanged: {φ}"

end Hex.RealFormula.MathlibConformance
