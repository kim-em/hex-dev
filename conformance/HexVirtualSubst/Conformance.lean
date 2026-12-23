/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexVirtualSubst
public import HexVirtualSubst

/-!
**Oracle:** none for `core`. Emitted fixtures (`EmitFixtures.lean`) are checked by pinned Z3 in
`scripts/oracle/virtual_subst_z3.py`, by Redlog (REDUCE `rlqe`) in
`scripts/oracle/virtual_subst_redlog.py`, which decide equivalence, and compared at rational
samples with the exported AFP `Virtual_Substitution` code in
`scripts/oracle/virtual_subst_isabelle.py`. Z3 settles every `ci` record, the one expected
decline by a reason it derives from the input. Of the seeded `elim` records Z3 does not decide,
those Redlog decides are in the `local` fixture, which Redlog must decide, and the rest are
emitted in no fixture (#12201).

**Mode:** `core` is `always`. Z3 is `if_available` in `ci` and installed there; Redlog is
`required` in `ci`, where the setup script installs it; the Isabelle leg is `if_available` in `ci`.
The Redlog and Isabelle legs are `required` under `--profile local`.

**Covered operations:**

* coefficients and degrees: `ListPoly.quadratic`, `ListPoly.coeff`, `ListPoly.lastDegree`,
  `ListPoly.distinct`, `dedup`, `Kernel.degrees`, `Kernel.degreeAt`;
* elimination sets: `testPoints`, `Kernel.rootPoints`, `Kernel.nonvanishing`, `Kernel.elimSet`,
  `Kernel.pointBound`, `Kernel.pointBoundOf`;
* substitution: `Root.value`, `radicalSign` (the `Z`, `P`, `N` formulas), `substitute`,
  `Kernel.substitutePlain`, `Kernel.substituteWithin`, `Kernel.disjuncts`, `eliminate`,
  `eliminateAt`;
* elimination: `Kernel.elimCore`, `Kernel.elim`, `Kernel.elimForall`, `Kernel.elimQuant`,
  `Kernel.elimBatch`, `Kernel.elimFirst`, `Kernel.qe`, `qeM`, `Kernel.decide?`,
  `Kernel.nested`, `Kernel.decideTree`;
* ranking and feasibility: `Order.orderBy`, `Kernel.feasible`, `Kernel.candidates`;
* Gauss pivots: `Gauss.equations`, `Gauss.formulaWork` with `Gauss.words`, `Gauss.bitLen` and
  `Gauss.capPow`, `Gauss.substFormula`, `Gauss.substKeep`, `Gauss.batch`, `Gauss.truncate`;
* simplification and formula walks: `Formula.simplify`, `simplify`, `Simplify.combine`,
  `Simplify.join`, `Formula.dedup`, `Formula.eqv`,
  `Formula.cmp`, `disjuncts`, `conjuncts`, `nnf`, `signEval`, `signEquiv`, the size walks
  `Formula.nodeCount` and `Formula.termCount`, and the exchanges `Formula.swap` and
  `Formula.swapTo`;
* certificates: `Kernel.checkElim`, `Kernel.checkPrefix`, `Kernel.decideCert`, `Kernel.failure`,
  `produce`, `produceM`, `Step.apply`, `applyTrace`, `guardsIn`;
* refutations: `Kernel.checkRefute`, `Kernel.proveForall`, `Kernel.refuteSentence`,
  `Kernel.refute`, `refuteM`, `refuteLoop`, `Leaf.check`, `inequalityRows`, `equalityRows`,
  `productValues`, `prodList`, `produceRefute`, `produceRefuteAuxM`;
* the Positivstellensatz producer: `Psatz.produce`, `Psatz.produceM`, `Psatz.produceEIO`,
  `Psatz.produceAux` and its helpers (`Psatz.support`, `Psatz.monomials`,
  `Psatz.monomialCount`, `Psatz.splitNe`, `Psatz.products`, `Psatz.solveExact`,
  `Psatz.MinTree`, `Psatz.squareFamily`, `Psatz.nextNe`, `Tagged.ofList`);
* the public wrappers `elim`, `elimQuant`, `qe` and `kernelParts`.

Internal steps that the SPEC does not name are not covered operations and carry no three-case
floor: `Simplify.byPosition` is checked on one ordering input, `Simplify.goShort` as the
reference for the short-input simplifier, `Kernel.elimBlock` on two declines of one matrix,
`Kernel.blocks` on million-quantifier prefixes, `Pool.of` at its sixteen-conjunct cutoff,
`Kernel.qeAux`, `qeAuxM`, `Kernel.checkSteps` and `checkPrefixM` on the 100000-quantifier
prefix, `nestedLoop` on a million-node tree, `modifyAt` and `modifyC` along a million
negations, `signEquivImpl`, the compiled sign table, on million-node formulas, and the walks
`Formula.polys`, `Formula.lastDegree` and `Formula.normalizeAtoms` inside the cases above and on
million-node formulas, at constant native stack.

**Covered properties:**

* the SPEC acceptance examples: closed decisions of examples 1 and 3; example 2 decided on the
  quantified-subformula route, its existential's output checked at samples, and its prenex
  form, which reaches degree five in `a` and declines with `degreeExceeded` on the
  certificate route; example 4's `degreeExceeded` decline;
* parameterized exact outputs agree with hand-derived closed forms at rational samples (both
  signs of a symbolic leading coefficient, all three discriminant signs, `a = b = c = 0`),
  including three moderate-size eliminations (see the last section);
* `substitute` of `x` under all six comparisons at each of the three point kinds; through
  `decide?`, `∃ x` over all six comparisons of `x² - 2` (irrational roots) and of `x² + 1`
  (no roots), then selected comparisons just right of a root and at `−∞`;
* the finite-root identity `w² * q((u + v√D)/w) = U + V√D` of `Root.value`, evaluated in
  `ℚ(√D)` at generated roots, and a symbolic atom vanishing at its own roots;
* the `Z`, `P`, `N` formulas give the sign of `U + V√D` on each branch with `V ≠ 0` and
  `D > 0`, and agree with the sign found by squaring over a grid;
* the syntactic test-point bound `6m + 1` and the active-point bound `4m + 1` at fixed
  valuations, which the symbolic quadratic attains;
* `elimSet ⊆ testPoints`, `elimSet.length ≤ pointBound`, `degrees = degreeAt` entrywise, and
  the feasibility threshold `pointBound × size`;
* `Formula.simplify` preserves evaluation; `elimBatch` agrees with step-by-step elimination;
* the Gauss work estimate takes the values of the formula the SPEC states;
* terms are charged before folding and nodes after it; residuals retain the unchanged input;
* `qeM` runs its action before each step's candidate ranking, each candidate and each test
  point, with exact tick counts on a two-step run and a decline, and reports each step's
  coordinate and output through `note`; `Psatz.produceM` runs its action at every search
  node, with exact tick counts on searches of one, three and five nodes, and has no step
  report; a failing action stops the `Psatz.produceM` search;
* each compiled twin agrees with its kernel reduction, and the producers, the sequence-based
  refutation loop and the shared-sign substitution agree with list-based references;
* produced certificates are accepted, and the checker rejects an omitted disjunct, a strengthened
  or reversed comparison, a wrong arity, a stale input, a missing or extra proposal, a false
  output and an exceeded replay budget; traces reject forged scaling and guard identities,
  absent guards and guards from a sibling disjunct; refutations reject missing strictness,
  wrong squares, sign-compatible clashes, `≠` premises, a non-universal or too short prefix and
  unfinished branches.

The SPEC's negative certificates (§Conformance and oracle protocol) are all among these: the
omitted disjunct, the absent guard, the forged scaling and guard identities, the reversed and
the strengthened comparison, and the stale input. A `Proposal` holds only an output and a rewrite trace, and
`Kernel.checkElim` regenerates the roots and radical values by running the elimination itself,
so no radical identity reaches the checker.

**Covered edge cases:** identically zero polynomials, polynomials of degree 0 and unnormalized
atoms with cancelling terms, absent (vacuous) binders, linear and constant degenerations,
coincident roots (`D = 0`), constant negative discriminants whose guards fold to `false`,
irrational roots, negative root denominators, `U = 0` and `H = 0` in the radical signs,
equality just right of a root, a root's own polynomial right of it, nonconstant radicals,
strict versus non-strict boundaries, quantifier alternation, empty prefixes and selections,
degree refusal, malformed arity, indices past the end, and each budget dimension.
-/

namespace Hex.VirtualSubst.Conformance

open Hex.RealFormula

/-! # Coefficients and test points -/

-- `y*x² + 3*x - y`, with `x` the last of two coordinates.
private def p : ListPoly := [([1, 2], 1), ([0, 1], 3), ([1, 0], -1)]

/-- info: { a := [([1], 1)], b := [([0], 3)], c := [([1], -1)] } -/
#guard_msgs in #eval ListPoly.quadratic 1 p
-- The zero polynomial; a polynomial of degree 0 in `x`; an unnormalized input whose `x²`
-- terms cancel and whose repeated `x` terms combine.
#guard ListPoly.quadratic 1 [] == ({ a := [], b := [], c := [] } : ListPoly.Quadratic)
#guard ListPoly.quadratic 1 [([1, 0], 5)] == ({ a := [], b := [], c := [([1], 5)] } : ListPoly.Quadratic)
#guard ListPoly.quadratic 1 [([0, 2], 1), ([1, 1], 2), ([0, 2], -1), ([1, 1], 1), ([2, 0], 1)] ==
  ({ a := [], b := [([1], 3)], c := [([2], 1)] } : ListPoly.Quadratic)
/-- info: 2 -/
#guard_msgs in #eval ListPoly.lastDegree 1 p
/-- info: 0 -/
#guard_msgs in #eval ListPoly.lastDegree 1 [([3, 0], 5)]
/-- info: [] -/
#guard_msgs in #eval ListPoly.coeff 1 1 []
-- Repeated exponents are combined, and cancellation removes the term.
/-- info: [] -/
#guard_msgs in #eval ListPoly.coeff 1 0 [([1, 0], 1), ([1, 0], -1)]
-- The coefficient of `x²` in `p` is `y`; an exponent vector without an entry for `x` has
-- `x`-degree `0`.
/-- info: [([1], 1)] -/
#guard_msgs in #eval ListPoly.coeff 1 2 p
/-- info: 0 -/
#guard_msgs in #eval ListPoly.lastDegree 1 [([3], 5)]

-- One quadratic atom with symbolic leading coefficient: −∞, two quadratic roots and
-- their ε-shifts, and a linear root and its ε-shift.
/-- info: 7 -/
#guard_msgs in #eval (testPoints 1 (.atom p .eq)).length
-- A constant leading coefficient and a zero discriminant give one repeated root.
/-- info: 3 -/
#guard_msgs in #eval (testPoints 1 (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .eq)).length
-- Repeated atoms contribute their boundaries once; `m` distinct atoms give at most `6m+1`.
/-- info: 7 -/
#guard_msgs in #eval (testPoints 1 (.and (.atom p .eq) (.not (.atom p .lt)))).length
#guard let φ : Formula := .and (.atom p .eq) (.atom [([0, 1], 1), ([1, 0], 1)] .lt)
  (testPoints 1 φ).length ≤ 6 * 2 + 1
-- `pointBound` counts the symbolic atom's points exactly. It bounds the repeated
-- root of a nonconstant coefficient by four without its discriminant, and drops
-- the linear points under a nonzero constant leading coefficient.
/-- info: 7 -/
#guard_msgs in #eval Kernel.pointBound false 1 (.atom p .gt)
/-- info: 5 -/
#guard_msgs in #eval Kernel.pointBound false 1 (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .gt)
#guard Kernel.pointBound false 1 (.atom [([2, 0], 1), ([0, 0], -2)] .gt) ==
  (testPoints 1 (.atom [([2, 0], 1), ([0, 0], -2)] .gt)).length
-- `ListPoly.distinct` keeps one copy of each polynomial, in `ListPoly.cmp` order;
-- feasibility reads degrees and the point bound from it.
#guard ListPoly.distinct [p, [([0, 1], 1)], p, [([0, 1], 1)]] == [[([0, 1], 1)], p]
/-- info: [] -/
#guard_msgs in #eval ListPoly.distinct []
#guard Kernel.degreeAt 1 (ListPoly.distinct (Formula.polys (.and (.atom p .eq) (.atom p .lt)))) ==
  Formula.lastDegree 1 (.and (.atom p .eq) (.atom p .lt))
-- An equation whose coefficient `3` of `y` is a nonzero constant restricts the
-- elimination set to its roots: two quadratic roots and the linear root, without
-- `−∞` or the intervals to their right.
#guard Kernel.nonvanishing 1 p
#guard Kernel.elimSet 1 (.and (.atom p .eq) (.atom [([0, 1], 1)] .gt)) == Kernel.rootPoints 1 p
/-- info: 3 -/
#guard_msgs in #eval (Kernel.rootPoints 1 p).length
-- `x² + 1` has the constant discriminant `-4`, so both quadratic guards fold to `false`; a
-- constant has no root; `x² - 2x + 1` has the zero discriminant, so one root `2/2` under the
-- guard `true`; `y*x - 1` has only its linear root `(-c, 0, b) = (1, 0, y)`, guarded by
-- `0 = 0 ∧ y ≠ 0`, recording the vanishing leading coefficient `0`.
/-- info: [] -/
#guard_msgs in #eval Kernel.rootPoints 0 [([2], 1), ([0], 1)]
/-- info: [] -/
#guard_msgs in #eval Kernel.rootPoints 1 [([0, 0], 3)]
#guard Kernel.rootPoints 0 [([2], 1), ([1], -2), ([0], 1)] ==
  [⟨.tt, .root ⟨[([], 2)], [], [([], 2)], [], [], [([2], 1), ([1], -2), ([0], 1)]⟩⟩]
#guard Kernel.rootPoints 1 [([1, 1], 1), ([0, 0], -1)] ==
  [⟨.atom [([1], 1)] .ne, .root ⟨[([0], 1)], [], [([1], 1)], [], [], [([1, 1], 1), ([0, 0], -1)]⟩⟩]
/-- info: 3 -/
#guard_msgs in #eval Kernel.pointBound false 1 (.atom p .eq)
-- Under `∀` the matrix `p ≠ 0 ∨ y > 0` has the counterexample matrix `p = 0 ∧ y ≤ 0`,
-- whose equation restricts the set.
/-- info: 3 -/
#guard_msgs in #eval Kernel.pointBound true 1 (.or (.atom p .ne) (.atom [([0, 1], 1)] .gt))
-- `∀ x, x² - a ≠ 0 ∨ x ≥ 0` holds exactly when `a ≤ 0`, from the two roots alone.
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [.forallReal] (.or (.atom [([2], 1), ([0], 4)] .ne) (.atom [([1], 1)] .ge))
  { maxSteps := 2 }
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [.forallReal] (.or (.atom [([2], 1), ([0], -4)] .ne) (.atom [([1], 1)] .ge))
  { maxSteps := 2 }
-- `∃ x, a x² + b x + 1 = 0` at `(a, b) = (0, 1), (1, 2)` and not at `(0, 0), (1, 1)`.
#guard [(0, 1), (1, 2), (0, 0), (1, 1)].map (fun (a, b) =>
    Kernel.decide? [.existsReal] (.atom [([2], a), ([1], b), ([0], 1)] .eq) { maxSteps := 3 }) ==
  [some true, some true, some false, some false]
-- `x*y - x = 0` vanishes identically in `y` at `x = 0`, so the full set is used.
#guard !Kernel.nonvanishing 1 [([1, 1], 1), ([1, 0], -1)]
-- The zero polynomial vanishes identically; a nonzero constant does not.
#guard !Kernel.nonvanishing 1 [] && Kernel.nonvanishing 1 [([0, 0], 3)]
#guard Kernel.elimSet 1 (.atom [([1, 1], 1), ([1, 0], -1)] .eq) ==
  testPoints 1 (.atom [([1, 1], 1), ([1, 0], -1)] .eq)
-- The disjuncts are built atom by atom, and stop at the first over the budget.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.termBudget) -/
#guard_msgs in #eval Kernel.disjuncts 1 (.atom p .eq) { maxTerms := 1 } (testPoints 1 (.atom p .eq)) 0 0
#guard (Kernel.substituteWithin 1 .negInf 1000 (.atom p .gt) 0).map (·.1) ==
  some (substitute 1 .negInf (.atom p .gt))
/-- info: none -/
#guard_msgs in #eval Kernel.substituteWithin 1 .negInf 0 (.atom p .gt) 0
-- At the root `x = 0` (`u = 0`, `w = 1`) the equation `y*x² + 3x - y = 0` becomes `-y = 0`,
-- one term added to the five already counted: caps of `1000` and `6` admit it with the count
-- `6`, and `5` does not.
private def rootZero₁ : Root := ⟨[], [], [([0], 1)], [], [], []⟩
#guard [1000, 6, 5].map (fun cap => Kernel.substituteWithin 1 (.root rootZero₁) cap (.atom p .eq) 5) ==
  [some (.atom [([1], -1)] .eq, 6), some (.atom [([1], -1)] .eq, 6), none]

/-! # Closed decisions -/

private def ex := Quantifier.existsReal
private def all := Quantifier.forallReal

-- SPEC example 1: `∀ x y, x² + y² ≥ 2xy`, and the strict version is false.
private def sq : ListPoly := [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)]
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [all, all] (.atom sq .ge)
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [all, all] (.atom sq .gt)
-- SPEC example 3: `∀ ε, ε > 0 → ∃ δ, δ > 0 ∧ 2δ < ε`.
private def eps : Formula :=
  .or (.not (.atom [([1, 0], 1)] .gt)) (.and (.atom [([0, 1], 1)] .gt)
    (.atom [([0, 1], 2), ([1, 0], -1)] .lt))
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [all, ex] eps
-- SPEC example 4: `∃ x, x³ = 2` exceeds the quadratic core.
/-- info: none -/
#guard_msgs in #eval Kernel.decide? [ex] (.atom [([3], 1), ([0], -2)] .eq)
-- `∀ y, ∃ x, (x = 0 ↔ y³ = 0)`: the constant operands of the substituted biconditionals
-- fold, so the cubic is never eliminated.
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [all, ex] (.iff (.atom [([0, 1], 1)] .eq) (.atom [([3, 0], 1)] .eq))
-- `∀ y, ∃ x, ((x = 0 ∧ y³ = 0) ↔ y³ = 0)`: the simplified expansion of the biconditional
-- merges the sign conditions on `y³` across its two sides.
#guard Kernel.decide? [all, ex]
    (.iff (.and (.atom [([0, 1], 1)] .eq) (.atom [([3, 0], 1)] .eq)) (.atom [([3, 0], 1)] .eq)) ==
  some true
-- The same with `y³ = 0` repeated 258 times on the left: the repeated conjuncts collapse when
-- the expansion is simplified.
#guard Kernel.decide? [all, ex]
    (.iff (.and (.atom [([0, 1], 1)] .eq)
        ((List.replicate 257 (Kernel.Body.atom [([3, 0], 1)] .eq)).foldr .and
          (.atom [([3, 0], 1)] .eq)))
      (.atom [([3, 0], 1)] .eq)) ==
  some true
-- `∃ y, ∃ x, ¬(y ≠ 0 ↔ (y ≠ 0 ∨ y³ = 0))`: the expansion, no larger than the biconditional,
-- exposes the equation `y = 0` to the next elimination.
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [ex, ex] (.not (.iff (.atom [([1, 0], 1)] .ne)
    (.or (.atom [([1, 0], 1)] .ne) (.atom [([3, 0], 1)] .eq))))
-- `∀ y, ∃ x, y ≤ 0 ∨ (((y³ = 0 ∨ y ≥ 0) ↔ y ≥ 0) ∧ (y = 0 ∨ y ≠ 0))`: the expansion of the
-- biconditional is kept on a tie, so its sign conditions merge with `y ≤ 0`.
#guard Kernel.decide? [all, ex] (.or (.atom [([1, 0], 1)] .le)
    (.and (.iff (.or (.atom [([3, 0], 1)] .eq) (.atom [([1, 0], 1)] .ge)) (.atom [([1, 0], 1)] .ge))
      (.or (.atom [([1, 0], 1)] .eq) (.atom [([1, 0], 1)] .ne)))) == some true
-- `∀ y, ∃ x, ¬y³ = 0 ∧ ¬((y³ = 0 ∧ y + 1 = 0) ↔ y³ = 0)`: the sign conditions of the
-- simplified expansion of the biconditional merge with the enclosing chain.
#guard Kernel.decide? [all, ex]
    (.and (.not (.atom [([3, 0], 1)] .eq))
      (.not (.iff (.and (.atom [([3, 0], 1)] .eq) (.atom [([0, 0], 1), ([1, 0], 1)] .eq))
        (.atom [([3, 0], 1)] .eq)))) ==
  some false
-- The sentence above with `B` repeated 254 times on the left: the repeated conjuncts
-- collapse in the simplified expansion, which keeps the polarity.
#guard Kernel.decide? [all, ex]
    (.and (.not (.atom [([3, 0], 1)] .eq))
      (.not (.iff (.and (.atom [([3, 0], 1)] .eq)
          ((List.replicate 253 (Kernel.Body.atom [([0, 0], 1), ([1, 0], 1)] .eq)).foldr .and
            (.atom [([0, 0], 1), ([1, 0], 1)] .eq)))
        (.atom [([3, 0], 1)] .eq)))) ==
  some false
-- The unrepeated sentence in prenex form with a native biconditional,
-- `¬A ∧ ((A ∧ B) ↔ ¬A)`: the simplified disjunctive expansion of the biconditional
-- clashes with `¬A`, so elimination never meets the cubic.
#guard Kernel.decide? [all, ex]
    (.and (.atom [([3, 0], 1)] .ne)
      (.iff (.and (.atom [([3, 0], 1)] .eq) (.atom [([0, 0], 1), ([1, 0], 1)] .eq))
        (.atom [([3, 0], 1)] .ne))) ==
  some false
-- A constant biconditional folds within the node budget.
#guard match Kernel.elim 0 (.iff .tt .tt) { maxNodes := 1 } with
  | .success .tt => true | _ => false

-- A biconditional beside a sibling atom on one of its operands' polynomials, at both
-- polarities and one level down, with a cubic in the sibling and an operand: every verdict
-- and every declined coordinate and degree agree with the expanded biconditional, which is
-- how sentences reached elimination before native biconditionals.
private def expandIff (p q : Formula) : Formula := .and (.or (.not p) q) (.or (.not q) p)
private def siblings (C L X : Cmp → Formula) (iff : Formula → Formula → Formula) :
    List Formula :=
  [.and (C .ne) (iff (C .eq) (L .ne)), .and (C .ne) (iff (C .ne) (L .ne)),
   .and (C .eq) (iff (C .eq) (L .ne)), .and (C .ne) (iff (L .ne) (C .eq)),
   .and (C .eq) (iff (C .ne) (L .eq)), .and (X .gt) (iff (X .gt) (L .gt)),
   .and (X .gt) (iff (X .le) (L .gt)), .and (C .ne) (.or (X .gt) (iff (C .eq) (L .ne))),
   .or (C .eq) (iff (C .eq) (L .eq)), .or (C .eq) (iff (C .ne) (L .eq)),
   .or (C .ne) (iff (C .eq) (L .ne)), .and (L .eq) (iff (L .ne) (C .gt)),
   .and (L .eq) (iff (C .gt) (L .ne)), .and (L .eq) (iff (L .eq) (C .gt)),
   .or (L .ne) (iff (L .eq) (C .gt))]
private def verdict : Kernel.Outcome → Option Bool × Option Reason
  | .success ψ => (some (Kernel.evalClosed ψ), none)
  | .residual _ _ r => (none, some r)
private def agree (qs : List Quantifier) (C L X : Cmp → Formula) : Bool :=
  ((siblings C L X .iff).zip (siblings C L X expandIff)).all fun (a, b) =>
    verdict (Kernel.qe 0 qs a) == verdict (Kernel.qe 0 qs b)
-- `x³`, `x + 1`, `x`; then `y³`, `x³ + y` and `x + y`, `x` with `x` the last coordinate.
#guard [[ex], [all]].all fun qs =>
  agree qs (.atom [([3], 1)] ·) (.atom [([1], 1), ([0], 1)] ·) (.atom [([1], 1)] ·)
#guard [[all, ex], [ex, all], [ex, ex]].all fun qs =>
  agree qs (.atom [([3, 0], 1)] ·) (.atom [([0, 1], 1), ([1, 0], 1)] ·) (.atom [([0, 1], 1)] ·)
#guard [[all, ex], [ex, all]].all fun qs =>
  agree qs (.atom [([0, 3], 1), ([1, 0], 1)] ·) (.atom [([0, 1], 1), ([1, 0], 1)] ·)
    (.atom [([0, 1], 1)] ·)

-- All six comparisons of `x² - 2`, whose roots are irrational.
private def two : ListPoly := [([2], 1), ([0], -2)]
/-- info: [some true, some true, some true, some true, some true, some true] -/
#guard_msgs in #eval [Cmp.eq, .ne, .lt, .le, .gt, .ge].map (fun c => Kernel.decide? [ex] (.atom two c))
-- `x² + 1`: only `≠`, `>` and `≥` are satisfiable.
private def pos : ListPoly := [([2], 1), ([0], 1)]
/-- info: [some false, some true, some false, some false, some true, some true] -/
#guard_msgs in #eval [Cmp.eq, .ne, .lt, .le, .gt, .ge].map (fun c => Kernel.decide? [ex] (.atom pos c))
-- Root plus ε: `x² = 0 ∧ x > 0` is false (equality needs every derivative to vanish),
-- while `x² > 0 ∧ x > 0` is witnessed only right of the double root.
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [ex] (.and (.atom [([2], 1)] .eq) (.atom [([1], 1)] .gt))
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [ex] (.and (.atom [([2], 1)] .gt) (.atom [([1], 1)] .gt))
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [ex] (.and (.atom [([1], 1)] .gt) (.atom [([1], 1), ([0], -1)] .lt))
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [ex] (.and (.atom [([1], 1)] .gt) (.atom [([1], 1)] .le))
-- Negative infinity: `x < -5 ∧ x² - 2 > 0`, and `x ≤ -5 ∧ x ≥ 0` is false.
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [ex] (.and (.atom [([1], 1), ([0], 5)] .lt) (.atom two .gt))
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [ex] (.and (.atom [([1], 1), ([0], 5)] .le) (.atom [([1], 1)] .ge))
-- Identically zero polynomials.
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [ex] (.atom [] .eq)
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [ex] (.atom [] .lt)
-- Alternation: `∀ x ∃ y, y > x` holds; `∃ y ∀ x, y > x` does not.
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [all, ex] (.atom [([0, 1], 1), ([1, 0], -1)] .gt)
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [ex, all] (.atom [([1, 0], 1), ([0, 1], -1)] .gt)

-- Atoms are normalized before the degree check: `x³ - x³ + x > 0`.
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [ex] (.atom [([3], 1), ([3], -1), ([1], 1)] .gt)
-- A nonconstant radical: `∀ b ∃ x, x² + b*x - 1 = 0`, also checked by the kernel.
private def unitRoot : Formula := .atom [([0, 2], 1), ([1, 1], 1), ([0, 0], -1)] .eq
private def unitRootOut : Option Bool := some true
private def unitRootRun : Option Bool := Kernel.decide? [all, ex] unitRoot
#guard unitRootRun == unitRootOut
example : unitRootRun = unitRootOut := by decide +kernel

/-! # Substitution at each point kind -/

-- The six comparisons of `x` at the root `0`, at `0 + ε`, and at `−∞`.
private def zero : Root := ⟨[], [], [([], 1)], [], [], []⟩
private def atPoint (t : Point) : List Bool :=
  [Cmp.eq, .ne, .lt, .le, .gt, .ge].map fun c => (substitute 0 t (.atom [([1], 1)] c)).evalRat []
/-- info: [true, false, false, true, false, true] -/
#guard_msgs in #eval atPoint (.root zero)
/-- info: [false, true, false, false, true, true] -/
#guard_msgs in #eval atPoint (.eps zero)
/-- info: [false, true, true, true, false, false] -/
#guard_msgs in #eval atPoint .negInf
-- A root's own polynomial is nonzero just right of it, even before its guard is applied.
/-- info: Hex.RealFormula.Kernel.Body.ff -/
#guard_msgs in #eval (substitute 0 (.eps { zero with src := [([1], 1)] }) (.atom [([1], 1)] .eq))

/-! # Finite-root values and radical signs -/

private def nf (p : ListPoly) : ListPoly := MvPoly.Kernel.normalize p
private def nfValue (r : Root) (q : ListPoly.Quadratic) : ListPoly × ListPoly :=
  let (U, V) := r.value q
  (nf U, nf V)
-- `Root.value` at constant roots: `x² - 2` at its root `(0 + 1·√8)/2` is `(0, 0)`; `x + 1` at
-- the same root is `w²·(√2 + 1) = 4 + 2√8`; `x² + x + 1` at the linear root `1/2` (`v = 0`,
-- `D = 0`) is `4·(1/4 + 1/2 + 1) = 7`; `x² + x - 1` at `(1 + √5)/(-2)`, a root with a negative
-- denominator, is `(0, 0)`.
private def rootSqrt2 : Root := ⟨[], [([], 1)], [([], 2)], [([], 8)], [], []⟩
/-- info: ([], []) -/
#guard_msgs in #eval nfValue rootSqrt2 (ListPoly.quadratic 0 two)
/-- info: ([([], 4)], [([], 2)]) -/
#guard_msgs in #eval nfValue rootSqrt2 (ListPoly.quadratic 0 [([1], 1), ([0], 1)])
/-- info: ([([], 7)], []) -/
#guard_msgs in #eval nfValue ⟨[([], 1)], [], [([], 2)], [], [], []⟩ (ListPoly.quadratic 0 [([2], 1), ([1], 1), ([0], 1)])
/-- info: ([], []) -/
#guard_msgs in #eval nfValue ⟨[([], 1)], [([], 1)], [([], -2)], [([], 5)], [], []⟩
    (ListPoly.quadratic 0 [([2], 1), ([1], 1), ([0], -1)])
-- A symbolic atom vanishes identically at its own finite roots, the linear root after its
-- guard's known-zero leading coefficient is dropped (`Root.reduce`).
#guard (Kernel.rootPoints 1 p).all fun t => match t.point with
  | .root r => nfValue r (r.reduce (ListPoly.quadratic 1 p)) == ([], [])
  | _ => false

-- The identity `w² * q((u + v√D)/w) = U + V√D`, checked at rational samples by evaluating
-- `q` in `ℚ(√D)` (pairs `(a, b)` for `a + b√D`) by Horner's rule, independently of the
-- closed form of `Root.value`. Roots are the generated test points of three atoms, at
-- samples where their denominator is nonzero.
private def qmul (d : Rat) (x y : Rat × Rat) : Rat × Rat :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def qadd (x y : Rat × Rat) : Rat × Rat := (x.1 + y.1, x.2 + y.2)
private def scaledValue (ρ : List Rat) (r : Root) (q : ListPoly.Quadratic) : Rat × Rat :=
  let ev := Hex.RealFormula.Kernel.evalTermsRat ρ
  let d := ev r.d
  let w := ev r.w
  let x : Rat × Rat := (ev r.u / w, ev r.v / w)
  let qx := qadd (qmul d (qadd (qmul d (ev q.a, 0) x) (ev q.b, 0)) x) (ev q.c, 0)
  qmul d (w * w, 0) qx
private def valueAt (ρ : List Rat) (r : Root) (q : ListPoly.Quadratic) : Rat × Rat :=
  let ev := Hex.RealFormula.Kernel.evalTermsRat ρ
  let (U, V) := r.value q
  (ev U, ev V)
private def valueRoots : List Root :=
  [.atom p .eq, .atom [([1, 2], 2), ([1, 1], -3), ([0, 0], 1)] .gt,
      .atom [([0, 2], 1), ([1, 1], 1), ([0, 0], -1)] .eq].flatMap fun φ =>
    (testPoints 1 φ).filterMap fun t => match t.point with
      | .root r => some r
      | _ => none
private def valuePolys : List ListPoly :=
  [p, [([1, 0], -1), ([0, 2], 1)], [([0, 1], 3), ([2, 0], 1)], [([0, 0], 5)],
    [([1, 2], 1), ([0, 1], -1)], []]
/-- info: 8 -/
#guard_msgs in #eval valueRoots.length
#guard valueRoots.all fun r => valuePolys.all fun q => [(-2 : Rat), -1 / 2, 1, 3].all fun y =>
  Hex.RealFormula.Kernel.evalTermsRat [y] r.w == 0 ||
    valueAt [y] r (ListPoly.quadratic 1 q) == scaledValue [y] r (ListPoly.quadratic 1 q)

-- The sign formulas `Z`, `P`, `N` of `U + V√D` (`radicalSign`, `H = U² - V²D`) at constants
-- with `V ≠ 0` and `D > 0`, as `(zero, positive, negative)`. One case per branch, the sign
-- derived by hand: `1 + √2 > 0` (`V > 0 ∧ U ≥ 0`), `√3 > 0` (the same at `U = 0`),
-- `-1 + √2 > 0` (`V > 0 ∧ H < 0`, `H = -1`), `3 - √2 > 0` (`V < 0 ∧ U > 0 ∧ H > 0`, `H = 7`),
-- `3 - 2√2 > 0` (the same, `H = 1`), `-2 + √2 < 0` (`N` by `P(2, -1, 2)`, `H = 2 > 0`),
-- `-3 + 2√2 < 0` (`N`, `H = 1`), `1 - √2 < 0` (`N` by `P(-1, 1, 2)`, `H < 0`), `-1 - √2 < 0`
-- (`N` by `V > 0 ∧ U ≥ 0`), `-√3 < 0`, `2 - √4 = 0` and `-3 + √9 = 0` (`Z`: `H = 0`,
-- `UV ≤ 0`), and `2 + √4 > 0` where `H = 0` but `UV > 0`.
private def signsAt (U V D : Int) : Bool × Bool × Bool :=
  let s := radicalSign [([], U)] [([], V)] [([], D)]
  (s.zero.evalRat [], s.pos.evalRat [], s.neg.evalRat [])
private def posS : Bool × Bool × Bool := (false, true, false)
private def negS : Bool × Bool × Bool := (false, false, true)
private def zeroS : Bool × Bool × Bool := (true, false, false)
#guard [signsAt 1 1 2, signsAt 0 1 3, signsAt (-1) 1 2, signsAt 3 (-1) 2, signsAt 3 (-2) 2,
    signsAt (-2) 1 2, signsAt (-3) 2 2, signsAt 1 (-1) 2, signsAt (-1) (-1) 2, signsAt 0 (-1) 3,
    signsAt 2 (-1) 4, signsAt (-3) 1 9, signsAt 2 1 4] ==
  [posS, posS, posS, posS, posS, negS, negS, negS, negS, negS, zeroS, zeroS, posS]
-- Over a grid, against the sign found by squaring: equal signs of `U` and `V` (or one of them
-- zero) give that sign, opposite signs the sign of the larger of `U²` and `V²D`.
private def squaringSign (U V D : Int) : Int :=
  if U.sign == V.sign || V == 0 then U.sign else if U == 0 then V.sign else
    let h := U * U - V * V * D
    if 0 < h then U.sign else if h < 0 then V.sign else 0
#guard (List.range 9).all fun i => (List.range 7).all fun j => [(1 : Int), 2, 3, 4, 8, 9].all fun D =>
  let U : Int := i - 4
  let V : Int := j - 3
  let s := squaringSign U V D
  V == 0 || signsAt U V D == (s == 0, s == 1, s == -1)

/-! # Parameterized exact outputs -/

/-- The output of eliminating the last coordinate, evaluated at a rational sample. -/
private def elimAt (n : Nat) (φ : Formula) (ρ : List Rat) : Option Bool :=
  match Kernel.elim n φ with
  | .success ψ => some (ψ.evalRat ρ)
  | .declined _ => none

-- SPEC example 2: `∃ x, a*x² + b*x + c = 0` with free `a, b, c`.
private def quad : Formula := .atom [([1, 0, 0, 2], 1), ([0, 1, 0, 1], 1), ([0, 0, 1, 0], 1)] .eq
private def quadRoot (a b c : Rat) : Bool :=
  (a == 0 && (b != 0 || c == 0)) || (a != 0 && b * b - 4 * a * c ≥ 0)
private def samples : List (List Rat) :=
  [[1, 0, -1], [1, 2, 1], [1, 0, 1], [-1, 0, 1], [-1, 1, -1], [-2, 3, -1], [0, 2, 5],
    [0, 0, 0], [0, 0, 3], [1 / 2, -1, 1 / 2], [3, 1, 7]]
#guard samples.all fun s => elimAt 3 quad s == some (quadRoot s[0]! s[1]! s[2]!)

-- SPEC example 2 in the prenex form the frontend builds, which copies the existential into
-- both polarities of `↔`: `∀ a b c, ∀ x, ∃ x', (q(x) ≠ 0 ∨ R) ∧ (¬R ∨ q(x') = 0)` for
-- `q = a*x² + b*x + c` and `R = (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b² - 4ac ≥ 0)`, with `¬R`
-- in negation normal form. Eliminating `x'` and then `x` leaves degree five in `a`, so the
-- innermost-first order declines `a` with `degreeExceeded`, and the certificate producer
-- declines.
private def ex2 : Formula :=
  let A : Cmp → Formula := .atom [([1, 0, 0, 0, 0], 1)]
  let B : Cmp → Formula := .atom [([0, 1, 0, 0, 0], 1)]
  let C : Cmp → Formula := .atom [([0, 0, 1, 0, 0], 1)]
  let D : Cmp → Formula := .atom [([0, 2, 0, 0, 0], 1), ([1, 0, 1, 0, 0], -4)]
  let R : Formula := .or (.and (A .eq) (.or (B .ne) (C .eq))) (.and (A .ne) (D .ge))
  let nR : Formula := .and (.or (A .ne) (.and (B .eq) (C .ne))) (.or (A .eq) (D .lt))
  .and (.or (.atom [([1, 0, 0, 2, 0], 1), ([0, 1, 0, 1, 0], 1), ([0, 0, 1, 0, 0], 1)] .ne) R)
    (.or nR (.atom [([1, 0, 0, 0, 2], 1), ([0, 1, 0, 0, 1], 1), ([0, 0, 1, 0, 0], 1)] .eq))
private def ex2Prefix : List Quantifier := [all, all, all, all, ex]
#guard match Kernel.qe 3 [all, ex] ex2 with
  | .success ψ => Formula.lastDegree 0 ψ == 5
  | .residual .. => false
#guard Kernel.qe 0 ex2Prefix ex2 { reorder := false } matches .residual _ _ (.degreeExceeded 0 5 2)
/-- info: none -/
#guard_msgs in #eval produce 0 ex2Prefix ex2
-- The quantified-subformula route closes the full example: the existential, eliminated once
-- as a subformula, is equivalent to `R` for all `a, b, c`.
private def quadR : Formula :=
  let A : Cmp → Formula := .atom [([1, 0, 0], 1)]
  let B : Cmp → Formula := .atom [([0, 1, 0], 1)]
  let C : Cmp → Formula := .atom [([0, 0, 1], 1)]
  let D : Cmp → Formula := .atom [([0, 2, 0], 1), ([1, 0, 1], -4)]
  .or (.and (A .eq) (.or (B .ne) (C .eq))) (.and (A .ne) (D .ge))
/-- info: some true -/
#guard_msgs in #eval Kernel.decideTree
  (.quant all (.quant all (.quant all (.iff (.quant ex (.body quad)) (.body quadR)))))

-- Example 3's inner existential alone eliminates to `ε > 0`.
private def delta : Formula := .and (.atom [([0, 1], 1)] .gt) (.atom [([0, 1], 2), ([1, 0], -1)] .lt)
#guard [(-1 : Rat), 0, 1 / 3, 5].all fun e => elimAt 1 delta [e] == some (decide (0 < e))

-- Symbolic leading coefficient of either sign: `∃ x, a*x > 1` iff `a ≠ 0`.
private def lin : Formula := .atom [([1, 1], 1), ([0, 0], -1)] .gt
#guard [(-2 : Rat), 0, 3].all fun a => elimAt 1 lin [a] == some (a != 0)

-- `∃ x, y*x = 1` is exactly `y ≠ 0`, so `∀ y, y = 0 ∨ ∃ x, y*x = 1` decides.
private def recip : Formula := .atom [([1, 1], 1), ([0, 0], -1)] .eq
#guard Kernel.elim 1 recip == .success (.atom [([1], 1)] .ne)
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [all, ex] (.or (.atom [([1, 0], 1)] .eq) recip)

-- A vacuous binder: `∃ x, y > 0` is `y > 0`.
#guard [(-1 : Rat), 0, 2].all fun y => elimAt 1 (.atom [([1, 0], 1)] .gt) [y] == some (decide (0 < y))

-- `∀ x, x² + b*x + 1 > 0` iff `b² < 4`.
#guard [(-3 : Rat), -2, 0, 1, 2, 5 / 2].all fun b =>
  (match Kernel.elimForall 1 (.atom [([0, 2], 1), ([1, 1], 1), ([0, 0], 1)] .gt) with
    | .success ψ => ψ.evalRat [b]
    | .declined _ => false) == decide (b * b < 4)

/-! # Nested elimination -/

-- `∀ ε, ε ≤ 0 ∨ ∃ δ, δ > 0 ∧ 2δ < ε`, eliminating the existential under the connective.
#guard Kernel.decideTree (.quant all (.or (.body (.atom [([1], 1)] .le))
  (.quant ex (.body (.and (.atom [([0, 1], 1)] .gt) (.atom [([0, 1], 2), ([1, 0], -1)] .lt)))))) ==
  some true
-- `∀ a, (∃ x, x² = a) ↔ a ≥ 0`, as a biconditional node (each side eliminated once)
-- and as its expansion (the existential eliminated twice); the decisions agree.
private def sqrtEx : Kernel.Tree := .quant ex (.body (.atom [([0, 2], 1), ([1, 0], -1)] .eq))
private def nonneg : Kernel.Tree := .body (.atom [([1], 1)] .ge)
/-- info: some true -/
#guard_msgs in #eval Kernel.decideTree (.quant all (.iff sqrtEx nonneg))
/-- info: some true -/
#guard_msgs in #eval Kernel.decideTree (.quant all (.and (.or (.not sqrtEx) nonneg) (.or (.not nonneg) sqrtEx)))
/-- info: some false -/
#guard_msgs in #eval Kernel.decideTree (.quant all (.iff sqrtEx (.not nonneg)))
#guard (Kernel.Tree.iff sqrtEx nonneg).nodeCount == sqrtEx.nodeCount + nonneg.nodeCount + 1
-- A leaf of the wrong arity, and a cubic leaf, are declined.
/-- info: none -/
#guard_msgs in #eval Kernel.decideTree (.quant ex (.body (.atom [([1, 0], 1)] .eq)))
#guard Kernel.nested 0 (.quant ex (.body (.atom [([3], 1), ([0], -2)] .eq))) matches
  .declined (.degreeExceeded 0 3 2)
-- A parameterized output: `∃ x, y*x = 1` is `y ≠ 0`; under a connective it is combined by
-- that connective; `(∃ x, x² = a) ↔ a ≥ 0` holds at every sample of `a`.
#guard Kernel.nested 1 (.quant ex (.body recip)) == .success (.atom [([1], 1)] .ne)
#guard Kernel.nested 1 (.and (.body (.atom [([1], 1)] .gt)) (.quant ex (.body recip))) ==
  .success (.and (.atom [([1], 1)] .gt) (.atom [([1], 1)] .ne))
#guard match Kernel.nested 1 (.iff sqrtEx nonneg) with
  | .success ψ => [(-2 : Rat), -1 / 3, 0, 1, 4].all (ψ.evalRat [·])
  | .declined _ => false

/-! # Gauss pivots -/

-- `∃ x₁, x₁ = x₀ ∧ x₁³ > 2` is `x₀³ > 2`: a pivot lifts the degree bound.
#guard Kernel.elim 1 (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq)
  (.atom [([0, 3], 1), ([0, 0], -2)] .gt)) == .success (.atom [([3], 1), ([0], -2)] .gt)
-- `∃ x, -2x + y = 0 ∧ x²y < 5`, scaled by `(-2)² > 0`.
#guard Kernel.elim 1 (.and (.atom [([0, 1], -2), ([1, 0], 1)] .eq)
  (.atom [([1, 2], 1), ([0, 0], -5)] .lt)) == .success (.atom [([3], 1), ([0], -20)] .lt)
-- `∃ x, 2x = 1 ∧ x⁷ > 1` is false.
/-- info: Hex.VirtualSubst.ElimResult.success (Hex.RealFormula.Kernel.Body.ff) -/
#guard_msgs in #eval Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt))
-- Above the work cap the pivot is skipped, and the decline names the refused pivot.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.pivotBudget 0 7) -/
#guard_msgs in #eval Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt))
  { maxTerms := 2 }
-- A pivot refused only for the size of its result also declines as `pivotBudget`.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.pivotBudget 0 7) -/
#guard_msgs in #eval Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt))
  { maxNodes := 0 }
-- Without Gauss elimination (`maxSteps = 0`) no pivot was refused: the degree bound applies.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.degreeExceeded 0 7 2) -/
#guard_msgs in #eval Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt))
  { maxSteps := 0 }
-- A pivot over the cap gives way to a later one: `x = y + z` would expand
-- `(y + z)³⁰`, while `x = 0` substitutes directly.
#guard Kernel.elim 2 (.and (.atom [([0, 0, 1], 1), ([1, 0, 0], -1), ([0, 1, 0], -1)] .eq)
  (.and (.atom [([0, 0, 1], 1)] .eq) (.atom [([0, 0, 30], 1), ([0, 0, 0], -1)] .lt))) ==
  .success (.atom [([1, 0], 1), ([0, 1], 1)] .eq)
-- A pivot `-2x + y + z = 0` with a multi-term root `(y + z)/2`, scaled by `(-2)⁴`;
-- simplification divides out the content `2`.
#guard Kernel.elimCore 2 (.and (.atom [([0, 0, 1], -2), ([1, 0, 0], 1), ([0, 1, 0], 1)] .eq)
  (.atom [([0, 0, 3], 1), ([0, 0, 0], -1)] .gt)) {} ==
  .success (.atom [([3, 0], 2), ([2, 1], 6), ([1, 2], 6), ([0, 3], 2), ([0, 0], -16)] .gt)
-- `Kernel.elimCore` validates the arity and checks degrees before any test point.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.malformed) -/
#guard_msgs in #eval Kernel.elimCore 1 (.atom [([1], 1)] .eq) {}
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.degreeExceeded 1 3 2) -/
#guard_msgs in #eval Kernel.elimCore 1 (.atom [([0, 3], 1), ([1, 0], -1)] .eq) {}
#guard Kernel.elim 2 (.and (.atom [([0, 0, 1], -2), ([1, 0, 0], 1), ([0, 1, 0], 1)] .eq)
  (.atom [([0, 0, 3], 1), ([0, 0, 0], -1)] .gt)) ==
  .success (.atom [([3, 0], 1), ([2, 1], 3), ([1, 2], 3), ([0, 3], 1), ([0, 0], -8)] .gt)
-- An equation reaches the top level through a negated disjunction, but not
-- through a disjunction.
#guard Kernel.elim 1 (.not (.or (.atom [([0, 1], 1), ([1, 0], -1)] .ne) (.atom [([0, 3], 1)] .le))) ==
  .success (.atom [([3], 1)] .gt)
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.degreeExceeded 1 3 2) -/
#guard_msgs in #eval Kernel.elim 1 (.or (.atom [([0, 1], 1), ([1, 0], -1)] .eq) (.atom [([0, 3], 1)] .gt))
-- A pivot whose result is over the node budget gives way to a later one.
/-- info: Hex.VirtualSubst.ElimResult.success (Hex.RealFormula.Kernel.Body.ff) -/
#guard_msgs in #eval Kernel.elim 1 (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq)
  (.and (.atom [([0, 1], 1)] .eq) (.atom [([0, 3], 1)] .gt))) { maxNodes := 1 }
-- Sparse high powers: `x = 0` substitutes into `x⁵⁰⁰⁰⁰⁰` by repeated squaring,
-- and the estimate for `x = y + z` against `x^(10¹²)` is capped, not expanded.
private def sparseOut₀ : ElimResult Formula := .success .tt
private def sparseOut₁ : ElimResult Formula := .declined (.pivotBudget 2 1000000000000)
private def sparseRun₀ : ElimResult Formula :=
  Kernel.elim 0 (.and (.atom [([1], 1)] .eq) (.atom [([500000], 1)] .eq))
#guard sparseRun₀ == sparseOut₀
private def sparseRun₁ : ElimResult Formula :=
  Kernel.elim 2 (.and (.atom [([0, 0, 1], 1), ([1, 0, 0], -1), ([0, 1, 0], -1)] .eq)
    (.atom [([0, 0, 1000000000000], 1)] .gt))
#guard sparseRun₁ == sparseOut₁
-- The same in kernel replay, and `x = 0` against `x^(10¹²) + 1 > 0`, whose
-- scaling powers of the unit `b = 1` the kernel must not hand to `Nat.pow`.
example : sparseRun₀ = sparseOut₀ := by decide +kernel
example : sparseRun₁ = sparseOut₁ := by decide +kernel
example : Kernel.elim 0 (.and (.atom [([1], 1)] .eq)
    (.atom [([1000000000000], 1), ([0], 1)] .gt)) = .success .tt := by
  decide +kernel
-- Under `∀`, the size check on a pivot's result includes the outer negation,
-- so an oversized first pivot gives way to a later one.
/-- info: Hex.VirtualSubst.ElimResult.success (Hex.RealFormula.Kernel.Body.tt) -/
#guard_msgs in #eval Kernel.elimForall 1 (.not (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq)
  (.and (.atom [([0, 1], 1)] .eq) (.atom [([0, 3], 1)] .gt)))) { maxNodes := 5 }
-- A parametric coefficient is not a pivot.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.degreeExceeded 1 3 2) -/
#guard_msgs in #eval Kernel.elim 1 (.and (.atom [([1, 1], 1), ([0, 0], -1)] .eq) (.atom [([0, 3], 1)] .gt))

/-! # Order within a block -/

/-- `Order.orderBy` with the degrees of `φ`. -/
private def rank (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) : List Nat :=
  Order.orderBy n b slots (Gauss.equations (q == .forallReal) φ) (Formula.lastDegree · φ)

-- `∃ x y, x = 0 ∧ xy³ + y² = 1`: the pivot `x` is eliminated before the
-- innermost `y`, of degree three, and leaves `y² = 1`.
private def pivotOuter : Formula :=
  .and (.atom [([1, 0], 1)] .eq) (.atom [([1, 3], 1), ([0, 2], 1), ([0, 0], -1)] .eq)
/-- info: Hex.VirtualSubst.Kernel.Outcome.success (Hex.RealFormula.Kernel.Body.tt) -/
#guard_msgs in #eval Kernel.qe 0 [ex, ex] pivotOuter
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.degreeExceeded 1 3 2) -/
#guard_msgs in #eval Kernel.elim 1 pivotOuter
-- Blocks do not mix: under `∀ x ∃ y` the innermost `y` is eliminated first.
#guard Kernel.qe 0 [all, ex] pivotOuter ==
  .residual [all, ex] pivotOuter (.degreeExceeded 1 3 2)
-- Without a pivot the least degree goes first, and a refusal of the whole block
-- names the coordinate tried first: `x` of degree three, before `y` of degree four.
private def cubicQuartic : Formula :=
  .atom [([3, 0], 1), ([0, 4], 1), ([0, 0], -1)] .eq
#guard Kernel.qe 0 [ex, ex] cubicQuartic ==
  .residual [ex, ex] cubicQuartic (.degreeExceeded 0 3 2)
example : Kernel.decide? [ex, ex] pivotOuter = some true := by decide +kernel
/-- info: [0, 1] -/
#guard_msgs in #eval rank ex 0 1 [0, 1] pivotOuter
/-- info: [0, 1] -/
#guard_msgs in #eval rank ex 0 1 [0, 1] cubicQuartic
-- Ties go to the innermost source binder.
/-- info: [1, 0] -/
#guard_msgs in #eval rank ex 0 1 [0, 1] (.atom [([2, 0], 1), ([0, 2], 1)] .eq)
/-- info: [0, 1] -/
#guard_msgs in #eval rank ex 0 1 [1, 0] (.atom [([2, 0], 1), ([0, 2], 1)] .eq)
-- The tie key does not depend on the block's current width.
/-- info: [1, 0] -/
#guard_msgs in #eval rank ex 0 1 [2, 3] (.atom [([3, 0], 1), ([0, 3], 1)] .eq)
-- A declining first candidate gives way to the next, which is reported.
private def cubeSquare : Formula :=
  .and (.atom [([3, 0], 1), ([0, 0], -1)] .gt) (.atom [([0, 2], 1)] .gt)
#guard Kernel.elimFirst ex 1 cubeSquare {} id [0, 1] ==
  .success (1, .atom [([3], 1), ([0], -1)] .gt)
-- When every candidate declines, the first one's reason names its source binder.
private def firstOut : ElimResult (Nat × Formula) := .declined (.degreeExceeded 5 3 2)
private def firstRun : ElimResult (Nat × Formula) :=
  Kernel.elimFirst ex 1 cubicQuartic {} (· + 5) [0, 1]
#guard firstRun == firstOut
-- After the pivot `x` of `∃ x y z, x = 0 ∧ y⁴ + z³ = 1` takes the innermost slot,
-- `z` occupies slot 0, and the residual's reason names its source binder 2.
private def pivotQuartic : Formula :=
  .and (.atom [([1, 0, 0], 1)] .eq) (.atom [([0, 4, 0], 1), ([0, 0, 3], 1), ([0, 0, 0], -1)] .eq)
private def pivotQuarticOut : Kernel.Outcome :=
  .residual [ex, ex] (.atom [([3, 0], 1), ([0, 4], 1), ([0, 0], -1)] .eq) (.degreeExceeded 2 3 2)
private def pivotQuarticRun : Kernel.Outcome := Kernel.qe 0 [ex, ex, ex] pivotQuartic
#guard pivotQuarticRun == pivotQuarticOut
-- A candidate whose test points times the matrix size exceed the budget is not
-- attempted; with none left, the step declines with `sizeEstimate`.
/-- info: [] -/
#guard_msgs in #eval Kernel.candidates ex 0 1 [0, 1] (.atom [([2, 0], 1), ([0, 2], 1), ([0, 0], -1)] .eq)
  { maxNodes := 1 }
#guard Kernel.qe 0 [ex, ex] (.atom [([2, 0], 1), ([0, 2], 1), ([0, 0], -1)] .eq) { maxNodes := 1 } ==
  .residual [ex, ex] (.atom [([2, 0], 1), ([0, 2], 1), ([0, 0], -1)] .eq) .sizeEstimate
-- Pivots and degrees above two stay candidates whatever the size.
/-- info: [0, 1] -/
#guard_msgs in #eval Kernel.candidates ex 0 1 [0, 1] pivotOuter { maxNodes := 1 }
-- Under the default budget both coordinates of `x² + y² - 1 = 0` are feasible, the tie going
-- to the innermost; with `reorder` off the innermost is the only candidate.
/-- info: [1, 0] -/
#guard_msgs in #eval Kernel.candidates ex 0 1 [0, 1] (.atom [([2, 0], 1), ([0, 2], 1), ([0, 0], -1)] .eq) {}
/-- info: [1] -/
#guard_msgs in #eval Kernel.candidates ex 0 1 [0, 1] pivotOuter { reorder := false }
-- With `reorder` off, a block is eliminated innermost first.
#guard Kernel.qe 0 [ex, ex] pivotOuter { reorder := false } ==
  .residual [ex, ex] pivotOuter (.degreeExceeded 1 3 2)
-- `qeM` runs its action before each step's candidate ranking, before each candidate and before
-- each test point, and reports each step's coordinate and output through `note`. On
-- `pivotOuter` the block starting at `0` first ranks (one tick) and tries the pivot `x`,
-- coordinate 0 (one tick), which Gauss elimination removes without test points, leaving
-- `y² - 1 = 0`; it then ranks and tries `y`, now coordinate 0 (two ticks), whose two roots `±1`
-- are its elimination set (two ticks), leaving `true`: six ticks. Under `∀ x ∃ y` the inner
-- block ranks and tries `y` of degree three (two ticks) and declines, with no step; a
-- malformed matrix is rejected before any action runs.
private def qeRun (n : Nat) (qs : List Quantifier) (φ : Formula) :
    Kernel.Outcome × Nat × List (Nat × Nat × Formula) :=
  let (o, t, steps) := Id.run ((qeM (m := StateM (Nat × List (Nat × Nat × Formula)))
    (modify fun (t, s) => (t + 1, s)) n qs φ {} []
    (fun b j ψ => modify fun (t, s) => (t, s ++ [(b, j, ψ)]))).run (0, []))
  (o, t, steps)
#guard qeRun 0 [ex, ex] pivotOuter ==
  (.success .tt, 6, [(0, 0, .atom [([2], 1), ([0], -1)] .eq), (0, 0, .tt)])
#guard qeRun 0 [all, ex] pivotOuter ==
  (.residual [all, ex] pivotOuter (.degreeExceeded 1 3 2), 2, [])
-- With one free coordinate the block starts at `1`: `∃ x, y*x = 1` ranks and tries `x`,
-- coordinate 1, and substitutes its one linear root, three ticks, and reports `(1, 1, y ≠ 0)`.
-- In `∀ x ∃ y, y > x` the inner block starts at `1` and eliminates `y`, coordinate 1, to
-- `true`; the outer block then eliminates `x`, coordinate 0.
#guard qeRun 1 [ex] recip == (.success (.atom [([1], 1)] .ne), 3, [(1, 1, .atom [([1], 1)] .ne)])
/-- info: [(1, 1, Hex.RealFormula.Kernel.Body.tt), (0, 0, Hex.RealFormula.Kernel.Body.tt)] -/
#guard_msgs in #eval (qeRun 0 [all, ex] (.atom [([0, 1], 1), ([1, 0], -1)] .gt)).2.2
#guard qeRun 0 [] (.atom [([1], 1)] .gt) == (.residual [] (.atom [([1], 1)] .gt) .malformed, 0, [])
#guard [(0, [ex, ex], pivotOuter), (0, [ex, ex], cubicQuartic), (0, [all, all], .atom sq .ge),
    (0, [all, ex], eps), (1, [ex], recip)].all fun (n, qs, φ) =>
  (qeRun n qs φ).1 == Kernel.qe n qs φ

/-! # Refusals and budgets -/

-- SPEC example 4: `∀ y ∃ x, x³ = y` reports the offending coordinate and degree.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.degreeExceeded 1 3 2) -/
#guard_msgs in #eval Kernel.elim 1 (.atom [([0, 3], 1), ([1, 0], -1)] .eq)
#guard Kernel.qe 0 [all, ex] (.atom [([0, 3], 1), ([1, 0], -1)] .eq) ==
  .residual [all, ex] (.atom [([0, 3], 1), ([1, 0], -1)] .eq) (.degreeExceeded 1 3 2)
-- An exponent list of the wrong length is malformed input.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.malformed) -/
#guard_msgs in #eval Kernel.elim 1 (.atom [([1], 1)] .eq)
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.stepBudget) -/
#guard_msgs in #eval Kernel.elim 0 (.atom two .gt) { maxSteps := 2 }
-- The equation's two roots are its whole elimination set.
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.stepBudget) -/
#guard_msgs in #eval Kernel.elim 0 (.atom two .eq) { maxSteps := 1 }
#guard (Kernel.elim 0 (.atom two .eq) { maxSteps := 2 }) matches .success _
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.nodeBudget) -/
#guard_msgs in #eval Kernel.elim 0 (.atom two .eq) { maxNodes := 0 }
-- Equal atom polynomials share their coefficients and their sign at each point:
-- the disjuncts agree with substitution occurrence by occurrence, and the term
-- budget trips at the same occurrence.
private def sA : ListPoly := [([1, 0], -1), ([0, 1], 1)]
private def sB : ListPoly := [([0, 0], -2), ([0, 1], 1)]
private def shared : Formula :=
  .and (.atom sA .gt) (.or (.atom sA .le) (.and (.atom sB .lt) (.not (.atom sA .ne))))
#guard Kernel.disjuncts 1 shared {} (Kernel.elimSet 1 shared) 0 0 ==
  .success ((Kernel.elimSet 1 shared).map fun t => mkAnd t.guard (Kernel.substitutePlain 1 t.point shared))
-- With a symbolic leading coefficient: the linear root's guard drops the known-zero
-- coefficient, and at `ε` the source polynomial's own zero sign is dropped.
private def sQ : ListPoly := [([1, 2], 1), ([0, 1], 1), ([0, 0], -1)]
private def sharedQ : Formula :=
  .and (.atom sQ .gt) (.or (.atom sQ .lt) (.or (.atom sQ .ne) (.atom sQ .eq)))
#guard Kernel.disjuncts 1 sharedQ {} (Kernel.elimSet 1 sharedQ) 0 0 ==
  .success ((Kernel.elimSet 1 sharedQ).map fun t => mkAnd t.guard (Kernel.substitutePlain 1 t.point sharedQ))
-- The interval right of a root reads the signs at that root only when it follows
-- that root: reversed, and with every root before every interval.
private def agrees (φ : Formula) (pts : List TestPoint) : Bool :=
  Kernel.disjuncts 1 φ {} pts 0 0 == .success (pts.map fun t => mkAnd t.guard (Kernel.substitutePlain 1 t.point φ))
private def rootsFirst (pts : List TestPoint) : List TestPoint :=
  pts.filter (fun t => t.point matches .root _) ++ pts.filter (fun t => !t.point matches .root _)
private def copyRoot (r : Root) : Root :=
  ⟨r.u.map id, r.v.map id, r.w.map id, r.d.map id, r.known.map id, r.src.map id⟩
-- An interval after an equal root built separately takes over its data.
private def copied (pts : List TestPoint) : List TestPoint :=
  pts.map fun t => match t.point with
    | .eps r => ⟨t.guard, .eps (copyRoot r)⟩
    | _ => t
#guard [shared, sharedQ].all fun φ =>
  agrees φ (Kernel.elimSet 1 φ).reverse && agrees φ (rootsFirst (Kernel.elimSet 1 φ)) &&
    agrees φ (copied (Kernel.elimSet 1 φ))
-- The compiled public substitution and elimination agree with substitution as
-- written (`Kernel.substitutePlain`) on the same point orders, and on one atom.
private def plainAt (φ : Formula) (pts : List TestPoint) : Formula :=
  mkOrList (pts.map fun t => mkAnd t.guard (Kernel.substitutePlain 1 t.point φ))
private def publicAgrees (φ : Formula) : Bool :=
  let pts := testPoints 1 φ
  pts.all (fun t => substitute 1 t.point φ == Kernel.substitutePlain 1 t.point φ) &&
    eliminate 1 φ == plainAt φ pts &&
    [pts.reverse, rootsFirst pts, copied pts].all fun ps => eliminateAt 1 ps φ == plainAt φ ps
#guard [shared, sharedQ, .atom sQ .gt, .tt].all publicAgrees
/-- info: Hex.RealFormula.Kernel.Body.ff -/
#guard_msgs in #eval eliminateAt 1 [] shared
-- The terms charged for `shared` total 26, so the budget fits from 26 terms on. Its points
-- are `−∞` and `x = y`, `x = 2` with their intervals, all guarded by `true` (no terms): both
-- atoms are linear in `x` with leading coefficient `1`. At `−∞` every sign folds to a constant.
-- At `x = y`, `sA` vanishes identically and `sB` becomes `y - 2` (two terms), charged once by
-- `sB < 0`, at the root and at its interval. At `x = 2`, `sA` becomes `2 - y`: at the root
-- `sA > 0`, `sA ≤ 0` and `sA ≠ 0` charge 2, 4 and 4; at the interval `sA > 0` is
-- `2 - y > 0 ∨ 2 - y = 0` (4), `sA ≤ 0` is `2 - y < 0` (2) and `sA ≠ 0` both (6). The source
-- polynomial `sB` folds at both. That is `2 + 2 + 10 + 12 = 26`.
private def sharedCaps : List Bool :=
  [0, 12, 25, 26, 1000].map fun k =>
    Kernel.disjuncts 1 shared { maxTerms := k } (Kernel.elimSet 1 shared) 0 0 matches .success _
private def sharedCapsOut : List Bool := [false, false, false, true, true]
#guard sharedCaps == sharedCapsOut
example : sharedCaps = sharedCapsOut := by decide
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.termBudget) -/
#guard_msgs in #eval Kernel.elim 3 quad.not { maxTerms := 1 }
-- The node budget of `∀` applies to the simplified output, after the outer
-- negation: the negated fifteen-node disjunction simplifies to `x² - 4 < 0`.
private def posQuad : Formula := .atom [([0, 2], 1), ([1, 1], 1), ([0, 0], 1)] .gt
#guard match Kernel.elimCore 1 posQuad.not {} with
  | .success ψ => Kernel.elimForall 1 posQuad { maxNodes := Formula.nodeCount ψ } ==
      .success (.atom [([2], 1), ([0], -4)] .lt)
  | .declined _ => false
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.nodeBudget) -/
#guard_msgs in #eval Kernel.elimForall 1 posQuad { maxNodes := 0 }
-- Terms are counted before folding across disjuncts too: at `−∞`, `y*x + 1 > 0`
-- becomes `y < 0 ∨ y = 0`, two terms, even where a false guard folds the
-- disjunct away.
private def yxPlusOne : Formula := .atom [([1, 1], 1), ([0, 0], 1)] .gt
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.termBudget) -/
#guard_msgs in #eval Kernel.disjuncts 1 yxPlusOne { maxTerms := 3 } [⟨.ff, .negInf⟩, ⟨.ff, .negInf⟩] 0 0
#guard Kernel.disjuncts 1 yxPlusOne { maxTerms := 4 } [⟨.ff, .negInf⟩, ⟨.ff, .negInf⟩] 0 0 ==
  .success [.ff, .ff]
-- A guard's terms are charged even when its disjunct folds to `false`.
private def yPos : Formula := .atom [([1], 1)] .gt
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.termBudget) -/
#guard_msgs in #eval Kernel.disjuncts 1 .ff { maxTerms := 1 } [⟨yPos, .negInf⟩, ⟨yPos, .negInf⟩] 0 0
#guard Kernel.disjuncts 1 .ff { maxTerms := 2 } [⟨yPos, .negInf⟩, ⟨yPos, .negInf⟩] 0 0 ==
  .success [.ff, .ff]
-- The matrix arity is checked even under an empty prefix.
#guard Kernel.qe 0 [] (.atom [([1], 1)] .gt) == .residual [] (.atom [([1], 1)] .gt) .malformed
/-- info: none -/
#guard_msgs in #eval Kernel.decide? [] (.atom [([1], 1)] .gt)

/-! # One quantifier, elimination sets and feasibility -/

-- `Kernel.elimQuant` is `elim` for `∃` and `elimForall` for `∀`: `∃ x, y*x = 1` is `y ≠ 0`,
-- `∀ x, x² + b*x + 1 > 0` is `b² - 4 < 0`, `∀ x, ⊤` is `⊤`, `∀ x, x + 1 > 0` is false, and a
-- cubic and a malformed matrix are declined.
/-- info: Hex.VirtualSubst.ElimResult.success (Hex.RealFormula.Kernel.Body.atom [([1], 1)] (Hex.RealFormula.Cmp.ne)) -/
#guard_msgs in #eval Kernel.elimQuant ex 1 recip
/--
info: Hex.VirtualSubst.ElimResult.success (Hex.RealFormula.Kernel.Body.atom [([2], 1), ([0], -4)] (Hex.RealFormula.Cmp.lt))
-/
#guard_msgs in #eval Kernel.elimQuant all 1 posQuad
/-- info: Hex.VirtualSubst.ElimResult.success (Hex.RealFormula.Kernel.Body.tt) -/
#guard_msgs in #eval Kernel.elimQuant all 0 .tt
/-- info: Hex.VirtualSubst.ElimResult.success (Hex.RealFormula.Kernel.Body.ff) -/
#guard_msgs in #eval Kernel.elimQuant all 0 (.atom [([1], 1), ([0], 1)] .gt)
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.degreeExceeded 1 3 2) -/
#guard_msgs in #eval Kernel.elimQuant all 1 (.atom [([0, 3], 1), ([1, 0], -1)] .eq)
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.malformed) -/
#guard_msgs in #eval Kernel.elimQuant ex 1 (.atom [([1], 1)] .eq)

-- `Kernel.degrees`: the largest exponent of every coordinate, the shorter vectors padded.
/-- info: [] -/
#guard_msgs in #eval Kernel.degrees []
/-- info: [1, 2] -/
#guard_msgs in #eval Kernel.degrees [p]
/-- info: [3, 1, 4] -/
#guard_msgs in #eval Kernel.degrees [[([3], 1)], [([0, 1, 4], 1), ([2], 5)]]
-- It equals `degreeAt` entrywise, past the longest exponent vector too.
#guard [[p], [[([3], 1)], [([0, 1, 4], 1), ([2], 5)]], Formula.polys shared, Formula.polys sharedQ,
    [[]], []].all fun ps =>
  (List.range 5).all fun j => (Kernel.degrees ps).getD j 0 == Kernel.degreeAt j ps

-- `Kernel.pointBoundOf`: the restricted set of `p = 0` counts its two quadratic roots and its
-- linear one; of `x² + x = 0`, whose quadratic coefficient is a nonzero constant, the two
-- quadratic roots alone. With no restricting equation: `−∞` and four quadratic and two linear
-- points for the symbolic `p`; `−∞` alone for no atom; the four quadratic points of `x² - 2`,
-- whose coefficients are constants; none for `x² + 1`, whose guards fold to `false`; and the
-- equation `y*x - y = 0`, which vanishes identically at `y = 0`, restricts nothing.
/-- info: 3 -/
#guard_msgs in #eval Kernel.pointBoundOf 1 [p] [p]
/-- info: 2 -/
#guard_msgs in #eval Kernel.pointBoundOf 1 [[([0, 2], 1), ([0, 1], 1)]] []
/-- info: 7 -/
#guard_msgs in #eval Kernel.pointBoundOf 1 [] [p]
/-- info: 1 -/
#guard_msgs in #eval Kernel.pointBoundOf 1 [] []
/-- info: 5 -/
#guard_msgs in #eval Kernel.pointBoundOf 1 [] [[([0, 2], 1), ([0, 0], -2)]]
/-- info: 1 -/
#guard_msgs in #eval Kernel.pointBoundOf 1 [] [[([0, 2], 1), ([0, 0], 1)]]
/-- info: 3 -/
#guard_msgs in #eval Kernel.pointBoundOf 1 [[([1, 1], 1), ([1, 0], -1)]] [[([1, 1], 1), ([1, 0], -1)]]

-- `Kernel.feasible`: without a pivot or a degree above two, the point bound times the matrix
-- size must fit both budgets. `x² - 2` has five points, so the size `(3, 2)` needs 15 nodes
-- and 10 terms, also for `y² - 2` with `y` moved to the last coordinate. A pivot, or a
-- degree above two, is attempted at zero budgets.
private def x1Sq : ListPoly := [([0, 2], 1), ([0, 0], -2)]
private def x0Sq : ListPoly := [([2, 0], 1), ([0, 0], -2)]
#guard Kernel.feasible 1 [] [x1Sq] #[0, 2] (3, 2) { maxNodes := 15, maxTerms := 10 } 1
#guard !Kernel.feasible 1 [] [x1Sq] #[0, 2] (3, 2) { maxNodes := 14, maxTerms := 10 } 1
#guard !Kernel.feasible 1 [] [x1Sq] #[0, 2] (3, 2) { maxNodes := 15, maxTerms := 9 } 1
#guard Kernel.feasible 1 [] [x0Sq] #[2, 0] (3, 2) { maxNodes := 15, maxTerms := 10 } 0
#guard !Kernel.feasible 1 [] [x0Sq] #[2, 0] (3, 2) { maxNodes := 14, maxTerms := 10 } 0
#guard [0, 1].all (Kernel.feasible 1 [[([0, 1], 1), ([1, 0], -1)]] [[([0, 1], 1), ([1, 0], -1)]]
  #[1, 1] (3, 2) { maxNodes := 0, maxTerms := 0 })
#guard Kernel.feasible 1 [] [[([3, 0], 1), ([0, 1], 1)]] #[3, 1] (3, 2)
  { maxNodes := 0, maxTerms := 0 } 0
#guard !Kernel.feasible 1 [] [[([3, 0], 1), ([0, 1], 1)]] #[3, 1] (3, 2)
  { maxNodes := 0, maxTerms := 0 } 1

-- Properties of the elimination set over matrices with and without a restricting equation:
-- it is a subset of `testPoints` (`elimSet_sub`), and no longer than `pointBound`.
private def setCases : List Formula :=
  [.atom p .eq, .and (.atom p .eq) (.atom [([0, 1], 1)] .gt), .atom [([1, 1], 1), ([1, 0], -1)] .eq,
    shared, sharedQ, yxPlusOne, .and (.atom x1Sq .eq) (.atom p .lt), .or (.atom p .ne) (.atom sA .gt),
    .and (.atom p .gt) (.and (.atom sQ .le) (.atom [([1, 2], -1), ([0, 0], 3)] .ne)), .tt]
#guard setCases.all fun φ => (Kernel.elimSet 1 φ).all ((testPoints 1 φ).contains ·)
#guard setCases.all fun φ => (Kernel.elimSet 1 φ).length ≤ Kernel.pointBound false 1 φ
-- At a fixed valuation at most `4m + 1` test points are active (their guard holds), for `m`
-- distinct atom polynomials. The symbolic `p` reaches the bound wherever `y ≠ 0` (`−∞` and
-- both quadratic roots with their intervals) and has three at `y = 0` (`−∞` and the linear root
-- with its interval).
private def active (φ : Formula) (y : Rat) : Nat :=
  ((testPoints 1 φ).filter (·.guard.evalRat [y])).length
/-- info: [5, 3, 5, 5] -/
#guard_msgs in #eval [(-2 : Rat), 0, 1 / 2, 3].map (active (.atom p .eq))
#guard setCases.all fun φ => [(-2 : Rat), -1, 0, 1 / 2, 2, 3].all fun y =>
  active φ y ≤ 4 * (dedup (Formula.polys φ)).length + 1

/-! # Certificates -/

private def out (ψ : Formula) (trace : List Step := []) : Proposal := { output := ψ, trace }

-- The reference producer's output is accepted and no larger than the exact one,
-- which is already simplified.
private def quadCert : List Proposal := (produce 3 [ex] quad).getD []
/-- info: 1 -/
#guard_msgs in #eval quadCert.length
#guard Kernel.checkPrefix 3 [ex] quad quadCert |>.isSome
#guard match Kernel.elim 3 quad with
  | .success ψ => quadCert.all (Formula.nodeCount ·.output ≤ Formula.nodeCount ψ)
  | .declined _ => false
/-- info: some true -/
#guard_msgs in #eval (produce 0 [all, all] (.atom sq .ge)).bind (Kernel.decideCert [all, all] (.atom sq .ge))
/-- info: some false -/
#guard_msgs in #eval (produce 0 [all, all] (.atom sq .gt)).bind (Kernel.decideCert [all, all] (.atom sq .gt))
-- `∃ x, x² - 2 > 0` is true, with the exact output `⊤` as its certificate; rejected: no
-- certificate, a false output, and one proposal too many.
/-- info: some true -/
#guard_msgs in #eval Kernel.decideCert [ex] (.atom two .gt) [out .tt]
#guard Kernel.decideCert [all, all] (.atom sq .ge) [] == none
/-- info: none -/
#guard_msgs in #eval Kernel.decideCert [ex] (.atom two .gt) [out .ff]
/-- info: none -/
#guard_msgs in #eval Kernel.decideCert [ex] (.atom two .gt) [out .tt, out .tt]
-- The exact output is itself a certificate.
#guard match Kernel.elim 3 quad with
  | .success ψ => Kernel.checkPrefix 3 [ex] quad [out ψ] == some ψ
  | .declined _ => false
-- `∃ x, y*x = 1` is `y ≠ 0`.
private def unitRecip : Formula := .atom [([1, 1], 1), ([0, 0], -1)] .eq
private def yNe : Formula := .atom [([1], 1)] .ne
#guard Kernel.checkElim ex 1 unitRecip (out yNe)
-- Rejected: an omitted disjunct, a strengthened (`y > 0`) or reversed (`y = 0`) comparison, a
-- constant.
#guard match quadCert with
  | [p] => (disjuncts p.output).length > 1 &&
      !Kernel.checkElim ex 3 quad (out (mkOrList (disjuncts p.output).tail))
  | _ => false
#guard !Kernel.checkElim ex 1 unitRecip (out (.atom [([1], 1)] .gt))
#guard !Kernel.checkElim ex 1 unitRecip (out (.atom [([1], 1)] .eq))
#guard !Kernel.checkElim ex 1 unitRecip (out .tt)
-- Rejected: an output of the wrong arity, even if sign-equivalent.
#guard !Kernel.checkElim ex 1 unitRecip (out (.atom [([1, 0], 1)] .ne))
-- Rejected: a certificate for a different input, or of the wrong length.
/-- info: none -/
#guard_msgs in #eval Kernel.checkPrefix 1 [ex] (.atom [([0, 2], 1), ([1, 0], 1)] .eq) [out yNe]
/-- info: none -/
#guard_msgs in #eval Kernel.checkPrefix 1 [ex] unitRecip []
/-- info: none -/
#guard_msgs in #eval Kernel.checkPrefix 1 [ex] unitRecip [out yNe, out .tt]
-- Rejected: a sign table above the replay budget, or a proposal above the
-- node or term budget; the unchanged exact output needs no table.
#guard !Kernel.checkElim ex 1 unitRecip (out (.and yNe .tt)) (maxRows := 2)
#guard Kernel.checkElim ex 1 unitRecip (out (.and yNe .tt)) (maxRows := 3)
#guard !Kernel.checkElim ex 1 unitRecip (out (.and yNe .tt)) { maxNodes := 2 }
#guard !Kernel.checkElim ex 1 unitRecip (out (.atom [([1], 1), ([0], 0)] .ne)) { maxTerms := 1 }
#guard match Kernel.elim 1 unitRecip with
  | .success ψ => Kernel.checkElim ex 1 unitRecip (out ψ) (maxRows := 0)
  | .declined _ => false
-- The producer falls back to the exact output when the table is too large.
#guard produce 1 [ex] unitRecip (maxRows := 0) ==
  (match Kernel.elim 1 unitRecip with | .success ψ => some [out ψ] | .declined _ => none)
-- The producer's simplification keeps the children's order, so an output with nothing to
-- remove is the exact output and its replay check is an equality test, with no sign table:
-- the innermost step of `0 < x₀ < ⋯ < x₁₀ < 1` has eleven distinct polynomials, whose
-- `3¹¹` rows exceed the default replay budget.
private def unitVec (k j : Nat) : List Nat := (List.range k).map fun l => if l = j then 1 else 0
private def chain11 : Formula :=
  let k := 11
  let atoms : List Formula :=
    [Kernel.Body.atom [(unitVec k 0, 1)] .gt] ++
      ((List.range (k - 1)).map fun j : Nat =>
        Kernel.Body.atom (MvPoly.Kernel.normalize [(unitVec k (j + 1), 1), (unitVec k j, -1)]) .gt) ++
      [Kernel.Body.atom (MvPoly.Kernel.normalize [(unitVec k (k - 1), -1), (List.replicate k 0, 1)]) .gt]
  atoms.foldr (fun a φ => if φ == Kernel.Body.tt then a else Kernel.Body.and a φ) Kernel.Body.tt
#guard match Kernel.elimQuant ex 10 chain11 with
  | .success χ => simplify χ == χ && Kernel.checkElim ex 10 chain11 (out (simplify χ)) (maxRows := 0)
  | .declined _ => false
-- Diagnosis of a rejection names the failing coordinate and reason.
/-- info: some (1, Hex.VirtualSubst.Reason.certificateRejected) -/
#guard_msgs in #eval Kernel.failure 1 [ex] unitRecip [out (.atom [([1], 1)] .gt)]
/-- info: some (1, Hex.VirtualSubst.Reason.replayBudget) -/
#guard_msgs in #eval Kernel.failure 1 [ex] unitRecip [out (.and yNe .tt)] (maxRows := 2)
/-- info: none -/
#guard_msgs in #eval Kernel.failure 1 [ex] unitRecip [out yNe]
/-- info: some (1, Hex.VirtualSubst.Reason.certificateRejected) -/
#guard_msgs in #eval Kernel.failure 1 [ex] unitRecip []
-- Distinct polynomials receive independent signs: `y > 0 ∨ y ≤ 0` is accepted
-- as `⊤`, but the true equivalence of `y > 0 ∨ -y > 0` with `y ≠ 0` is not seen.
#guard Kernel.checkElim ex 1 (.or (.atom [([1, 0], 1)] .gt) (.atom [([1, 0], 1)] .le)) (out .tt)
#guard !Kernel.checkElim ex 1 unitRecip
  (out (.or (.atom [([1], 1)] .gt) (.atom [([1], -1)] .gt)))

/-! # Rewrite traces -/

-- `∃ x, 2*y*x = 2` gives `y ≠ 0`, the content `2` divided out; the table cannot
-- relate `y` to `2*y`, but scaling by `2` can, and scaling by `-1` reverses the
-- comparison.
private def twoRecip : Formula := .atom [([1, 1], 2), ([0, 0], -2)] .eq
#guard Kernel.checkElim ex 1 twoRecip (out yNe)
#guard !Kernel.checkElim ex 1 twoRecip (out (.atom [([1], 2)] .ne))
#guard Kernel.checkElim ex 1 twoRecip (out (.atom [([1], 2)] .ne) [.scale [] 2 1 [([1], 2)]])
#guard Kernel.checkElim ex 1 twoRecip (out (.atom [([1], -1)] .ne) [.scale [] (-1) 1 [([1], -1)]])
-- A forged scaling identity or a zero factor is rejected.
#guard !Kernel.checkElim ex 1 twoRecip (out yNe [.scale [] 1 3 [([1], 1)]])
#guard !Kernel.checkElim ex 1 twoRecip (out .tt [.scale [] 0 0 []])
-- Reversal is checked: `y > 0` scaled by `-1` is `-y < 0`, not `-y > 0`.
#guard match Kernel.elim 1 (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq)
    (.atom [([1, 0], 2)] .gt)) with
  | .success χ => (Step.scale [] (-1) 1 [([1], -1)]).apply χ == some (.atom [([1], -1)] .lt)
  | .declined _ => false
-- Guard-local rewrite: with `a = 0` as a conjunct, `a + b > 0` becomes `b > 0`.
private def guardIn : Formula := .and (.atom [([1, 0, 0], 1)] .eq)
  (.atom [([1, 0, 0], 1), ([0, 1, 0], 1)] .gt)
private def guardOut : Formula := .and (.atom [([1, 0], 1)] .eq) (.atom [([0, 1], 1)] .gt)
#guard !Kernel.checkElim ex 2 guardIn (out guardOut)
#guard Kernel.checkElim ex 2 guardIn
  (out guardOut [.guarded [] [] [([([1, 0], 1)], [([0, 0], 1)])] [([0, 1], 1)]])
-- Rejected: a guard that is not a conjunct, a wrong identity, a guard
-- borrowed from a sibling disjunct.
#guard !Kernel.checkElim ex 2 guardIn
  (out guardOut [.guarded [] [] [([([0, 1], 1)], [([0, 0], 1)])] [([0, 1], 1)]])
#guard !Kernel.checkElim ex 2 guardIn
  (out guardOut [.guarded [] [] [([([1, 0], 1)], [([0, 0], 2)])] [([0, 1], 1)]])
/-- info: none -/
#guard_msgs in #eval (Step.guarded [] [1] [([([1], 1)], [([0], 1)])] []).apply
  (.or (.atom [([1], 1)] .eq) (.atom [([1], 1)] .gt))
-- Traces are budgeted: witnesses and intermediate formulas must fit
-- `maxTerms`, and the trace length `maxSteps`.
private def twoNe : Formula := .atom [([1], 2)] .ne
#guard Kernel.checkElim ex 1 twoRecip (out twoNe [.scale [] 2 1 [([1], 2)]]) { maxTerms := 1 }
#guard !Kernel.checkElim ex 1 twoRecip (out twoNe [.scale [] 2 1 [([1], 2)]]) { maxTerms := 0 }
#guard Kernel.checkElim ex 1 twoRecip
  (out twoNe [.scale [] 2 1 [([1], 2), ([0], 0), ([0], 0)], .fold []])
#guard !Kernel.checkElim ex 1 twoRecip
  (out twoNe [.scale [] 2 1 [([1], 2), ([0], 0), ([0], 0)], .fold []]) { maxTerms := 2 }
#guard !Kernel.checkElim ex 1 twoRecip (out twoNe [.scale [] 2 1 [([1], 2)]]) { maxSteps := 0 }
-- A proposal rejected on size is diagnosed as rejected, not as a replay limit.
/-- info: some (1, Hex.VirtualSubst.Reason.certificateRejected) -/
#guard_msgs in #eval Kernel.failure 1 [ex] unitRecip [out (.and yNe .tt)] { maxNodes := 2 } (maxRows := 2)
-- Folding normalizes and evaluates constant atoms; a bad path is rejected.
/-- info: some (Hex.RealFormula.Kernel.Body.tt) -/
#guard_msgs in #eval (Step.fold []).apply (.atom [([0], 1), ([0], -1)] .eq)
/-- info: none -/
#guard_msgs in #eval (Step.fold [1]).apply (.not (.atom [([0], 1)] .eq))
-- Replay tracks node and term counts through local edits. The terms fall from 5
-- to 3 to 2 over the two folds and the nodes stay at 4: budgets at the edge of the
-- intermediate formula and of the node count, a bad path midway, and an empty
-- trace, which checks nothing. In `r₂`, a second-step witness fits `maxTerms` but
-- its result does not once the sibling's term is counted.
private def r₀ : Formula :=
  .and (.not (.atom [([0], 1), ([0], -1)] .eq)) (.atom [([1], 1), ([1], 1), ([0], 3)] .gt)
private def rt : List Step := [.fold [0, 0], .fold [1]]
private def r₂ : Formula := .and (.atom [([1], 1)] .gt) (.atom [([1], 2)] .gt)
private def r₂t : List Step := [.fold [0], .scale [1] 1 1 [([1], 2), ([0], 0)]]
private def replays : List (Option Formula) :=
  [applyTrace {} rt r₀, applyTrace { maxTerms := 3 } rt r₀, applyTrace { maxTerms := 2 } rt r₀,
    applyTrace { maxNodes := 4 } rt r₀, applyTrace { maxNodes := 3 } rt r₀,
    applyTrace {} [.fold [0, 0], .fold [0, 1]] r₀, applyTrace { maxTerms := 0 } [] r₀,
    applyTrace { maxTerms := 3 } r₂t r₂, applyTrace { maxTerms := 2 } r₂t r₂]
private def r₁ : Formula := .and (.not .tt) (.atom [([1], 2), ([0], 3)] .gt)
private def r₃ : Formula := .and (.atom [([1], 1)] .gt) (.atom [([1], 2), ([0], 0)] .gt)
private def replaysOut : List (Option Formula) :=
  [some r₁, some r₁, none, some r₁, none, none, some r₀, some r₃, none]
#guard replays == replaysOut
example : replays = replaysOut := by decide

/-! # Refutations -/

-- `∀ x y, x² + y² ≥ 2*x*y`, refuting `x² - 2xy + y² < 0` with `(x - y)²`.
private def xMinusY : ListPoly := [([1, 0], 1), ([0, 1], -1)]
#guard Kernel.proveForall 2 (.atom sq .ge) (.leaf (.combine [(0, 1)] [] [xMinusY]))
-- The same combination cannot refute `x² - 2xy + y² ≤ 0`: no strict premise.
#guard !Kernel.proveForall 2 (.atom sq .gt) (.leaf (.combine [(0, 1)] [] [xMinusY]))
-- `∄ x, x² < y ∧ y < 0`: `(y - x²) + (-y) + x² = 0` with strict premises.
private def belowNeg : Formula := .and (.atom [([0, 2], 1), ([1, 0], -1)] .lt) (.atom [([1, 0], 1)] .lt)
#guard Kernel.checkRefute 1 belowNeg (.leaf (.combine [(0, 1), (1, 1)] [] [[([0, 1], 1)]]))
-- Rejected: a zero multiplier on the only strict premises, a wrong square.
#guard !Kernel.checkRefute 1 belowNeg (.leaf (.combine [(0, 0), (1, 0)] [] [[([0, 1], 1)]]))
#guard !Kernel.checkRefute 1 belowNeg (.leaf (.combine [(0, 1), (1, 1)] [] [[([1, 0], 1)]]))
-- Equality premises take polynomial multipliers: `x = y ∧ x*y < 0` against `x² ≥ 0`.
private def eqNeg : Formula := .and (.atom [([1, 0], 1), ([0, 1], -1)] .eq) (.atom [([1, 1], 1)] .lt)
#guard Kernel.checkRefute 1 eqNeg
  (.leaf (.combine [(1, 1)] [(0, [([0, 1], 1)])] [[([0, 1], 1)]]))
-- Clashes on one polynomial; `≥` and `≤` share the sign `0`.
#guard Kernel.checkRefute 0 (.and (.atom [([1], 1)] .gt) (.atom [([1], 1)] .lt)) (.leaf (.clash 0 1))
#guard !Kernel.checkRefute 0 (.and (.atom [([1], 1)] .ge) (.atom [([1], 1)] .le)) (.leaf (.clash 0 1))
-- A `≠` premise is not usable by the linear rule.
#guard !Kernel.checkRefute 0 (.atom [([1], 1), ([0], 1)] .ne) (.leaf (.combine [(0, 1)] [] []))
-- Every branch must close; an unfinished branch rejects.
private def split : Formula := .or (.atom [([1], 1)] .lt) (.atom [([1], 1)] .gt)
private def bothSigns : Formula := .and split (.atom [([1], 1)] .eq)
#guard Kernel.checkRefute 0 bothSigns (.branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1)))
#guard !Kernel.checkRefute 0 bothSigns (.branch 0 (.leaf (.clash 0 1)) (.leaf (.absurd 0)))
#guard !Kernel.checkRefute 0 bothSigns (.leaf (.clash 0 1))
-- Elimination steps: the producer eliminates every coordinate and closes the
-- constant branches.
/-- info: some true -/
#guard_msgs in #eval (produceRefute {} 2 (expand [nnf true belowNeg]) 100).map (Kernel.checkRefute 1 belowNeg)
/-- info: some true -/
#guard_msgs in #eval (produceRefute {} 2 (expand [nnf false (.atom sq .ge)]) 100).map
  (Kernel.proveForall 2 (.atom sq .ge))
-- A satisfiable formula has no refutation, and `elim` at arity zero rejects.
#guard (produceRefute {} 2 (expand [nnf false (.atom sq .gt)]) 100).isNone
#guard !Kernel.proveForall 0 .ff (.elim (.leaf (.absurd 0)))
-- A failing constant comparison closes a branch; a true one does not.
#guard Kernel.proveForall 0 (.atom [] .eq) (.leaf (.constant 0))
#guard !Kernel.proveForall 0 (.atom [([0], 1)] .eq) (.leaf (.constant 0))
-- `∀ x y, x = 0 → x*y³ + y² ≥ 0`: the last coordinate `y` is cubic, so the producer ranks
-- the coordinates as `Kernel.qe` does, eliminates `x` by its Gauss pivot first, and records
-- the exchange.
private def cubicImp : Formula :=
  .or (.not (.atom [([1, 0], 1)] .eq)) (.atom [([1, 3], 1), ([0, 2], 1)] .ge)
private def cubicRef : Option Refutation := produceRefute {} 2 (expand [nnf false cubicImp]) 100
/-- info: some true -/
#guard_msgs in #eval cubicRef.map (Kernel.proveForall 2 cubicImp)
/-- info: some true -/
#guard_msgs in #eval (cubicRef.map fun | .swap 0 _ => true | _ => false)
-- An exchange index out of range rejects, as does an exchange at arity zero.
#guard (cubicRef.map fun
  | .swap 0 rest => !Kernel.proveForall 2 cubicImp (.swap 2 rest)
  | _ => false) == some true
#guard !Kernel.proveForall 0 .ff (.swap 0 (.leaf (.absurd 0)))
-- The exchange needs valid conjuncts: swapping coordinates 0 and 1 of the short
-- exponent vector in `x = 0` would read it as `1 = 0`, which a constant leaf closes.
/-- info: false -/
#guard_msgs in #eval Kernel.refute {} 2 [.atom [([1], 1)] .eq] (.leaf (.constant 0))
/-- info: false -/
#guard_msgs in #eval Kernel.refute {} 2 [.atom [([1], 1)] .eq] (.swap 0 (.leaf (.constant 0)))
-- The exchange is a node of the search: the cubic refutation has four.
#guard (produceRefute {} 2 (expand [nnf false cubicImp]) 4).isSome
#guard (produceRefute {} 2 (expand [nnf false cubicImp]) 3).isNone
-- The last coordinate is tried when the ranking omits it: under `maxNodes := 1`
-- the estimate keeps only the cubic `x`, while eliminating `y` folds every test
-- point to `false`.
#guard (produceRefute { maxNodes := 1 } 2
  [.atom [([3, 0], 1)] .gt, .atom [([0, 1], 1)] .gt, .atom [([0, 1], 1)] .lt] 100).isSome
-- Malformed input is rejected before any rule applies.
#guard !Kernel.checkRefute 0 (.and .ff (.atom [([1, 1], 1)] .gt)) (.leaf (.absurd 0))
#guard Kernel.checkRefute 0 (.and .ff (.atom [([1], 1)] .gt)) (.leaf (.absurd 0))
-- The Positivstellensatz leaf: `∄ x y, x > 0 ∧ y > 0 ∧ x*y < 0`, by the product of the first
-- two conjuncts plus the third.
private def posProduct : Formula :=
  .and (.atom [([1, 0], 1)] .gt) (.and (.atom [([0, 1], 1)] .gt) (.atom [([1, 1], 1)] .lt))
#guard Kernel.checkRefute 1 posProduct (.leaf (.psatz [⟨[0, 1], [], 1⟩, ⟨[2], [], 1⟩] []))
-- Rejected: a product with only one factor, and a zero weight on the only strict products.
#guard !Kernel.checkRefute 1 posProduct (.leaf (.psatz [⟨[0], [], 1⟩, ⟨[2], [], 1⟩] []))
#guard !Kernel.checkRefute 1 posProduct (.leaf (.psatz [⟨[0, 1], [], 0⟩, ⟨[2], [], 0⟩] []))
-- A `≠` factor counts as its strictly positive square: `x ≠ 0 ∧ x² ≤ 0`.
private def neSquare : Formula := .and (.atom [([1], 1)] .ne) (.atom [([2], 1)] .le)
#guard Kernel.checkRefute 0 neSquare (.leaf (.psatz [⟨[0], [], 1⟩, ⟨[1], [], 1⟩] []))
-- A square is nonnegative but not strict: `2xy - x² - y² > 0` plus `(x - y)²` is `0`.
private def amGmNeg : Formula := .atom [([2, 0], -1), ([1, 1], 2), ([0, 2], -1)] .gt
#guard Kernel.checkRefute 1 amGmNeg
  (.leaf (.psatz [⟨[0], [], 1⟩, ⟨[], [[([1, 0], 1), ([0, 1], -1)]], 1⟩] []))
-- `≠` splits into its two strict cases: `x ≠ 0 ∧ x = 0`.
#guard Kernel.checkRefute 0 (.and (.atom [([1], 1)] .ne) (.atom [([1], 1)] .eq))
  (.branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1)))
-- `≥` splits into its strict and equality cases: `x ≥ 0 ∧ x + 1 ≤ 0`.
#guard Kernel.checkRefute 0 (.and (.atom [([1], 1)] .ge) (.atom [([1], 1), ([0], 1)] .le))
  (.branch 0 (.leaf (.psatz [⟨[0], [], 1⟩, ⟨[1], [], 1⟩] []))
    (.leaf (.psatz [⟨[1], [], 1⟩] [(0, [([0], 1)])])))
-- The producer finds these certificates, and none for a satisfiable conjunction.
#guard (Psatz.produce 2 (expand [nnf true posProduct])).toOption.map
  (Kernel.checkRefute 1 posProduct) == some true
#guard (Psatz.produce 2 (expand [nnf true amGmNeg])).toOption.map (Kernel.checkRefute 1 amGmNeg)
  == some true
#guard (Psatz.produce 2 (expand [nnf true (.atom [([1, 1], 1)] .lt)])).toOption.isNone
-- Equality multiples are counted, not enumerated: `(n + d choose d)`, capped.
#guard Psatz.monomialCount 3 4 1000 == (Psatz.monomials 3 4).length
/-- info: 3001 -/
#guard_msgs in #eval Psatz.monomialCount 200 4 3000
-- The search's helpers agree with their direct definitions, which are restated here.
namespace PsatzRef
open Psatz
private def support (p : ListPoly) : List Nat :=
  p.foldl (fun acc t => (t.1.zipIdx.filterMap fun (e, i) => if e = 0 then none else some i)
    |>.foldl (fun a i => if a.contains i then a else a ++ [i]) acc) []
private def monomials (n d : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | n + 1 => (List.range (d + 1)).flatMap fun e =>
      (monomials n (d - e)).map fun m => e :: m
private def monomialCount (n d cap : Nat) : Nat := Id.run do
  let mut c := 1
  for i in [1:d + 1] do
    c := c * (n + i) / i
    if cap < c then return cap + 1
  return c
private def splitNe (cs : List Formula) : Option Nat :=
  let splits := cs.zipIdx.filterMap fun
    | (.atom p .ne, i) => if 2 ≤ degree p then some i else none
    | _ => none
  if splits.length ≤ 3 then splits.head? else none
private def products (items : Array Item) (k D cap : Nat) :
    Option (Array (List Nat × ListPoly × Bool)) := Id.run do
  let mut out : Array (List Nat × ListPoly × Bool) := #[]
  let mut frontier : Array (List Nat × Nat × ListPoly × Nat × Bool) := #[]
  for h : i in [0:items.size] do
    let it := items[i]
    if it.deg ≤ D then
      frontier := frontier.push ([i], i, it.poly, it.deg, it.strict)
  for round in [0:k] do
    let mut next := #[]
    for (is, last, p, d, st) in frontier do
      out := out.push (is.reverse, p, st)
      if round + 1 < k then
        for h : j in [last:items.size] do
          let it := items[j]
          if d + it.deg ≤ D then
            if cap ≤ out.size + next.size then return none
            next := next.push (j :: is, j, ListPoly.mul p it.poly, d + it.deg, st && it.strict)
    if cap < out.size then return none
    frontier := next
  return some out
private def solveExact {M : Type → Type} [Monad M] (tick : M Unit) (m : Nat)
    (cols : Array (List (Nat × Int))) (b : Array Int) (S : Array Nat) (work : Nat) :
    M (Option (Array Rat) × Nat) := do
  let mut touched : Array Nat := #[]
  for i in [0:m] do
    if b[i]! != 0 then touched := touched.push i
  for j in S do
    for (i, _) in cols[j]! do
      unless touched.contains i do touched := touched.push i
  let k := S.size
  -- one row update, or the allocation of one row
  let rowCost := Scalar.entryCost Rat * (k + 1)
  let alloc := rowCost * touched.size
  if work < alloc then return (none, 0)
  let mut work := work - alloc
  let mut rows : Array (Array Rat) := touched.map fun i =>
    (S.map fun j => match (cols[j]!.find? (·.1 == i)) with
      | some (_, v) => (v : Rat)
      | none => 0).push (b[i]! : Rat)
  let mut pivots : Array (Nat × Nat) := #[]
  let mut r := 0
  for c in [0:k] do
    match (List.range rows.size).find? fun i => r ≤ i && rows[i]![c]! != 0 with
    | none => pure ()
    | some p =>
      tick
      if work < rowCost then return (none, 0)
      work := work - rowCost
      let tmp := rows[p]!
      rows := rows.set! p rows[r]!
      let pr := tmp.map (· / tmp[c]!)
      rows := rows.set! r pr
      for i in [0:rows.size] do
        if i != r then
          let f := rows[i]![c]!
          if f != 0 then
            if work < rowCost then return (none, 0)
            work := work - rowCost
            rows := rows.set! i ((rows[i]!.zip pr).map fun (a, b) => a - f * b)
      pivots := pivots.push (r, c)
      r := r + 1
  for i in [r:rows.size] do
    if rows[i]![k]! != 0 then return (none, work)
  let mut y := Array.replicate k (0 : Rat)
  for (i, c) in pivots do
    y := y.set! c rows[i]![k]!
  return (some y, work)

end PsatzRef
private def psPolys : List ListPoly :=
  [[([2, 1, 0], 1), ([0, 0, 3], -2)], [([1, 0, 0], 1)], [], [([0, 0, 0], 5)],
    [([0, 2, 0], 1), ([0, 1, 1], -1), ([0, 0, 1], 1)], [([3, 0, 1], 1), ([1, 1, 0], 1)]]
#guard psPolys.all fun p => Psatz.support p == PsatzRef.support p
#guard (List.range 5).all fun n => (List.range 5).all fun d =>
  Psatz.monomials n d == PsatzRef.monomials n d
#guard [(0, 0), (0, 7), (1, 30), (5, 1), (3, 4), (4, 3), (12, 9), (200, 4)].all fun (n, d) =>
  [0, 1, 10, 500, 3000, 100000].all fun cap =>
    Psatz.monomialCount n d cap == PsatzRef.monomialCount n d cap
private def neq (d : Nat) : Formula := .atom [([d, 0], 1), ([0, 1], 1)] .ne
#guard [[], [neq 1], [neq 2], [neq 1, neq 2, .tt, neq 2], [neq 2, neq 2, neq 2],
    [neq 2, neq 2, neq 2, neq 2], [.tt, neq 2, neq 2, neq 2, neq 2, neq 1]].all fun cs =>
  Psatz.splitNe cs == PsatzRef.splitNe cs
-- Items of mixed degree, so that most extensions do not fit.
private def psItems (degs : List Nat) : Array Psatz.Item :=
  (degs.zipIdx.map fun (d, i) =>
    ({ poly := [([d, i], 1)], deg := d + i, strict := i % 2 == 0, source := .inl i } :
      Psatz.Item)).toArray
#guard [[0, 3, 1, 4, 0, 2], [5, 5, 0, 1], [], [1, 1, 1, 1, 1, 1, 1], [0, 0, 0],
    (List.range 40).map (· % 5), (List.range 45).map fun i => if i % 7 = 0 then 1 else 3].all
  fun degs =>
  [(1, 4), (2, 4), (3, 6), (4, 9), (3, 0)].all fun (k, D) => [3, 10, 1000].all fun cap =>
    let a := Psatz.products (psItems degs) k D cap
    let b := PsatzRef.products (psItems degs) k D cap
    a.map (·.map fun (is, p, st) => (is, p, st)) == b.map (·.map fun (is, p, st) => (is, p, st))
private def psCols : Array (List (Nat × Int)) :=
  #[[(0, 1), (2, -1)], [(1, 2)], [(0, 1), (3, 1)], [(2, 4), (1, -1), (3, 2)], [(4, 1)]]
-- Also a column whose first entry for a row is zero, and a row index past `m`. The reference
-- debits its work as the search does under its work bound: per row allocated, and per row of each
-- pivot. The work units charged match its debits, and the capped search ends exactly when the
-- reference runs out.
private def psCols' : Array (List (Nat × Int)) :=
  psCols ++ #[[(1, 0), (1, 3), (0, 2)], [(6, 1), (0, 1)]]
#guard [#[0, 1, 2], #[3, 1], #[0, 1, 2, 3], #[4], #[], #[2, 0], #[5], #[5, 0], #[6], #[6, 5, 1]].all
  fun S => [#[1, 0, 0, 0, 0, 0, 0], #[0, 2, 0, -1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 1]].all fun b =>
    let big := 1000000000
    let (y, left) := Id.run (PsatzRef.solveExact (pure ()) 5 psCols' b S big)
    let (y', spent) :=
      Id.run ((Psatz.solveExact (M := StateM Nat) (fun u => modify (· + u)) 5 psCols' b S).run 0)
    y' == y && spent == big - left && (List.range (spent + 2)).all fun w => 0 < w →
      (Id.run ((Psatz.solveExact (Psatz.capped (pure ())) 5 psCols' b S).run w).run).toBool ==
        decide (spent ≤ w)
-- A row past `m` touched before a row below it.
#guard Id.run (Psatz.solveExact (fun _ => pure ()) 1 #[[(1, 1), (0, 1), (0, 1)]] #[0, 0] #[0]) ==
  (Id.run (PsatzRef.solveExact (pure ()) 1 #[[(1, 1), (0, 1), (0, 1)]] #[0, 0] #[0] 256)).1
-- The minimum tree's answers, padding leaves and an empty tree included.
/-- info: 3 -/
#guard_msgs in #eval (Psatz.MinTree.build #[1, 2, 3]).next 3 4
/-- info: 0 -/
#guard_msgs in #eval (Psatz.MinTree.build #[]).next 0 1
#guard [#[], #[5], #[1, 2, 3], #[4, 0, 7, 2, 2, 9]].all fun ds =>
  let t := Psatz.MinTree.build ds
  (List.range (ds.size + 3)).all fun pos => (List.range 11).all fun bound =>
    t.next pos bound ==
      (((List.range ds.size).filter fun j => pos ≤ j && ds[j]! ≤ bound).head?.getD ds.size)
-- A square family above the column cap is not built: four variables give 6
-- differences and 12 centered differences.
/-- info: some 18 -/
#guard_msgs in #eval (Psatz.squareFamily 4 [0, 1, 2, 3] {} 2).map List.length
/-- info: none -/
#guard_msgs in #eval Psatz.squareFamily 4 [0, 1, 2, 3] { maxColumns := 17 } 2
#guard Psatz.squareFamily 4 [0, 1, 2, 3] { maxColumns := 18 } 2 |>.isSome
-- A capped charge spends its units, and ends the search at a step of more units than are left
-- or once none are.
/-- The units left after a capped charge of `units` from `work`, or `none` if it ends the search. -/
private def cappedLeft (units work : Nat) : Option Nat :=
  match Id.run ((Psatz.capped (pure ()) units).run work).run with
  | .ok (_, w) => some w
  | .error _ => none
#guard [cappedLeft 5 5, cappedLeft 5 4, cappedLeft 0 0, cappedLeft 0 1] == [some 0, none, none, some 1]
-- The producer's work is shared between split cases. The last disjunction does not close both
-- of its cases at once (its left case needs another split), so it is split after the others.
private def splits (k : Nat) : Formula :=
  (List.replicate k (Kernel.Body.or .tt .tt)).foldr .and (.or (.or .ff .ff) .ff)
#guard (produceRefute {} 0 (expand [nnf true (splits 3)]) 100).isSome
#guard (produceRefute {} 0 (expand [nnf true (splits 12)]) 100).isNone
-- `refuteSentence` needs a universal prefix.
#guard !Kernel.refuteSentence [ex] (.atom [([2], 1)] .ge) (.elim (.leaf (.absurd 0)))
-- Accepted: `∀ x y, x² + y² ≥ 2xy` by `(x - y)²` and by the produced refutation, and the empty
-- prefix over `1 > 0`, whose negation `1 ≤ 0` is a failing constant. Rejected: a prefix
-- shorter than the matrix's arity.
#guard Kernel.refuteSentence [all, all] (.atom sq .ge) (.leaf (.combine [(0, 1)] [] [xMinusY]))
/-- info: some true -/
#guard_msgs in #eval (produceRefute {} 2 (expand [nnf false (.atom sq .ge)]) 100).map
  (Kernel.refuteSentence [all, all] (.atom sq .ge))
#guard Kernel.refuteSentence [] (.atom [([], 1)] .gt) (.leaf (.constant 0))
#guard !Kernel.refuteSentence [all] (.atom sq .ge) (.leaf (.combine [(0, 1)] [] [xMinusY]))

/-! # Public wrappers -/

private def xq : QF 1 := .atom ⟨MvPoly.X 0 * MvPoly.X 0 - MvPoly.C 2, .lt⟩
#guard match elim xq with | .success ψ => ψ.evalRat Fin.elim0 | .declined _ => false
-- `∃ x, false` is false; a cubic is declined with its degree, and five test points exceed a
-- step budget of two.
#guard match elim (.ff : QF 1) with | .success ψ => !ψ.evalRat Fin.elim0 | .declined _ => false
#guard match elim (.atom ⟨MvPoly.X 0 ^ 3 - MvPoly.C 2, .eq⟩ : QF 1) with
  | .declined (.degreeExceeded 0 3 2) => true
  | _ => false
#guard match elim xq { maxSteps := 2 } with | .declined .stepBudget => true | _ => false
#guard match qe (.quant .forallReal (.matrix xq)) {} with
  | .success ψ => !ψ.evalRat Fin.elim0
  | .residual .. => false
private def cube : Prenex 0 :=
  .quant .forallReal (.quant .existsReal (.matrix (.atom ⟨MvPoly.X 1 ^ 3 - MvPoly.X 0, .eq⟩)))
-- The public `∀` wrapper checks the size of its negated output: `∀ x, false` is
-- `¬ true`, two nodes.
#guard match elimQuant .forallReal (.ff : QF 1) { maxNodes := 1 } with
  | .declined .nodeBudget => true
  | _ => false
#guard match elimQuant .forallReal (.ff : QF 1) { maxNodes := 2 } with
  | .success ψ => !ψ.evalRat Fin.elim0
  | _ => false
-- Typical eliminations: `∃ x, y*x = 1` is exactly `y ≠ 0` (the linear root's guard), so
-- `∀ x, y*x ≠ 1` is `¬(y ≠ 0)`, the wrapper negating the elimination of `∃ x, ¬(y*x ≠ 1)`;
-- `∃ x, x² < 2` is true, and `∀ x, x² + b*x + 1 > 0` is `b² < 4`.
private def recipQF (c : Cmp) : QF 2 := .atom ⟨MvPoly.X 0 * MvPoly.X 1 - MvPoly.C 1, c⟩
#guard match elimQuant .existsReal (recipQF .eq) with
  | .success ψ => ψ.kernelBody == .atom [([1], 1)] .ne
  | _ => false
#guard match elimQuant .forallReal (recipQF .ne) with
  | .success ψ => ψ.kernelBody == .not (.atom [([1], 1)] .ne)
  | _ => false
#guard match elimQuant .existsReal xq with | .success ψ => ψ.evalRat Fin.elim0 | _ => false
#guard match elimQuant .forallReal
    (.atom ⟨MvPoly.X 1 * MvPoly.X 1 + MvPoly.X 0 * MvPoly.X 1 + MvPoly.C 1, .gt⟩ : QF 2) with
  | .success ψ => [(-3 : Rat), -2, 0, 1, 2, 5 / 2].all fun b =>
      ψ.evalRat (fun _ => b) == decide (b * b < 4)
  | _ => false
-- `kernelParts` returns the prefix outermost first and the matrix in canonical kernel lists,
-- terms in decreasing exponent order, connectives kept as written.
#guard kernelParts cube == ([all, ex], .atom [([1, 0], -1), ([0, 3], 1)] .eq)
/-- info: ([], Hex.RealFormula.Kernel.Body.atom [([2], 1), ([0], -2)] (Hex.RealFormula.Cmp.lt)) -/
#guard_msgs in #eval kernelParts (.matrix xq : Prenex 1)
#guard kernelParts (.quant .existsReal (.matrix (.and xq (.not .ff))) : Prenex 0) ==
  ([ex], .and (.atom [([2], 1), ([0], -2)] .lt) (.not .ff))
#guard match qe cube {} with
  | .residual p (.degreeExceeded 1 3 2) => p == cube
  | _ => false

-- The compiled `Formula.dedup` of the certificate simplifier keeps last occurrences in
-- order, as the quadratic keep-last deduplication does.
private def dedupRef [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => let r := dedupRef as; if a ∈ r then r else a :: r
private def a₀ : Formula := .atom [([1], 1)] .gt
private def a₁ : Formula := .atom [([1], 1)] .lt
private def a₂ : Formula := .and a₀ (.not a₁)
#guard Formula.dedup [a₀, a₁, a₀, a₂, .tt, a₁, a₂, .ff, .tt] ==
  dedupRef [a₀, a₁, a₀, a₂, .tt, a₁, a₂, .ff, .tt]
#guard Formula.dedup [a₂, a₁, a₀] == [a₂, a₁, a₀]
/-- info: [] -/
#guard_msgs in #eval Formula.dedup ([] : List Formula)
-- The certificate simplifier `simplify`: a repeated disjunct, constants folded through `¬`,
-- and a conjunct repeated once its disjunction is simplified.
#guard [simplify (.or a₀ (.or a₀ a₀)), simplify (.not (.or .ff .ff)),
    simplify (.and (.or a₁ a₁) (.and a₁ .tt))] == [a₀, .tt, a₁]
-- `Simplify.join`: the empty conjunction and disjunction, one operand, a folded `⊤` and a
-- right-nested chain, and an absorbing `⊤`.
private def joinOut : List Formula := [.tt, .ff, a₀, .and a₀ a₁, .or a₀ (.or a₁ a₂), .tt]
private def joinRun : List Formula :=
  [Simplify.join true [], Simplify.join false [], Simplify.join false [a₀],
    Simplify.join true [a₀, .tt, a₁], Simplify.join false [a₀, a₁, a₂], Simplify.join false [a₀, .tt]]
#guard joinRun == joinOut
example : joinRun = joinOut := by decide

-- Each function with a proved compiled twin, run compiled (`#guard`) and reduced by the
-- kernel (`decide`) on the same input: both paths give the same value. Each expected value
-- shared by the two paths is bound once, as a `private def` both reference.
private def p₀ : ListPoly := [([1], 1)]
private def p₁ : ListPoly := [([2], 1)]
private def p₂ : ListPoly := [([0, 1], 3)]
private def dedupOut : List ListPoly := [p₁, p₂, p₀]
private def dedupRun : List ListPoly := dedup [p₀, p₁, p₀, p₂, p₁, p₁, p₂, p₀]
#guard dedupRun == dedupOut
example : dedupRun = dedupOut := by decide
#guard dedup [p₀, p₀] == [p₀]
#guard dedup [p₀, p₁] == [p₀, p₁]
-- Ascending degree, then descending source binder; equal ranks keep coordinate order.
private def orderOut₀ : List Nat := [4, 3, 2]
private def orderRun₀ : List Nat := Order.orderBy 2 2 [5, 5, 3] [] (10 - ·)
#guard orderRun₀ == orderOut₀
example : orderRun₀ = orderOut₀ := by decide
/-- info: [3, 4, 2] -/
#guard_msgs in #eval Order.orderBy 2 2 [1, 3, 2] [] (fun _ => 0)
private def orderOut₁ : List Nat := [2, 3, 4]
private def orderRun₁ : List Nat := Order.orderBy 2 2 [7, 7, 7] [] (fun _ => 0)
#guard orderRun₁ == orderOut₁
-- Past the end of `slots` each coordinate ranks by itself.
private def orderOut₂ : List Nat := [4, 3, 2]
private def orderRun₂ : List Nat := Order.orderBy 2 2 [0] [] (fun _ => 0)
#guard orderRun₂ == orderOut₂
example : orderRun₂ = orderOut₂ := by decide
example : orderRun₁ = orderOut₁ := by decide
-- `cmp` order: `p₂ < p₀ < p₁`.
private def distinctOut : List ListPoly := [p₂, p₀, p₁]
private def distinctRun : List ListPoly := ListPoly.distinct [p₁, p₀, p₂, p₀, p₁, p₂]
#guard distinctRun == distinctOut
example : distinctRun = distinctOut := by decide
#guard ListPoly.distinct [p₂, p₀, p₁] == [p₂, p₀, p₁]
-- Literals over one polynomial merge at its first position; repeated children drop.
private def b₀ : Formula := .not (.atom p₂ .eq)
private def combineOut₀ : Formula := .and (.atom p₀ .gt) (.and (.atom p₁ .lt) b₀)
private def combineRun₀ : Formula :=
  Simplify.combine true
    [.atom p₀ .ge, .atom p₁ .lt, b₀, .atom p₀ .ne, .atom p₁ .le, b₀]
#guard combineRun₀ == combineOut₀
example : combineRun₀ = combineOut₀ := by decide
private def combineOut₁ : Formula := .or (.atom p₁ .gt) (.or (.atom p₂ .ne) (.atom p₀ .eq))
private def combineRun₁ : Formula :=
  Simplify.combine false [.atom p₁ .gt, .atom p₂ .lt, .atom p₀ .eq, .atom p₂ .gt]
#guard combineRun₁ == combineOut₁
example : combineRun₁ = combineOut₁ := by decide
/-- info: Hex.RealFormula.Kernel.Body.tt -/
#guard_msgs in #eval Simplify.combine false [.atom p₀ .lt, .atom p₀ .ge]
-- Above the short-input cutoffs (48 entries, 32 children), on the balanced trees.
private def mono (i : Nat) : ListPoly := [([i + 1], 1)]
private def distinctOut₃₀ : List ListPoly := (List.range 30).map mono
private def distinctRun₃₀ : List ListPoly :=
  ListPoly.distinct ((List.range 30).reverse.flatMap fun i => [mono i, mono i])
#guard distinctRun₃₀ == distinctOut₃₀
example : distinctRun₃₀ = distinctOut₃₀ := by decide
private def longChain : List Formula :=
  ((List.range 20).reverse.map fun i => .atom (mono i) .ge) ++
    ((List.range 20).reverse.map fun i => .atom (mono i) .ne)
private def longChainOut : Formula :=
  Simplify.join true ((List.range 20).reverse.map fun i => .atom (mono i) .gt)
private def longChainRun : Formula := Simplify.combine true longChain
#guard longChainRun == longChainOut
example : longChainRun = longChainOut := by decide
-- Hash-equal keys of deep formulas are compared at bounded native stack (`Formula.eqv`). `Iₖ`
-- is the left-associated chain of `k` biconditionals with the atoms `x > i` (`i < k`), seeded
-- with `x > 0`. Compiled, simplifying
-- `Iₖ ∧ Iₖ` with the two copies built separately overflowed an 8 MB native stack at
-- `k = 3·10⁵` (not at `k = 10⁵`) and the default executable stack at `k = 3·10⁷` (not at
-- `2·10⁷`) while keys were compared by the derived `BEq`. The elaborator runs this guard on
-- a larger stack, so here it checks the results at `k = 3·10⁵`.
private def deepIff (k : Nat) (b : Int) : Formula :=
  (List.range k).foldl (fun φ (i : Nat) => .iff φ (.atom [([1], 1), ([0], -(Int.ofNat i))] .gt))
    (.atom [([1], 1), ([0], b)] .gt)
#guard Formula.eqv (deepIff 300000 0) (deepIff 300000 0) &&
  !Formula.eqv (deepIff 300000 0) (deepIff 300000 1)
-- On small formulas `Formula.eqv` is equality: the same tree, then a different comparison,
-- connective, coefficient and arity of an exponent vector.
private def eqvSmall : Formula :=
  .and (.atom [([1], 1), ([0], -2)] .gt) (.not (.atom [([2], 1)] .eq))
/-- info: true -/
#guard_msgs in #eval Formula.eqv eqvSmall
  (.and (.atom [([1], 1), ([0], -2)] .gt) (.not (.atom [([2], 1)] .eq)))
/-- info: false -/
#guard_msgs in #eval Formula.eqv eqvSmall
  (.and (.atom [([1], 1), ([0], -2)] .ge) (.not (.atom [([2], 1)] .eq)))
/-- info: false -/
#guard_msgs in #eval Formula.eqv eqvSmall
  (.or (.atom [([1], 1), ([0], -2)] .gt) (.not (.atom [([2], 1)] .eq)))
/-- info: false -/
#guard_msgs in #eval Formula.eqv eqvSmall
  (.and (.atom [([1], 1), ([0], -3)] .gt) (.not (.atom [([2], 1)] .eq)))
/-- info: false -/
#guard_msgs in #eval Formula.eqv eqvSmall
  (.and (.atom [([1, 0], 1), ([0, 0], -2)] .gt) (.not (.atom [([2, 0], 1)] .eq)))
-- With `b = 0` the seed and the first atom are both `x > 0`: that biconditional of operands
-- sharing a polynomial simplifies to `⊤`, its smallest expansion, and folds the next one to
-- the atom `x - 1 > 0`; the remaining `k - 2` biconditionals keep one node over two distinct
-- atoms, `1 + 2 (k - 2)` nodes, and the repeated conjunct is removed: `2 · 300000 - 3`.
#guard Formula.nodeCount (Formula.simplify (.and (deepIff 300000 0) (deepIff 300000 0))) ==
  2 * 300000 - 3
-- The same for repeated deep children of a chain, on both sides of the 32-child cutoff of
-- `combine`.
private def deepAlt (k : Nat) : Formula :=
  (List.range k).foldl (fun φ (i : Nat) =>
    let a : Formula := .atom [([1], 1), ([0], -(Int.ofNat i))] .gt
    if i % 2 = 0 then .or φ a else .and φ a) (.atom [([1], 1)] .gt)
/-- info: 600001 -/
#guard_msgs in #eval Formula.nodeCount (Simplify.combine true [deepAlt 300000, deepAlt 300000])
#guard Formula.nodeCount (Simplify.combine true
    ((List.range 33).map (fun i => .atom [([1], 1), ([0], -(Int.ofNat i) - 1000000)] .gt) ++
      [deepAlt 300000, deepAlt 300000])) == 600067
private def sₐ : SignSet := ⟨true, false, false⟩
private def byPositionOut : List (Nat × ListPoly × SignSet) :=
  [(0, p₀, sₐ), (1, p₁, sₐ), (2, p₀, sₐ), (2, p₂, sₐ)]
private def byPositionRun : List (Nat × ListPoly × SignSet) :=
  Simplify.byPosition [(2, p₀, sₐ), (1, p₁, sₐ), (2, p₂, sₐ), (0, p₀, sₐ)]
#guard byPositionRun == byPositionOut
example : byPositionRun = byPositionOut := by decide
private def disjunctsOut : List Formula := [a₀, a₁, a₂, .and a₀ a₁]
private def disjunctsRun : List Formula := disjuncts (.or (.or a₀ (.or a₁ a₂)) (.and a₀ a₁))
#guard disjunctsRun == disjunctsOut
example : disjunctsRun = disjunctsOut := by decide
private def conjunctsOut : List Formula := [a₀, a₁, a₀, .not a₁, .or a₀ a₁]
private def conjunctsRun : List Formula := conjuncts (.and (.and a₀ (.and a₁ a₂)) (.or a₀ a₁))
#guard conjunctsRun == conjunctsOut
example : conjunctsRun = conjunctsOut := by decide
-- A formula that is not a disjunction is its sole disjunct, a disjunction under `∧`
-- included; likewise for conjuncts, a conjunction under `¬` included.
private def soleOr : Formula := .and (.or a₀ a₁) a₀
private def soleAnd : Formula := .not (.and a₀ a₁)
private def soleOut : List (List Formula) := [[.ff], [soleOr], [.tt], [soleAnd]]
private def soleRun : List (List Formula) :=
  [disjuncts .ff, disjuncts soleOr, conjuncts .tt, conjuncts soleAnd]
#guard soleRun == soleOut
example : soleRun = soleOut := by decide
-- `nnf`: a negated conjunction, a double negation, a negated constant, and a negated
-- biconditional, which negates its left operand.
private def nnfOut : List Formula :=
  [.or (.atom p₀ .le) (.atom p₁ .gt), a₀, .ff, .iff (.atom p₀ .le) (.atom p₀ .ge)]
private def nnfRun : List Formula :=
  [nnf false (.and a₀ (.atom p₁ .le)), nnf true (.not (.not a₀)), nnf false .tt,
    nnf true (.not (.iff a₀ (.not a₁)))]
#guard nnfRun == nnfOut
example : nnfRun = nnfOut := by decide
-- Simplification passes a chain exposed below a unit up unmaterialized: growing at the
-- back and at the front, two such chains merged, a merge absorbing to `⊤`, literals of one
-- polynomial merged across chains, and a chain under the opposite connective and under `¬`.
private def lit (i : Nat) (c : Cmp := .gt) : Formula := .atom (mono i) c
private def growing (k : Nat) : Formula :=
  (List.range k).foldl (fun c i => .or (.and c .tt) (lit (i + 1))) (lit 0)
private def growingLeft (k : Nat) : Formula :=
  (List.range k).foldl (fun c i => .or (lit (i + 1)) (.and c .tt)) (lit 0)
private def pend (φ ψ : Formula) : Formula := .and (.or φ ψ) .tt
private def growingOut₁₂ : Formula := Simplify.join false ((List.range 13).map (lit ·))
private def growingRun₁₂ : Formula := Formula.simplify (growing 12)
#guard growingRun₁₂ == growingOut₁₂
example : growingRun₁₂ = growingOut₁₂ := by decide
private def growingLeftOut₁₂ : Formula := Simplify.join false ((List.range 13).reverse.map (lit ·))
private def growingLeftRun₁₂ : Formula := Formula.simplify (growingLeft 12)
#guard growingLeftRun₁₂ == growingLeftOut₁₂
example : growingLeftRun₁₂ = growingLeftOut₁₂ := by decide
private def pendOut₀ : Formula := .or (lit 0) (.or (lit 1) (.or (lit 2) (lit 3)))
private def pendRun₀ : Formula :=
  Formula.simplify (.or (pend (lit 0) (lit 1)) (pend (lit 2) (lit 3)))
#guard pendRun₀ == pendOut₀
example : pendRun₀ = pendOut₀ := by decide
private def pendOut₁ : Formula := .tt
private def pendRun₁ : Formula := Formula.simplify (.or (pend (lit 0) (lit 1)) (lit 0 .le))
#guard pendRun₁ == pendOut₁
example : pendRun₁ = pendOut₁ := by decide
private def pendOut₂ : Formula := .or (lit 0 .ge) (.or (lit 1) (lit 2))
private def pendRun₂ : Formula :=
  Formula.simplify (.or (pend (lit 0) (lit 1)) (pend (lit 0 .eq) (lit 2)))
#guard pendRun₂ == pendOut₂
example : pendRun₂ = pendOut₂ := by decide
private def pendOut₃ : Formula := .and (lit 3) (.or (lit 0) (.or (lit 1) (lit 2)))
private def pendRun₃ : Formula :=
  Formula.simplify (.and (.or (pend (lit 0) (lit 1)) (lit 2)) (lit 3))
#guard pendRun₃ == pendOut₃
example : pendRun₃ = pendOut₃ := by decide
private def pendOut₄ : Formula := .and (lit 0 .le) (.and (lit 1 .le) (lit 2 .le))
private def pendRun₄ : Formula := Formula.simplify (.not (.or (pend (lit 0) (lit 1)) (lit 2)))
#guard pendRun₄ == pendOut₄
example : pendRun₄ = pendOut₄ := by decide
-- Merging into a larger pending chain from the front, with a shared polynomial; chains of
-- alternating connectives, each materialized once under its parent; a repeated child.
private def pendOut₅ : Formula := .or (lit 0) (.or (lit 1 .ge) (.or (lit 2) (lit 3)))
private def pendRun₅ : Formula :=
  Formula.simplify (.or (pend (lit 0) (lit 1)) (.and (.or (lit 1 .eq) (.or (lit 2) (lit 3))) .tt))
#guard pendRun₅ == pendOut₅
example : pendRun₅ = pendOut₅ := by decide
private def pendOut₆ : Formula := .or (lit 3) (.or (lit 1) (.or (lit 0) (lit 2)))
private def pendRun₆ : Formula :=
  Formula.simplify (.or (pend (lit 3) (lit 1)) (.and (.or (lit 0) (.or (lit 1) (lit 2))) .tt))
#guard pendRun₆ == pendOut₆
example : pendRun₆ = pendOut₆ := by decide
private def alternating (k : Nat) : Formula :=
  (List.range k).foldl (fun c i => if i % 2 = 0 then .and c (lit (i + 1)) else .or c (lit (i + 1)))
    (lit 0)
private def alternatingOut : Nat → Formula
  | 0 => lit 0
  | 1 => .and (lit 0) (lit 1)
  | k + 1 => if k % 2 = 0 then .and (lit (k + 1)) (alternatingOut k)
    else .or (lit (k + 1)) (alternatingOut k)
private def alternatingOut₁₂ : Formula := alternatingOut 12
private def alternatingRun₁₂ : Formula := Formula.simplify (alternating 12)
#guard alternatingRun₁₂ == alternatingOut₁₂
example : alternatingRun₁₂ = alternatingOut₁₂ := by decide
private def repeatedPairOut : Formula := .or (.and (lit 0) (lit 1)) (.and (lit 1) (lit 0))
private def repeatedPairRun : Formula :=
  Formula.simplify (.or (.and (lit 0) (lit 1)) (.or (.and (lit 1) (lit 0)) (.and (lit 0) (lit 1))))
#guard repeatedPairRun == repeatedPairOut
example : repeatedPairRun = repeatedPairOut := by decide
-- The same families above `Simplify.small` nodes, where chains are collected as states;
-- a pending chain with a repeated written-out child, checked against `goShort`.
-- These use `decide +kernel`, as the tactic path does: elaboration-time evaluation of
-- `Formula.simplify` needs recursion depth linear in the formula size, the kernel does not.
private def growingOut₂₀ : Formula := Simplify.join false ((List.range 21).map (lit ·))
private def growingRun₂₀ : Formula := Formula.simplify (growing 20)
#guard growingRun₂₀ == growingOut₂₀
example : growingRun₂₀ = growingOut₂₀ := by decide +kernel
private def growingLeftOut₂₀ : Formula := Simplify.join false ((List.range 21).reverse.map (lit ·))
private def growingLeftRun₂₀ : Formula := Formula.simplify (growingLeft 20)
#guard growingLeftRun₂₀ == growingLeftOut₂₀
example : growingLeftRun₂₀ = growingLeftOut₂₀ := by decide +kernel
private def alternatingOut₄₀ : Formula := alternatingOut 40
private def alternatingRun₄₀ : Formula := Formula.simplify (alternating 40)
#guard alternatingRun₄₀ == alternatingOut₄₀
example : alternatingRun₄₀ = alternatingOut₄₀ := by decide +kernel
private def repeated : Formula :=
  .or (pend (alternating 33) (lit 50)) (.or (alternating 33) (.or (growing 8) (lit 50 .eq)))
private def repeatedOut : Formula := Simplify.goShort (Formula.nodeCount repeated) true repeated
private def repeatedRun : Formula := Formula.simplify repeated
#guard repeatedRun == repeatedOut
example : repeatedRun = repeatedOut := by decide +kernel
-- `Formula.simplify` preserves evaluation (`holds_simplify`): the chains above, biconditionals
-- sharing an atom polynomial, unnormalized atoms with content and negative leading
-- coefficients, and the matrices `shared`, `sharedQ` and `eps`, at rational samples.
private def simplifyCases : List Formula :=
  [growing 12, growingLeft 12, alternating 12, repeated, .not (.or (pend (lit 0) (lit 1)) (lit 2)),
    .or (pend (lit 0) (lit 1)) (pend (lit 0 .eq) (lit 2)),
    .and (.atom p₀ .gt) (.or (.atom p₁ .eq) (.not (.atom p₁ .ne))), shared, sharedQ, eps,
    .iff (.or (.atom [([3, 0], 1)] .eq) (.atom [([1, 0], 1)] .ge)) (.atom [([1, 0], 1)] .ge),
    .and (.atom [([3, 0], 1)] .ne)
      (.iff (.and (.atom [([3, 0], 1)] .eq) (.atom [([0, 0], 1), ([1, 0], 1)] .eq))
        (.atom [([3, 0], 1)] .ne)),
    .and (.atom [([1, 0], 2), ([0, 0], 4)] .gt) (.or (.atom [([1, 0], -3), ([0, 0], 3)] .le)
      (.not (.atom [([0, 1], -2), ([1, 0], 6)] .lt)))]
#guard simplifyCases.all fun φ => [(-2 : Rat), -1, 0, 1 / 2, 1, 2].all fun a =>
  [(-1 : Rat), 0, 3 / 2].all fun b => (Formula.simplify φ).evalRat [a, b] == φ.evalRat [a, b]
-- Closed decisions of `tₖ ↔ ±1 > 0` chains, evaluated once per node, and one with a
-- quantified side.
private def iffChain (k : Nat) : Kernel.Tree :=
  (List.range k).foldl (fun t i => .iff t (.body (.atom [([], if i % 2 = 0 then -1 else 1)] .gt)))
    (.body (.atom [([], 1)] .gt))
private def iffChainOut : List (Option Bool) :=
  [some true, some false, some false, some true, some true, some false, some false, some true]
private def iffChainRun : List (Option Bool) :=
  (List.range 8).map (fun k => Kernel.decideTree (iffChain k))
#guard iffChainRun == iffChainOut
example : iffChainRun = iffChainOut := by decide
private def iffQuantOut : Option Bool := some false
private def iffQuantRun : Option Bool :=
  Kernel.decideTree (.iff (iffChain 5) (.quant ex (.body (.atom [([1], 1)] .gt))))
#guard iffQuantRun == iffQuantOut
example : iffQuantRun = iffQuantOut := by decide
-- Equations in order, through negation and left-deep chains.
private def equationsOut₀ : List ListPoly := [p₀, p₁, p₂]
private def equationsRun₀ : List ListPoly :=
  Gauss.equations false
    (.and (.and (.atom p₀ .eq) (.not (.atom p₁ .ne))) (.and (.atom p₂ .lt) (.atom p₂ .eq)))
#guard equationsRun₀ == equationsOut₀
example : equationsRun₀ = equationsOut₀ := by decide
private def equationsOut₁ : List ListPoly := [p₀, p₁]
private def equationsRun₁ : List ListPoly :=
  Gauss.equations true (.or (.atom p₀ .ne) (.not (.atom p₁ .eq)))
#guard equationsRun₁ == equationsOut₁
example : equationsRun₁ = equationsOut₁ := by decide
-- No equation reaches the top level through a disjunction, nor through a negated conjunction.
private def equationsOut₂ : List (List ListPoly) := [[], []]
private def equationsRun₂ : List (List ListPoly) :=
  [Gauss.equations false (.or (.atom p₀ .eq) (.atom p₁ .eq)),
    Gauss.equations false (.not (.and (.atom p₀ .ne) (.atom p₁ .ne)))]
#guard equationsRun₂ == equationsOut₂
example : equationsRun₂ = equationsOut₂ := by decide
-- The work estimate's helpers at their boundaries: word counts at the word
-- boundaries, bit lengths, and capped powers at unit bases, exponent zero and the cap.
private def wordsOut : List Nat := [1, 1, 2, 2, 3]
private def wordsRun : List Nat :=
  [Gauss.words 0, Gauss.words (2 ^ 64 - 1), Gauss.words (2 ^ 64), Gauss.words (2 ^ 128 - 1),
    Gauss.words (2 ^ 128)]
#guard wordsRun == wordsOut
example : wordsRun = wordsOut := by decide
private def bitLenOut : List Nat := [0, 1, 2, 2, 8, 9]
private def bitLenRun : List Nat :=
  [Gauss.bitLen 0, Gauss.bitLen 1, Gauss.bitLen 2, Gauss.bitLen 3, Gauss.bitLen 255,
    Gauss.bitLen 256]
#guard bitLenRun == bitLenOut
example : bitLenRun = bitLenOut := by decide
private def capPowOut₀ : List Nat := [0, 1, 1, 9, 11, 512, 1001, 1024, 1024, 1]
private def capPowRun₀ : List Nat :=
  [Gauss.capPow 10 0 5, Gauss.capPow 10 1 5, Gauss.capPow 10 2 0, Gauss.capPow 10 3 2,
    Gauss.capPow 10 3 3, Gauss.capPow 1000 2 9, Gauss.capPow 1000 2 10, Gauss.capPow 1023 2 10,
    Gauss.capPow 1024 2 10, Gauss.capPow 0 5 1]
#guard capPowRun₀ == capPowOut₀
example : capPowRun₀ = capPowOut₀ := by decide
-- An exponent past the cap's bit length saturates at once, however large.
private def capPowOut₁ : List Nat := [1, 6, 8, 4]
private def capPowRun₁ : List Nat :=
  [Gauss.capPow 0 2 (2 ^ 200), Gauss.capPow 5 3 (2 ^ 100), Gauss.capPow 7 2 3,
    Gauss.capPow 7 2 2]
#guard capPowRun₁ == capPowOut₁
example : capPowRun₁ = capPowOut₁ := by decide
-- Exponents of 8 or more: a base past the cap, a partial power past the cap, and powers
-- at and below the cap.
private def capPowOut₂ : List Nat :=
  [2 ^ 64 + 1, 1000001, 1000001, 1000000000, 100000000, 19683, 1000000000]
private def capPowRun₂ : List Nat :=
  [Gauss.capPow (2 ^ 64) (2 ^ 65) 64, Gauss.capPow 1000000 1001 8, Gauss.capPow 1000000 10 8,
    Gauss.capPow 1000000000 10 9, Gauss.capPow 1000000000 10 8, Gauss.capPow 1000000000 3 9,
    Gauss.capPow 999999999 10 9]
#guard capPowRun₂ == capPowOut₂
example : capPowRun₂ = capPowOut₂ := by decide
-- Work estimates of the pivots of the Gauss examples above, below and at the cap,
-- with a single-term, a two-term and an empty `c`.
private def gaussW₁ : Formula :=
  .and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt)
private def gaussW₂ : Formula :=
  .and (.atom [([0, 0, 1], 1), ([1, 0, 0], -1), ([0, 1, 0], -1)] .eq)
    (.and (.atom [([0, 0, 1], 1)] .eq) (.atom [([0, 0, 30], 1), ([0, 0, 0], -1)] .lt))
-- By the SPEC's estimate (§Gauss pivots), a row of degree `k` in an atom of scaling exponent
-- `e` costs `max tc 1 ^ k * (2 * bitLen k + 1) * (1 + g_b * (e - k) + g_c * k)`, where `g_b`
-- and `g_c` are the words of `|b|` and of `tc * max |c|`, zero when that value is at most one,
-- and the sum over every row of every atom occurrence saturates at `cap + 1`.
-- `gaussW₁`, `b = 2`, `c = -1`: `tc = 1`, `g_b = 1`, `g_c = 0`. The atom `2x - 1` (`e = 2`) has
-- rows `k = 1`: `1 * 3 * 2 = 6` and `k = 0`: `1 * 1 * 3 = 3`; `x⁷ - 1` (`e = 8`) has `k = 7`:
-- `1 * 7 * 2 = 14` and `k = 0`: `1 * 1 * 9 = 9`. The first row already passes the cap `2`,
-- giving `3`; the total under the cap `10⁶` is `6 + 3 + 14 + 9 = 32`.
-- `gaussW₂`, `b = 1`, `c = -y - z`: `tc = 2`, `g_b = 0`, `g_c = 1`. The rows of degree one in
-- `x - y - z` and in `x` (`e = 2`) cost `2 * 3 * 2 = 12` each, the two constant rows `1`, and
-- the row `x³⁰` costs `2³⁰ * 11 * 31`, past both caps: `10⁶ + 1` and `31`.
-- With `c` empty (`tc = 0`, counted as one, and `g_c = 0`): `3 + 1 + 1` for `x - y - z`, `3`
-- for `x`, and `11 + 1` for `x³⁰ - 1` (`bitLen 30 = 5`), `20` in all.
private def formulaWorkOut : List Nat := [3, 32, 1000001, 31, 20]
private def formulaWorkRun : List Nat :=
  [Gauss.formulaWork 0 2 2 [([], -1)] gaussW₁,
    Gauss.formulaWork 0 1000000 2 [([], -1)] gaussW₁,
    Gauss.formulaWork 2 1000000 1 [([1, 0], -1), ([0, 1], -1)] gaussW₂,
    Gauss.formulaWork 2 30 1 [([1, 0], -1), ([0, 1], -1)] gaussW₂,
    Gauss.formulaWork 2 1000000 1 [] gaussW₂]
#guard formulaWorkRun == formulaWorkOut
example : formulaWorkRun = formulaWorkOut := by decide
-- Substitution through the shared power table: a power shared by two atoms, an atom
-- free of `x`, a power and one it is built from (`x⁵` from `x⁴` from `x²`), a
-- negative pivot coefficient, and an empty `c`.
private def gaussS₁ : Formula := .and (.atom [([0, 3], 1), ([1, 0], 1)] .gt)
  (.or (.atom [([0, 3], 2), ([0, 1], 1)] .lt) (.not (.atom [([1, 0], 1), ([0, 0], -1)] .eq)))
private def gaussS₂ : Formula :=
  .and (.atom [([0, 5], 1), ([0, 2], -3)] .ge) (.atom [([1, 2], 1), ([0, 0], 4)] .gt)
private def substOut₁ : Formula :=
  .and (.atom [([3], -1), ([2], -3), ([1], -2), ([0], -1)] .gt)
    (.or (.atom [([3], -2), ([2], -6), ([1], -7), ([0], -3)] .lt)
      (.not (.atom [([1], 1), ([0], -1)] .eq)))
private def substRun₁ : Formula := Gauss.substFormula 1 1 [([1], 1), ([0], 1)] gaussS₁
#guard substRun₁ == substOut₁
example : substRun₁ = substOut₁ := by decide
private def keepOut₁ : Formula :=
  .and (.atom [([3], -1), ([2], -3), ([1], -2), ([0], -1)] .gt)
    (.or (.atom [([3], -2), ([2], -6), ([1], -7), ([0], -3)] .lt)
      (.not (.atom [([1, 0], 1), ([0, 0], -1)] .eq)))
private def keepRun₁ : Formula := Gauss.substKeep 1 1 [([1], 1), ([0], 1)] gaussS₁
#guard keepRun₁ == keepOut₁
example : keepRun₁ = keepOut₁ := by decide
-- Every atom of `gaussS₂` involves `x`, so keeping exponent vectors changes nothing.
private def substOut₂ : Formula :=
  .and (.atom [([5], 2), ([4], -10), ([3], 20), ([2], -68), ([1], 106), ([0], -50)] .ge)
    (.atom [([3], 1), ([2], -2), ([1], 1), ([0], 16)] .gt)
private def substRun₂ : Formula := Gauss.substFormula 1 (-2) [([1], 1), ([0], -1)] gaussS₂
#guard substRun₂ == substOut₂
example : substRun₂ = substOut₂ := by decide
private def keepRun₂ : Formula := Gauss.substKeep 1 (-2) [([1], 1), ([0], -1)] gaussS₂
#guard keepRun₂ == substOut₂
example : keepRun₂ = substOut₂ := by decide
-- With `c` empty, `x := 0`: the atoms in `x` keep their `x`-free terms scaled by `3⁴`, or
-- fold, and the atom free of `x` keeps its exponent vectors.
private def keepOut₃ : Formula :=
  .and (.atom [([1], 81)] .gt) (.not (.atom [([1, 0], 1), ([0, 0], -1)] .eq))
private def keepRun₃ : Formula := Gauss.substKeep 1 3 [] gaussS₁
#guard keepRun₃ == keepOut₃
example : keepRun₃ = keepOut₃ := by decide
-- `Gauss.truncate` keeps the first `n` exponent entries of every atom, under every connective,
-- without merging terms; vectors no longer than `n` are unchanged.
private def truncIn : Formula := .not (.and (.atom [([1, 2, 3], 4), ([0, 0, 1], -1)] .le)
  (.or .tt (.iff .ff (.atom [([2, 1], 1)] .eq))))
private def truncOut₁ : Formula := .not (.and (.atom [([1], 4), ([0], -1)] .le)
  (.or .tt (.iff .ff (.atom [([2], 1)] .eq))))
private def truncRun₁ : Formula := Gauss.truncate 1 truncIn
#guard truncRun₁ == truncOut₁
example : truncRun₁ = truncOut₁ := by decide
private def truncOut₂ : Formula := .not (.and (.atom [([1, 2], 4), ([0, 0], -1)] .le)
  (.or .tt (.iff .ff (.atom [([2, 1], 1)] .eq))))
private def truncRun₂ : Formula := Gauss.truncate 2 truncIn
#guard truncRun₂ == truncOut₂
example : truncRun₂ = truncOut₂ := by decide
private def truncRun₃ : Formula := Gauss.truncate 3 truncIn
#guard truncRun₃ == truncIn
example : truncRun₃ = truncIn := by decide
private def truncOut₀ : Formula := .atom [([], 2), ([], -1)] .gt
private def truncRun₀ : Formula := Gauss.truncate 0 (.atom [([1], 2), ([0], -1)] .gt)
#guard truncRun₀ == truncOut₀
example : truncRun₀ = truncOut₀ := by decide
private def substOut₃ : Formula := .tt
private def substRun₃ : Formula := Gauss.substFormula 1 3 [] gaussS₂
#guard substRun₃ == substOut₃
example : substRun₃ = substOut₃ := by decide
-- Exponents past `2 ^ 64`, and `1`, in one table: `x := y` keeps every exponent visible.
private def substOut₄ : Formula :=
  .and (.atom [([2 ^ 64], 1), ([0], 1)] .gt) (.atom [([2 ^ 65], 1), ([2 ^ 64], 1), ([1], 1)] .ge)
private def substRun₄ : Formula :=
  Gauss.substFormula 1 1 [([1], -1)] (.and (.atom [([0, 2 ^ 64], 1), ([0, 0], 1)] .gt)
    (.atom [([0, 2 ^ 65], 1), ([0, 2 ^ 64], 1), ([0, 1], 1)] .ge))
#guard substRun₄ == substOut₄
example : substRun₄ = substOut₄ := by decide +kernel
-- A batch: an atom free of the coordinates eliminated after the first step is kept
-- unread, a constant atom folds, the pivot is read under a negation, and a pivot
-- index past the equations, at an equation not linear in the coordinate, or with
-- no coordinate left fails.
private def gaussB₁ : Formula := .and (.atom [([0, 0, 1], 1), ([0, 1, 0], -1), ([0, 0, 0], -1)] .eq)
  (.and (.atom [([0, 1, 0], 1), ([1, 0, 0], -2)] .eq)
    (.and (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)
      (.and (.atom [([0, 0, 0], 2)] .gt)
        (.or (.atom [([0, 0, 2], 1), ([1, 0, 0], -1)] .lt)
          (.not (.atom [([1, 1, 0], 1), ([0, 0, 0], -3)] .ne))))))
private def gaussB₂ : Formula :=
  .not (.or (.atom [([0, 1], 1), ([1, 0], -1)] .ne) (.atom [([0, 2], 1), ([0, 0], -4)] .lt))
private def batchOut₀ : Option Formula := some (.and (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)
  (.or (.atom [([2], 4), ([1], 3), ([0], 1)] .lt) (.not (.atom [([2], 2), ([0], -3)] .ne))))
private def batchRun₀ : Option Formula := Gauss.batch 3 [0, 0] gaussB₁
#guard batchRun₀ == batchOut₀
example : batchRun₀ = batchOut₀ := by decide
private def batchOut₁ : Option Formula := some (.and (.atom [([0, 1, 0], 1), ([1, 0, 0], -2)] .eq)
  (.and (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)
    (.or (.atom [([1, 0], -1), ([0, 2], 1), ([0, 1], 2), ([0, 0], 1)] .lt)
      (.not (.atom [([1, 1, 0], 1), ([0, 0, 0], -3)] .ne)))))
private def batchRun₁ : Option Formula := Gauss.batch 3 [0] gaussB₁
#guard batchRun₁ == batchOut₁
example : batchRun₁ = batchOut₁ := by decide
private def batchOut₂ : Option Formula := some (.not (.atom [([2], 1), ([0], -4)] .lt))
private def batchRun₂ : Option Formula := Gauss.batch 2 [0] gaussB₂
#guard batchRun₂ == batchOut₂
example : batchRun₂ = batchOut₂ := by decide
private def batchOut₃ : List (Option Formula) := [none, none, none]
private def batchRun₃ : List (Option Formula) :=
  [Gauss.batch 3 [1] gaussB₁, Gauss.batch 3 [5] gaussB₁, Gauss.batch 0 [0] gaussB₁]
#guard batchRun₃ == batchOut₃
example : batchRun₃ = batchOut₃ := by decide
private def batchOut₄ : Option Formula := some gaussB₁
private def batchRun₄ : Option Formula := Gauss.batch 3 [] gaussB₁
#guard batchRun₄ == batchOut₄
example : batchRun₄ = batchOut₄ := by decide
-- The first pivot of a deep left-nested chain is read in constant stack, and fails.
/-- info: none -/
#guard_msgs in #eval Gauss.batch 2 [0]
  ((List.range 100000).foldl (fun φ _ => .and φ .tt) (.atom [([1, 0], 1)] .eq))
-- A pivot at a nonzero index, and an atom with an exponent past the arity, kept.
private def gaussB₃ : Formula := .and (.atom [([0, 1, 0, 0], 1), ([1, 0, 0, 0], -1)] .eq)
  (.and (.atom [([0, 0, 1, 0], 1), ([0, 1, 0, 0], -1), ([0, 0, 0, 0], 2)] .eq)
    (.and (.atom [([1, 0, 0, 1], 1), ([0, 0, 0, 0], -1)] .ge)
      (.atom [([0, 0, 2, 0], 1), ([0, 1, 0, 0], 1)] .gt)))
private def batchOut₅ : Option Formula :=
  some (.and (.atom [([1, 0, 0, 1], 1), ([0, 0, 0, 0], -1)] .ge)
    (.atom [([2], 1), ([1], -3), ([0], 4)] .gt))
private def batchRun₅ : Option Formula := Gauss.batch 3 [1, 0] gaussB₃
#guard batchRun₅ == batchOut₅
example : batchRun₅ = batchOut₅ := by decide
-- `Kernel.elimBatch`: `∃ x₁, x₁ = x₀ ∧ x₁² ≥ 4` (`gaussB₂`) and `∀ x₁, x₁ = x₀ → x₁² ≥ 4` are
-- `x₀² - 4 ≥ 0`. Two pivots `x₂ = x₁ + 1` and `x₁ = 2x₀` then `x₂² < 9`, under `∃` and under
-- `∀`, hold exactly when `|2x₀ + 1| < 3`, that is `-2 < x₀ < 1`, as the step-by-step
-- elimination does. An empty selection only simplifies; a pivot index at an equation not
-- linear in the coordinate fails.
/-- info: some (Hex.RealFormula.Kernel.Body.atom [([2], 1), ([0], -4)] (Hex.RealFormula.Cmp.ge)) -/
#guard_msgs in #eval Kernel.elimBatch ex 2 [0] gaussB₂
#guard Kernel.elimBatch all 2 [0]
    (.or (.atom [([0, 1], 1), ([1, 0], -1)] .ne) (.atom [([0, 2], 1), ([0, 0], -4)] .ge)) ==
  some (.atom [([2], 1), ([0], -4)] .ge)
private def batchEq₁ : ListPoly := [([0, 0, 1], 1), ([0, 1, 0], -1), ([0, 0, 0], -1)]
private def batchEq₂ : ListPoly := [([0, 1, 0], 1), ([1, 0, 0], -2)]
private def batchSq : ListPoly := [([0, 0, 2], 1), ([0, 0, 0], -9)]
private def gaussB₄ : Formula := .and (.atom batchEq₁ .eq) (.and (.atom batchEq₂ .eq) (.atom batchSq .lt))
private def gaussB₄' : Formula := .or (.atom batchEq₁ .ne) (.or (.atom batchEq₂ .ne) (.atom batchSq .lt))
private def batchSamples : List Rat := [-3, -2, -1, 0, 1 / 2, 1, 2]
private def batchTruth : List Bool := [false, false, true, true, true, false, false]
#guard match Kernel.elimBatch ex 3 [0, 0] gaussB₄ with
  | some ψ => batchSamples.map (ψ.evalRat [·]) == batchTruth
  | none => false
#guard match Kernel.elimBatch all 3 [0, 0] gaussB₄' with
  | some ψ => batchSamples.map (ψ.evalRat [·]) == batchTruth
  | none => false
#guard match Kernel.qe 1 [ex, ex] gaussB₄ with
  | .success ψ => batchSamples.map (ψ.evalRat [·]) == batchTruth
  | .residual .. => false
/-- info: some (Hex.RealFormula.Kernel.Body.tt) -/
#guard_msgs in #eval Kernel.elimBatch ex 3 [] (.and .tt .tt)
/-- info: none -/
#guard_msgs in #eval Kernel.elimBatch ex 3 [1] gaussB₁
-- Premises read by index; an index past the end or at the wrong kind of premise fails.
private def prem : List Formula := [.atom p₀ .gt, .atom p₁ .eq, .atom p₂ .le]
private def rowsOut₀ : Option (List ListPoly × Bool) :=
  some ([ListPoly.smul 2 p₀, ListPoly.smul 1 (ListPoly.neg p₂)], true)
private def rowsRun₀ : Option (List ListPoly × Bool) := inequalityRows prem [(0, 2), (2, 1)]
#guard rowsRun₀ == rowsOut₀
example : rowsRun₀ = rowsOut₀ := by decide
private def rowsOut₁ : Option (List ListPoly × Bool) := none
private def rowsRun₁ : Option (List ListPoly × Bool) := inequalityRows prem [(0, 1), (5, 1)]
#guard rowsRun₁ == rowsOut₁
example : rowsRun₁ = rowsOut₁ := by decide
/-- info: none -/
#guard_msgs in #eval inequalityRows prem [(1, 1)]
private def eqRowsOut₀ : Option (List ListPoly) := some [ListPoly.mul p₀ p₁]
private def eqRowsRun₀ : Option (List ListPoly) := equalityRows prem [(1, p₀)]
#guard eqRowsRun₀ == eqRowsOut₀
example : eqRowsRun₀ = eqRowsOut₀ := by decide
private def eqRowsOut₁ : Option (List ListPoly) := none
private def eqRowsRun₁ : Option (List ListPoly) := equalityRows prem [(1, p₀), (3, p₀)]
#guard eqRowsRun₁ == eqRowsOut₁
example : eqRowsRun₁ = eqRowsOut₁ := by decide
private def productsOut₀ : Option (List (ListPoly × Bool)) :=
  some [(ListPoly.smul 3 (prodList [p₀, ListPoly.neg p₂, ListPoly.mul p₁ p₁]), false)]
private def productsRun₀ : Option (List (ListPoly × Bool)) := productValues prem [⟨[0, 2], [p₁], 3⟩]
#guard productsRun₀ == productsOut₀
example : productsRun₀ = productsOut₀ := by decide
private def productsOut₁ : Option (List (ListPoly × Bool)) := none
private def productsRun₁ : Option (List (ListPoly × Bool)) :=
  productValues prem [⟨[0], [], 1⟩, ⟨[7], [], 1⟩]
#guard productsRun₁ == productsOut₁
example : productsRun₁ = productsOut₁ := by decide
-- The sign table: equivalent and inequivalent pairs, the `3^d ≤ maxRows` cap at its
-- edge, no polynomial at all, and polynomials only in `ψ` whose one disagreement is
-- the last row.
private def tφ : Formula := .and (.atom p₀ .gt) (.or (.atom p₁ .eq) (.not (.atom p₁ .ne)))
private def tψ : Formula := .and (.atom p₁ .eq) (.atom p₀ .gt)
private def tχ : Formula := .or (.atom p₀ .ge) (.atom p₂ .lt)
private def signEquivOut : List Bool := [true, false, true, false, true, false, true, false, false]
private def signEquivRun : List Bool :=
  [signEquiv tφ tψ 9, signEquiv tφ tψ 8, signEquiv tφ (.and tψ tψ) 100,
    signEquiv (.atom p₀ .gt) (.atom p₀ .ge) 100, signEquiv tχ (.or (.atom p₂ .lt) (.atom p₀ .ge)) 100,
    signEquiv tχ (.or (.atom p₂ .le) (.atom p₀ .ge)) 100, signEquiv .tt (.not .ff) 1,
    signEquiv .tt .tt 0, signEquiv .ff (.and (.atom p₀ .gt) (.atom p₂ .gt)) 9]
#guard signEquivRun == signEquivOut
example : signEquivRun = signEquivOut := by decide
-- Guards: three use the hash-set index, two the specification body.
private def gEq : Formula := .and (.atom p₂ .eq) (.and (.atom p₀ .eq) (.atom p₁ .eq))
private def gGe : Formula := .and (.atom p₂ .eq) (.and (.atom p₀ .eq) (.atom p₁ .ge))
private def guardsRun : List Bool :=
  [guardsIn [(p₀, []), (p₁, []), (p₂, [])] gEq, guardsIn [(p₀, []), (p₁, []), (p₂, [])] gGe,
    guardsIn [(p₀, []), (p₂, [])] gGe, guardsIn [(p₁, []), (p₂, [])] gGe]
private def guardsOut : List Bool := [true, false, true, false]
#guard guardsRun == guardsOut
example : guardsRun = guardsOut := by decide
-- Repeated non-literal children above the 32-child cutoff, on the hash set of seen children.
private def notChain : List Formula :=
  let cs := (List.range 17).map fun i => (.not (.atom (mono i) .eq) : Formula)
  cs ++ cs
private def notChainOut : Formula :=
  Simplify.join true ((List.range 17).map fun i => .not (.atom (mono i) .eq))
private def notChainRun : Formula := Simplify.combine true notChain
#guard notChainRun == notChainOut
example : notChainRun = notChainOut := by decide
-- First candidate's reason, renamed once; slots past the end name a coordinate by itself.
example : firstRun = firstOut := by decide +kernel
/-- info: Hex.VirtualSubst.ElimResult.declined (Hex.VirtualSubst.Reason.sizeEstimate) -/
#guard_msgs in #eval Kernel.elimFirst ex 1 cubicQuartic {} (· + 5) []
private def blockOut : Kernel.Outcome := .residual [ex, ex] cubicQuartic (.degreeExceeded 9 3 2)
private def blockRun : Kernel.Outcome := Kernel.elimBlock ex 0 {} 2 [9] [] cubicQuartic
#guard blockRun == blockOut
example : blockRun = blockOut := by decide +kernel
#guard Kernel.elimBlock ex 0 {} 2 [] [] cubicQuartic ==
  .residual [ex, ex] cubicQuartic (.degreeExceeded 0 3 2)
example : pivotQuarticRun = pivotQuarticOut := by decide +kernel
-- The first failing step, innermost first (the accepted and the empty single-step
-- certificates are diagnosed under "Diagnosis of a rejection" above).
/-- info: some (1, Hex.VirtualSubst.Reason.certificateRejected) -/
#guard_msgs in #eval Kernel.failure 1 [ex] unitRecip [out .tt]
/-- info: some (3, Hex.VirtualSubst.Reason.malformed) -/
#guard_msgs in #eval Kernel.failure 1 [ex, ex] unitRecip [out yNe, out yNe]
-- An accepted inner step, then a rejected outer one.
private def unitRecip₃ : Formula := .atom [([0, 1, 1], 1), ([0, 0, 0], -1)] .eq
#guard match Kernel.elim 2 unitRecip₃ with
  | .success ψ => Kernel.failure 1 [ex, ex] unitRecip₃ [out .ff, out ψ] ==
      some (1, .certificateRejected)
  | .declined _ => false
-- Above the short-input cutoffs (eight references, four products), on the array.
private def premLong : List Formula := (List.range 12).map fun i => .atom (mono i) .ge
private def longRowsOut : Option (List ListPoly × Bool) :=
  some ((List.range 12).reverse.map fun i => ListPoly.smul 1 (mono i), false)
private def longRowsRun : Option (List ListPoly × Bool) :=
  inequalityRows premLong ((List.range 12).reverse.map (·, 1))
#guard longRowsRun == longRowsOut
example : longRowsRun = longRowsOut := by decide
private def longEqRowsOut : Option (List ListPoly) :=
  some ((List.range 9).map fun i => ListPoly.mul p₀ (mono i))
private def longEqRowsRun : Option (List ListPoly) :=
  equalityRows (premLong.map fun | .atom p _ => .atom p .eq | φ => φ)
    ((List.range 9).map (·, p₀))
#guard longEqRowsRun == longEqRowsOut
private def longProductsOut : Option (List (ListPoly × Bool)) :=
  some ((List.range 5).map fun i => (ListPoly.smul 1 (prodList [mono i, mono 11]), false))
private def longProductsRun : Option (List (ListPoly × Bool)) :=
  productValues premLong ((List.range 5).map fun i => ⟨[i, 11], [], 1⟩)
#guard longProductsRun == longProductsOut
example : longProductsRun = longProductsOut := by decide
example : longEqRowsRun = longEqRowsOut := by decide
-- One product with many factors also takes the array.
#guard productValues premLong [⟨List.range 12, [], 1⟩] ==
  some [(ListPoly.smul 1 (prodList ((List.range 12).map mono)), false)]
/-- info: none -/
#guard_msgs in #eval inequalityRows premLong ((List.range 9).map (·, 1) ++ [(12, 1)])
-- Sparse premise references read only the needed prefix.
#guard inequalityRows (prem ++ List.replicate 1000 .tt) ((List.range 9).map fun _ => (0, 1)) ==
  some ((List.range 9).map fun _ => ListPoly.smul 1 p₀, true)
/-- info: some [] -/
#guard_msgs in #eval equalityRows prem []

/-! # Refutation checking on a persistent sequence, against the list-based reference -/

namespace RefuteRef

def prodList : List ListPoly → ListPoly
  | [] => [([], 1)]
  | [p] => p
  | p :: ps => ListPoly.mul p (prodList ps)

def factorList (cs : List Formula) : List Nat → Option (List ListPoly × Bool)
  | [] => some ([], true)
  | i :: rest =>
    match cs[i]?.bind factor, factorList cs rest with
    | some (p, s), some (ps, st) => some (p :: ps, s && st)
    | _, _ => none

def productValues (cs : List Formula) : List Product → Option (List (ListPoly × Bool))
  | [] => some []
  | t :: ts =>
    match factorList cs t.factors, productValues cs ts with
    | some (ps, st), some vs =>
      some ((ListPoly.smul t.weight (prodList (ps ++ t.squares.map fun s => ListPoly.mul s s)),
        st && t.squares.isEmpty && decide (0 < t.weight)) :: vs)
    | _, _ => none

/-- The list-based driver. -/
def refuteM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    (n : Nat) → List Formula → Refutation → m Bool
  | _, cs, .leaf rule => pure (rule.check cs)
  | n, cs, .branch i left right =>
    match cs[i]? with
    | some (.or p q) => do
      tick
      if ← refuteM tick budget n (expand (cs.set i p)) left then
        refuteM tick budget n (expand (cs.set i q)) right
      else pure false
    | some (.iff p q) => do
      tick
      if ← refuteM tick budget n (expand (cs.set i (.and (nnf false p) (nnf false q)))) left then
        refuteM tick budget n (expand (cs.set i (.and q p))) right
      else pure false
    | some (.atom p .ne) => do
      tick
      if ← refuteM tick budget n (cs.set i (.atom p .lt)) left then
        refuteM tick budget n (cs.set i (.atom p .gt)) right
      else pure false
    | some (.atom p .ge) => do
      tick
      if ← refuteM tick budget n (cs.set i (.atom p .gt)) left then
        refuteM tick budget n (cs.set i (.atom p .eq)) right
      else pure false
    | some (.atom p .le) => do
      tick
      if ← refuteM tick budget n (cs.set i (.atom p .lt)) left then
        refuteM tick budget n (cs.set i (.atom p .eq)) right
      else pure false
    | _ => pure false
  | 0, _, .elim _ => pure false
  | n + 1, cs, .elim rest => do
    tick
    match ← elimQuantM tick .existsReal n (conj cs) budget with
    | .success χ => refuteM tick budget n (expand [nnf true χ]) rest
    | .declined _ => pure false
  | 0, _, .swap _ _ => pure false
  | n + 1, cs, .swap j rest =>
    if decide (j < n + 1) && cs.all (fun c => decide (c.Valid (n + 1))) then
      refuteM tick budget (n + 1) (cs.map (Formula.swapTo j n)) rest
    else pure false

end RefuteRef

/-- The result and the number of ticks, elimination steps' inner ticks included. -/
private def runRef (n : Nat) (cs : List Formula) (r : Refutation) : Bool × Nat :=
  Id.run ((RefuteRef.refuteM (m := StateM Nat) (modify (· + 1)) {} n cs r).run 0)

/-- The sequence-based loop, which `refuteM` uses above 32 nodes, on any refutation. -/
private def runLoop (n : Nat) (cs : List Formula) (r : Refutation) : Bool × Nat :=
  Id.run ((refuteLoop (m := StateM Nat) (modify (· + 1)) {}
    [⟨n, .pure (Seq.ofList cs), !cs.any Formula.isAnd, r⟩]).run 0)

/-- Both checkers, both drivers and the loop agree, the drivers on the number of ticks too. -/
private def refAgrees (n : Nat) (cs : List Formula) (r : Refutation) : Bool :=
  Id.run ((refuteM (m := StateM Nat) (modify (· + 1)) {} n cs r).run 0) == runRef n cs r &&
    runLoop n cs r == runRef n cs r && Kernel.refute {} n cs r == (runRef n cs r).1

private def x0 : ListPoly := [([1], 1)]
private def one : ListPoly := [([0], 1)]
-- Splits of a disjunction of conjunctions in the middle of the list, of each comparison
-- kind, a non-flat input list, indices past the end, and leaves of every kind.
private def orAnd : Formula :=
  .or (.and (.atom x0 .gt) (.and (.atom x0 .lt) .tt)) (.and .ff (.atom x0 .eq))
private def refCases : List (List Formula × Refutation) :=
  [([.atom one .ge, orAnd, .atom x0 .ne],
      .branch 1 (.leaf (.clash 1 2)) (.leaf (.absurd 1))),
    ([.atom one .ge, orAnd, .atom x0 .ne],
      .branch 1 (.leaf (.clash 1 3)) (.leaf (.absurd 1))),
    ([.atom one .ge, orAnd, .atom x0 .ne],
      .branch 1 (.leaf (.clash 1 2)) (.leaf (.absurd 2))),
    ([.and (.atom x0 .ge) (.atom x0 .le), orAnd],
      .branch 1 (.leaf (.clash 2 3)) (.leaf (.absurd 2))),
    ([.and (.atom x0 .ge) (.atom x0 .le), orAnd],
      .branch 1 (.leaf (.clash 0 1)) (.leaf (.absurd 1))),
    ([.atom x0 .ne, .atom x0 .eq], .branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1))),
    ([.atom x0 .ge, .atom x0 .lt], .branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1))),
    ([.atom x0 .le, .atom x0 .gt], .branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1))),
    ([.atom x0 .le, .atom x0 .gt], .branch 0 (.leaf (.clash 0 1)) (.leaf (.absurd 0))),
    ([.atom x0 .le, .atom x0 .gt], .branch 5 (.leaf (.clash 0 1)) (.leaf (.clash 0 1))),
    ([.atom x0 .eq], .branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 0))),
    ([.atom one .lt], .leaf (.constant 0)),
    ([.atom one .lt], .leaf (.constant 1)),
    ([.atom x0 .gt, .atom x0 .lt], .leaf (.combine [(0, 1), (1, 1)] [] [])),
    ([.atom x0 .gt, .atom x0 .ne], .leaf (.psatz [⟨[0, 1, 1], [], 1⟩] [])),
    ([.atom [([1, 0], 1)] .gt, .atom [([0, 1], 1)] .lt],
      .swap 0 (.leaf (.combine [(0, 1), (1, 1)] [] []))),
    ([.atom [([1, 0], 1)] .gt], .swap 2 (.leaf (.absurd 0)))]
#guard refCases.all fun (cs, r) => refAgrees 2 cs r
#guard refCases.map (fun (cs, r) => (runRef 2 cs r).1) ==
  [true, false, false, true, false, true, true, true, false, false, false, true, false, true,
    false, false, false]
-- Elimination nodes, on both checkers.
#guard refAgrees 2 (expand [nnf true belowNeg])
  (.elim (.leaf (.combine [(0, 1), (1, 1)] [] [[([0, 1], 1)]])))
#guard cubicRef.all fun r => refAgrees 2 (expand [nnf false cubicImp]) r &&
  (runRef 2 (expand [nnf false cubicImp]) r).1 && 1 < (runRef 2 (expand [nnf false cubicImp]) r).2
-- A chain of 100000 splits, each closing its left branch, in constant native stack.
private def chainLen : Nat := 100000
private def chainCs : List Formula := List.replicate chainLen (.atom one .ne) ++ [.ff]
private def chain : Refutation :=
  (List.range chainLen).foldr (fun i r => .branch i (.leaf (.constant i)) r)
    (.leaf (.absurd chainLen))
#guard Kernel.refute {} 0 chainCs chain
-- The cutoff between the list driver and the loop: a chain of `j` splits has `2j + 1` nodes.
private def shortChain (j : Nat) : Refutation :=
  (List.range j).foldr (fun i r => .branch i (.leaf (.constant i)) r) (.leaf (.absurd j))
#guard ((List.range 20).map fun j => (shortChain j).within 32) ==
  (List.range 20).map fun j => decide (2 * j + 1 ≤ 32)
#guard (Refutation.elim (.swap 0 (.leaf (.absurd 0)))).within 3 &&
  !(Refutation.elim (.swap 0 (.leaf (.absurd 0)))).within 2
-- The same splits nested in the left branches, so that 100000 right branches wait.
private def chainLeft : Refutation :=
  (List.range chainLen).foldr (fun i r => .branch i r (.leaf (.absurd chainLen)))
    (.leaf (.constant 0))
#guard Kernel.refute {} 0 chainCs chainLeft
-- A rejected left branch: the right case, a conjunction nested 1000000 deep, is never expanded.
private def deepAnd : Formula :=
  (List.range 1000000).foldr (fun _ φ => .and (.atom one .gt) φ) (.atom one .gt)
/-- info: (false, 1) -/
#guard_msgs in #eval runLoop 0 [.or .tt deepAnd] (.branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 0)))
#guard Id.run ((refuteM (m := StateM Nat) (modify (· + 1)) {} 0 chainCs chain).run 0) ==
  (true, chainLen)
-- Products: a repeated `≠` premise squared once, a zero factor, on both premise readers.
private def neCs : List Formula := [.atom x0 .ne, .atom [] .ge, .atom (ListPoly.add x0 one) .gt]
private def neProducts : List (List Product) :=
  [[⟨[0, 0, 2], [], 1⟩, ⟨[0], [x0], 2⟩], [⟨[0, 1], [], 1⟩], [⟨[1, 5], [], 1⟩],
    (List.range 6).map fun i => ⟨List.replicate (i + 1) 0 ++ [2], [one], i⟩,
    (List.range 3).map fun i => ⟨List.replicate 9 (i % 3), [], 1⟩]
private def neAgree : Bool :=
  neProducts.all fun ts => productValues neCs ts == RefuteRef.productValues neCs ts
#guard neAgree
example : neAgree = true := by decide
private def prodCases : List (List ListPoly) :=
  [[], [x0], [x0, one], [x0, [], one], [[], x0], [x0, x0, ListPoly.add x0 one, one],
    List.replicate 12 (ListPoly.add x0 one)]
#guard prodCases.all fun ps => prodList ps == RefuteRef.prodList ps

-- Biconditional splits: the cases `¬p ∧ ¬q` and `q ∧ p`, in that conjunct order.
private def iffRefCases : List (List Formula × Refutation) :=
  [([.iff .tt .ff], .branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 0))),
    ([.iff .tt .ff], .branch 0 (.leaf (.absurd 1)) (.leaf (.absurd 0))),
    ([.iff .tt .ff], .branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 1))),
    ([.iff .tt .tt], .branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 0))),
    ([.iff (.atom x0 .gt) (.atom x0 .le)], .branch 0 (.leaf (.clash 0 1)) (.leaf (.clash 0 1)))]
#guard iffRefCases.all fun (cs, r) => refAgrees 2 cs r
/-- info: [true, false, false, false, true] -/
#guard_msgs in #eval iffRefCases.map (fun (cs, r) => (runRef 2 cs r).1)

-- The producers, before their conjuncts were tagged and their cases kept on a list.
namespace ProduceRef

/-- The first conjunct that is `false` or a constant comparison that fails. -/
private def closedLeaf (cs : List Formula) : Option Leaf :=
  let rec go : Nat → List Formula → Option Leaf
    | _, [] => none
    | i, c :: rest =>
      if c matches .ff then some (.absurd i)
      else if failsConstant c then some (.constant i)
      else go (i + 1) rest
  go 0 cs

/-- The first disjunctive or biconditional conjunct. -/
private def firstSplit (cs : List Formula) : Option Nat :=
  cs.findIdx? fun | .or .. | .iff .. => true | _ => false

/-- The first split conjunct whose two cases close at once, otherwise `firstSplit`. -/
private def nextSplit (cs : List Formula) : Option Nat :=
  (cs.findIdx? closesSplit).or (firstSplit cs)

/-- Produce a refutation by eliminating every coordinate and then splitting the conjunct
`nextSplit` picks until each closed branch is contradictory, with the remaining work.
Each step ranks and tries the coordinates as `Kernel.qe` does for one block of
existential quantifiers (`Kernel.candidates`, ties broken by the innermost current
coordinate), then the last coordinate if it was not ranked, exchanging the first
one whose elimination succeeds with the last (`swap`). Every node, an exchange
included, costs one unit of `work`, shared between the two cases of a split. Runs `tick` before each elimination. Returns `none` when every candidate
declines, a closed branch is satisfiable, or the work runs out. -/
private partial def produceRefuteAuxM {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget)
    (n : Nat) (cs : List Formula) (work : Nat) : m (Option (Refutation × Nat)) :=
  if work = 0 then pure none else do
  let work := work - 1
  match closedLeaf cs with
  | some r => pure (some (.leaf r, work))
  | none =>
    match n with
    | k + 1 =>
      let cands := Kernel.candidates .existsReal 0 k (List.range (k + 1)) (conj cs) budget
      -- the first candidate whose elimination succeeds, and the output
      let rec first : List Nat → m (Option (Nat × Formula))
        | [] => pure none
        | j :: js => do
          tick
          let cs := if j = k then cs else cs.map (Formula.swapTo j k)
          match ← elimQuantM tick .existsReal k (conj cs) budget with
          | .success χ => pure (some (j, χ))
          | .declined _ => first js
      match ← first (if cands.contains k then cands else cands ++ [k]) with
      | some (j, χ) =>
        -- an exchange is a second node
        if j ≠ k && work = 0 then return none
        let work := if j = k then work else work - 1
        return (← produceRefuteAuxM tick budget k (expand [nnf true χ]) work).map
          fun (r, w) => (if j = k then .elim r else .swap j (.elim r), w)
      | none => pure none
    | 0 =>
      -- the two cases of a split conjunct
      let cases : Option (Formula × Formula) := match nextSplit cs >>= (cs[·]?) with
        | some (.or p q) => some (p, q)
        | some (.iff p q) => some (.and (nnf false p) (nnf false q), .and q p)
        | _ => none
      match nextSplit cs, cases with
      | some i, some (p, q) =>
        tick
        let some (l, work) ← produceRefuteAuxM tick budget 0 (expand (cs.set i p)) work
          | pure none
        let some (r, work) ← produceRefuteAuxM tick budget 0 (expand (cs.set i q)) work
          | pure none
        return some (.branch i l r, work)
      | _, _ => pure none

/-- The first `p ≠ 0` conjunct with `p` of degree at least two, when there are at most three:
such a conjunct is split into `p < 0` and `p > 0`, since as the factor `p*p` it would need
products of degree at least four. -/
private def splitNe (cs : List Formula) : Option Nat := Id.run do
  let mut first : Option Nat := none
  let mut count := 0
  let mut i := 0
  for c in cs do
    if let .atom p .ne := c then
      if 2 ≤ Psatz.degree p then
        -- a fourth such conjunct rules the split out, so the rest need not be read
        if count == 3 then return none
        if first.isNone then first := some i
        count := count + 1
    i := i + 1
  return first

/-- Produce a refutation of `cs` over `n` coordinates: split disjunctive conjuncts and the
`≠` conjuncts that `splitNe` picks, close constant branches, and search a Positivstellensatz
leaf for each remaining branch. With `splits` left, a leaf is searched with the non-strict
linear conjuncts assumed strict; a certificate that needs an assumption `p ≥ 0` to be strict,
and that no ordinary program up to the same one replaces, splits it into `p > 0` and `p = 0`.
Returns the refutation and the splits left, or the guard at which the first branch without one
stopped. -/
private partial def produceAux {M : Type → Type} [Monad M] (tick : M Unit) (n : Nat) (cs : List Formula)
    (opts : Psatz.Options) (splits : Nat) (skipRecheck : Bool := false) :
    M (Except Psatz.Decline (Refutation × Nat)) := do
  tick
  -- refute `cs` with conjunct `i` replaced by `a`, then by `b`
  let both (i : Nat) (a b : List Formula) (splits : Nat) :
      M (Except Psatz.Decline (Refutation × Nat)) := do
    let (l, splits) ← match ← produceAux tick n a opts splits with
      | .ok r => pure r
      | .error d => return .error d
    let (r, splits) ← match ← produceAux tick n b opts splits with
      | .ok r => pure r
      | .error d => return .error d
    return .ok (.branch i l r, splits)
  if let some r := closedLeaf cs then return .ok (.leaf r, splits)
  if let some i := nextSplit cs then
    match cs[i]? with
    | some (.or p q) => return ← both i (expand (cs.set i p)) (expand (cs.set i q)) splits
    | some (.iff p q) =>
      return ← both i (expand (cs.set i (.and (nnf false p) (nnf false q))))
        (expand (cs.set i (.and q p))) splits
    | _ => return .error .internal
  if let some i := splitNe cs then
    let some (.atom p .ne) := cs[i]? | return .error .internal
    return ← both i (cs.set i (.atom p .lt)) (cs.set i (.atom p .gt)) splits
  match ← Psatz.leaf (.plain tick) n cs opts (assume := 0 < splits) with
  | .ok (.leaf r, _) => return .ok (.leaf r, splits)
  | .ok (.split i, t) =>
    -- `skipRecheck`: the search without assumptions already failed on `cs`
    if !skipRecheck then
      if let .ok (.leaf r, _) ← Psatz.leaf (.plain tick) n cs opts (upto := t + 1) then
        return .ok (.leaf r, splits)
    match cs[i]? with
    | some (.atom p .ge) =>
      both i (cs.set i (.atom p .gt)) (cs.set i (.atom p .eq)) (splits - 1)
    | some (.atom p .le) =>
      both i (cs.set i (.atom p .lt)) (cs.set i (.atom p .eq)) (splits - 1)
    | _ => return .error .internal
  | .error g => return .error (match g with
    | .ladder (some _) => if splits = 0 && cs.any Psatz.weak then .splits opts.splits else g
    | _ => g)

end ProduceRef

deriving instance DecidableEq for Refutation

-- `Leaf.check` on conjunct lists: a clash, `false` at an index, the product certificate of
-- `posProduct`; rejected: an index past the end, a clash of different polynomials, and a
-- constant leaf on a nonconstant atom.
#guard Leaf.check [.atom x0 .gt, .atom x0 .lt] (.clash 0 1)
#guard Leaf.check [.tt, .ff] (.absurd 1)
#guard Leaf.check (expand [nnf true posProduct]) (.psatz [⟨[0, 1], [], 1⟩, ⟨[2], [], 1⟩] [])
#guard !Leaf.check [] (.absurd 0)
#guard !Leaf.check [.atom x0 .gt, .atom (ListPoly.add x0 one) .lt] (.clash 0 1)
#guard !Leaf.check [.atom x0 .lt] (.constant 0)

-- `Psatz.produceM` runs its action at every node of the search, before every ladder rung, before
-- every linear program and at every pivot; it reports no steps. A list closed at its root takes
-- one tick. Each `.or` conjunct splits its node into the two cases, each closed by its `false` at
-- index 0 without a linear program, so `k` nested splits visit `2k + 1` nodes: three ticks for
-- one, five for two. On `x > 0 ∧ x + 1 < 0`, which no constant or split closes, a work budget of
-- one unit is spent by the root node (one tick), and the check before the first rung finds none
-- left (a second tick). A budget of two leaves one unit past that check for the first linear
-- program, which ticks before it starts and then stops, as one unit cannot hold its tableau:
-- three ticks, and no refutation; with no non-strict atom there is no second search. The
-- product certificate it finds is accepted; a satisfiable list has none; an action that fails
-- stops the search with its error.
private def psTicks (n : Nat) (cs : List Formula) (opts : Psatz.Options := {}) :
    Option Refutation × Nat :=
  let (r, k) := Id.run ((Psatz.produceM (M := StateM Nat) (modify (· + 1)) n cs opts).run 0)
  (r.toOption, k)
private def apart : List Formula := [.atom x0 .gt, .atom (ListPoly.add x0 one) .lt]
/-- info: (none, 2) -/
#guard_msgs in #eval psTicks 1 apart { work := 1 }
/-- info: (none, 3) -/
#guard_msgs in #eval psTicks 1 apart { work := 2 }
#guard psTicks 0 [.ff] == (some (.leaf (.absurd 0)), 1)
#guard psTicks 0 [.or .ff .ff] == (some (.branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 0))), 3)
#guard psTicks 0 [.or .ff (.or .ff .ff)] ==
  (some (.branch 0 (.leaf (.absurd 0)) (.branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 0)))), 5)
/-- info: some true -/
#guard_msgs in #eval (psTicks 2 (expand [nnf true posProduct])).1.map (Kernel.checkRefute 1 posProduct)
#guard (psTicks 2 (expand [nnf true (.atom [([1, 1], 1)] .lt)])).1.isNone
#guard match Psatz.produceM (M := Except String) (throw "stop") 2 (expand [nnf true posProduct]) with
  | .error "stop" => true
  | _ => false
-- `Psatz.produceEIO` in `IO`: the certificate, one tick on a closed list, and an action that
-- throws stopping the search.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let r ← Psatz.produceEIO (pure ()) 2 (expand [nnf true posProduct])
  return r.toOption.map (Kernel.checkRefute 1 posProduct) == some true
/-- info: 1 -/
#guard_msgs in
#eval show IO Nat from do
  let ticks ← IO.mkRef 0
  let _ ← Psatz.produceEIO (ticks.modify (· + 1)) 0 [.ff]
  ticks.get
/-- info: "stop" -/
#guard_msgs in
#eval show IO String from do
  try
    let _ ← Psatz.produceEIO (throw (IO.userError "stop")) 2 (expand [nnf true posProduct])
    return "finished"
  catch e => return toString e

/-- The result and the number of ticks of the reference producer. -/
private def prodRef (n : Nat) (cs : List Formula) (work : Nat) : Option (Refutation × Nat) × Nat :=
  Id.run ((ProduceRef.produceRefuteAuxM (m := StateM Nat) (modify (· + 1)) {} n cs work).run 0)

/-- The same for the producer. -/
private def prodNew (n : Nat) (cs : List Formula) (work : Nat) : Option (Refutation × Nat) × Nat :=
  Id.run ((produceRefuteAuxM (m := StateM Nat) (modify (· + 1)) {} n cs work).run 0)

/-- The result and the number of ticks of the reference Positivstellensatz producer. -/
private def psRef (n : Nat) (cs : List Formula) (splits : Nat) (skip : Bool) :
    Except Psatz.Decline (Refutation × Nat) × Nat :=
  Id.run ((ProduceRef.produceAux (M := StateM Nat) (modify (· + 1)) n cs {} splits skip).run 0)

/-- The same for the Positivstellensatz producer. -/
private def psNew (n : Nat) (cs : List Formula) (splits : Nat) (skip : Bool) :
    Except Psatz.Decline (Refutation × Nat) × Nat :=
  Id.run ((Psatz.produceAux (M := StateM Nat) (.plain (modify (· + 1))) n cs {} splits skip).run 0)

private def x1 : ListPoly := [([0, 1], 1)]
-- Inputs for both producers: closed conjuncts of each kind and position, disjunctions of
-- conjunctions, a non-flat list, `≠` conjuncts of degree two, and a degenerate premise pair.
private def produceCases : List (Nat × List Formula) :=
  [(0, []), (0, [.ff]), (0, [.atom one .gt, .atom one .lt, .ff]),
    (0, [.atom one .ge, .or (.and (.atom one .gt) (.or .ff (.atom one .eq))) .ff]),
    (0, [.and (.atom one .gt) (.or .ff .tt), .or .ff .ff]),
    (0, [.and (.atom one .gt) (.or .ff .ff), .atom one .ne]),
    (0, expand [nnf true (splits 3)]), (0, expand [nnf true (splits 5)]),
    (1, [.atom x0 .gt, .or (.atom x0 .lt) (.and (.atom x0 .eq) .ff)]),
    (1, [.or (.atom x0 .gt) (.atom x0 .lt), .atom x0 .eq]),
    (2, expand [nnf true belowNeg]), (2, expand [nnf false (.atom sq .ge)]),
    (2, expand [nnf false (.atom sq .gt)]), (2, expand [nnf false cubicImp]),
    (2, expand [nnf true posProduct]), (2, expand [nnf true amGmNeg]),
    (2, [.atom (ListPoly.mul x0 x0) .ne, .atom x1 .ne, .atom (ListPoly.mul x0 x1) .ne,
      .atom (ListPoly.add (ListPoly.mul x0 x0) one) .lt]),
    (2, [.atom x0 .ge, .atom x0 .le, .atom (ListPoly.mul x0 x1) .gt]),
    (2, [.and (.atom x0 .ge) (.atom x0 .le), .or (.atom (ListPoly.mul x0 x1) .gt) .ff]),
    (0, [.or .tt .tt, .iff .tt .ff, .or .ff .ff]), (0, [.iff (.atom one .gt) (.or .ff .tt)]),
    (1, [.iff (.atom x0 .gt) (.atom x0 .lt), .atom x0 .ne]),
    (1, [.or (.atom x0 .eq) (.atom x0 .gt), .iff (.atom x0 .ge) (.and (.atom x0 .lt) .tt)])]
-- Each case also behind 20 true conjuncts, so that its conjuncts are tagged, and a case whose
-- conjuncts become tagged after a split.
private def conj20 : Formula := (List.replicate 20 (.atom one .gt)).foldr .and (.or .ff .ff)
private def produceCases' : List (Nat × List Formula) :=
  produceCases ++ produceCases.map (fun (n, cs) => (n, List.replicate 20 .tt ++ cs)) ++
    [(0, [.atom one .gt, .or conj20 .ff]), (0, [.or (.and conj20 (.atom one .ne)) .ff]),
      (2, [.atom (ListPoly.mul x0 x0) .ne, .or conj20 (.atom x1 .ne), .atom x0 .ge])]
#guard produceCases'.all fun (n, cs) => (List.range 30).all fun w =>
  decide (prodNew n cs w = prodRef n cs w)
-- The producer tests a ranked candidate's feasibility only when its search reaches it; the
-- reference filters every candidate first. Their attempts, results and ticks agree, also on
-- the chain `x₀ > 0, x₁ > x₀, …, x_{n-1} < 0`, whose steps above one coordinate have several feasible
-- candidates,
-- and under budgets small enough that some or all candidates are infeasible, so that the last
-- coordinate is tried after the ranked ones.
private def unitAt (n j : Nat) : List Nat := (List.range n).map fun i => if i = j then 1 else 0
private def unsatChain (n : Nat) : List Formula :=
  [.atom [(unitAt n 0, 1)] .gt] ++
    ((List.range (n - 1)).map fun j =>
      .atom (nf [(unitAt n (j + 1), 1), (unitAt n j, -1)]) .gt) ++
    [.atom [(unitAt n (n - 1), 1)] .lt]
private def prodRefB (b : Budget) (n : Nat) (cs : List Formula) (work : Nat) :
    Option (Refutation × Nat) × Nat :=
  Id.run ((ProduceRef.produceRefuteAuxM (m := StateM Nat) (modify (· + 1)) b n cs work).run 0)
private def prodNewB (b : Budget) (n : Nat) (cs : List Formula) (work : Nat) :
    Option (Refutation × Nat) × Nat :=
  Id.run ((produceRefuteAuxM (m := StateM Nat) (modify (· + 1)) b n cs work).run 0)
#guard [2, 3, 4, 6].all fun n => (prodNew n (unsatChain n) 100).1.isSome
#guard (produceCases' ++ [2, 3, 4, 6].map fun n => (n, unsatChain n)).all
  fun (n, cs) => [{}, { maxNodes := 4 }, { maxNodes := 1, maxTerms := 1 }].all fun b =>
    decide (prodNewB b n cs 100 = prodRefB b n cs 100)
/-- An `Except` as a `Sum`, for its decidable equality. -/
private def sumOf {ε α : Type} : Except ε α → Sum ε α
  | .error e => .inl e
  | .ok a => .inr a
#guard produceCases'.all fun (n, cs) => [0, 1, 2].all fun s => [false, true].all fun skip =>
  let (a, i) := psNew n cs s skip
  let (b, j) := psRef n cs s skip
  decide (sumOf a = sumOf b ∧ i = j)
-- A guard that cut the search short is reported before the split count, and an empty ladder
-- names no rung.
#guard Psatz.produce 1 [.atom [([1], 1)] .ge] { splits := 0, maxColumns := 0 } matches
  .error (.columns 0 4 4)
#guard Psatz.produce 1 [.atom [([1], 1)] .ge] { splits := 0 } matches .error (.splits 0)
#guard Psatz.produce 1 [.atom [([1], 1)] .gt] { ladder := [] } matches .error (.ladder none)
#guard Psatz.produce 1 [.atom [([1], 1)] .ge] { ladder := [], splits := 0 } matches
  .error (.ladder none)
#guard Psatz.produce 2 [.atom [([1, 0], 1), ([0, 1], 1)] .gt] { ladder := [], maxColumns := 0 }
  matches .error (.ladder none)
/-- A capped search with `work` units on the pair `x > 0`, `-x > 0`: `none` if the work ran out,
else whether it found a refutation. -/
private def cappedRun (opts : Psatz.Options) (work : Nat) : Option Bool :=
  match Id.run ((Psatz.produceAux (.capped (pure ())) 1
      [.atom [([1], 1)] .gt, .atom [([1], -1)] .gt] opts 0).run work).run with
  | .ok (r, _) => some r.toBool
  | .error () => none
-- Its tableau has 132 entries at (4, 4). A capped search that cannot pay for a tableau ends
-- before allocating it; one that can finds the refutation.
#guard [cappedRun { ladder := [(4, 4), (1, 2)] } 131,
  cappedRun { ladder := [(4, 4), (1, 2)] } 100000] == [none, some true]
/-- `cappedRun` on any conjunct list of arity one. -/
private def cappedOn (cs : List Formula) (work : Nat) : Option Bool :=
  match Id.run ((Psatz.produceAux (.capped (pure ())) 1 cs { ladder := [(1, 2)] } 0).run
      work).run with
  | .ok (r, _) => some r.toBool
  | .error () => none
private def pair : Formula := .and (.atom [([1], 1)] .gt) (.atom [([1], -1)] .gt)
-- The work a capped search needs, exactly: 1493 units for the leaf of the pair, and for a
-- disjunction of two such branches twice that and one for the disjunction's node.
#guard [cappedOn [.atom [([1], 1)] .gt, .atom [([1], -1)] .gt] 1492,
  cappedOn [.atom [([1], 1)] .gt, .atom [([1], -1)] .gt] 1493,
  cappedOn [.or pair pair] 2986, cappedOn [.or pair pair] 2987] ==
  [none, some true, none, some true]
-- The degenerate pair takes a degeneracy split.
#guard match psNew 2 [.atom x0 .ge, .atom x0 .le, .atom (ListPoly.mul x0 x1) .gt] 2 true with
  | (.ok (.branch .., _), _) => true
  | _ => false
-- Strict atoms inside biconditionals: the case `¬p ∧ ¬q` of `x₀ < 0 ↔ ⊥` and `x₀ > 0 ↔ ⊥`
-- leaves the degenerate pair `x₀ ≥ 0`, `x₀ ≤ 0`, so `Psatz.produce` needs a degeneracy split.
private def iffPair : List Formula :=
  [.iff (.atom x0 .lt) .ff, .iff (.atom x0 .gt) .ff, .atom (ListPoly.mul x0 x1) .gt]
#guard (Psatz.produce 2 iffPair).toOption.isSome
#guard Psatz.produce 2 iffPair { splits := 0 } matches .error (.splits 0)
-- The tags agree with the list scans, on lists long enough to be tagged.
private def tagCases : List (List Formula) :=
  [[], [neq 1], [neq 2], [neq 1, neq 2, .tt, neq 2], [neq 2, neq 2, neq 2],
    [neq 2, neq 2, neq 2, neq 2], [.tt, neq 2, neq 2, neq 2, neq 2, neq 1],
    [.or .tt .ff, .atom one .lt, .ff], [.and .ff .tt, .ff, .or .ff .ff, .atom one .gt],
    [.atom one .gt, .iff .tt .ff, .or .ff .tt], [.or .tt .tt, .or (.atom one .lt) .ff]]
#guard tagCases.all fun cs => (List.range 20).all fun k =>
  let cs := List.replicate k .tt ++ cs
  let t := Tagged.ofList Psatz.neSplit cs
  Psatz.nextNe (.seq t) == PsatzRef.splitNe cs && Psatz.nextNe (.list cs) == PsatzRef.splitNe cs &&
    decide (t.closed = ProduceRef.closedLeaf cs) &&
    t.sum.split == ProduceRef.firstSplit cs && t.sum.close == cs.findIdx? closesSplit &&
    t.sum.flat == !cs.any Formula.isAnd &&
    t.list == cs
-- Sixteen conjuncts stay a list, seventeen are tagged.
#guard match Pool.of (fun _ => false) (List.replicate 16 .tt) with | .list _ => true | _ => false
#guard match Pool.of (fun _ => false) (List.replicate 17 .tt) with | .seq _ => true | _ => false
-- A chain of 100000 disjunctions `1 < 0 ∨ …` beside 100000 true conjuncts: each split closes
-- its left case, so 100000 refutations wait for their right cases.
private def orChain (k : Nat) : List Formula :=
  List.replicate k (.atom one .gt) ++
    [(List.range k).foldr (fun _ φ => .or (.atom one .lt) φ) .ff]
#guard (produceRefute {} 0 (orChain 100000) 1000000).isSome
#guard (Psatz.produce 0 (orChain 100000)).toOption.isSome
/-- Whether the search without degeneracy splits refutes `cs` within `work` units. On the
goals below, which have no non-strict linear atom, it is the only search `Psatz.produce` runs, so
this bounds the nodes `Psatz.produce` visits. -/
private def cappedRefutes (cs : List Formula) (work : Nat) : Bool :=
  (Id.run ((Psatz.produceAux (.capped (pure ())) 0 cs {} 0).run work).run) matches .ok (.ok _, _)
-- A contradictory biconditional before 40 disjunctions is split first, in three nodes.
private def iffFirst : List Formula := .iff .tt .ff :: List.replicate 40 (.or .tt .tt)
#guard (produceRefute {} 0 iffFirst 3).isSome
#guard cappedRefutes iffFirst 3
#guard (produceRefute {} 0 iffFirst 2).isNone
#guard !cappedRefutes iffFirst 2
-- Without an eligible split only the first search runs, within `work`, and the decline names
-- it; a search that spends its last unit reports the work bound, not the ladder.
#guard Psatz.produce 1 [.atom [([1], 1)] .gt] { work := 3, splitWork := 5 } matches .error (.work 3)
#guard Psatz.produce 1 [.atom [([1], 1)] .ge] { ladder := [], work := 1, splits := 0 }
  matches .error (.work 1)
-- A coefficient above `coefficientBits` declines before any search, naming its size: the
-- constant of `x + 2 ^ 262144 < 0` has 262145 bits, one above the default. At the limit the
-- search runs.
#guard Psatz.produce 1 [.atom [([1], 1), ([0], 2 ^ 262144)] .lt]
  matches .error (.coefficientBits 262144 262145)
#guard Psatz.produce 1 [.atom [([1], 1), ([0], 3)] .lt] { coefficientBits := 1 }
  matches .error (.coefficientBits 1 2)
#guard !(Psatz.produce 1 [.atom [([1], 1), ([0], 3)] .lt] { coefficientBits := 2 }
  matches .error (.coefficientBits _ _))
-- `(⊤ ∨ H) ↔ (⊥ ∨ ⊥)`, `H` the conjunction of 40 disjunctions `⊤ ∨ ⊤`: the case
-- `¬p ∧ ¬q` closes on `⊥`, and the case `q ∧ p` splits `⊥ ∨ ⊥`, whose two cases close at once,
-- before `⊤ ∨ H`.
private def iffBuried : List Formula :=
  [.iff (.or .tt ((List.replicate 40 (Kernel.Body.or .tt .tt)).foldr .and .tt)) (.or .ff .ff)]
#guard (produceRefute {} 0 iffBuried 6).isSome
#guard cappedRefutes iffBuried 6
-- `¬(P ↔ Q)`, `P` a disjunction of 15 copies of `⊥ ∧ ⊥` and `Q = (⊥ ∨ ⊥) ∨ ⊥`: the case
-- `¬¬P ∧ ¬Q` reads `P` first and the case `Q ∧ ¬P` reads `Q` before the 15 disjunctions `⊤ ∨ ⊤`
-- of `¬P`.
private def iffNeg : List Formula :=
  let P := (List.replicate 14 (Kernel.Body.and .ff .ff)).foldr .or (.and .ff .ff)
  expand [nnf true (.not (.iff P (.or (.or .ff .ff) .ff)))]
#guard (produceRefute {} 0 iffNeg 80).isSome
#guard cappedRefutes iffNeg 80
-- `P ↔ Q` with `P` the conjunction of 15 disjunctions `⊤ ∨ ⊤` and `Q` a disjunction of `⊥`s
-- (`(⊥ ∨ ⊥) ∨ ⊥`, or 31 or 30 of them), and `¬(D ↔ Q)` and `¬(Q ↔ D)` with `D` the disjunction of
-- 15 copies of `⊥ ∧ ⊥`: the cases `¬p ∧ ¬q` and `q ∧ p` take the same linear work as the cases
-- of the expansions `(¬p ∨ q) ∧ (¬q ∨ p)` and `(p ∧ ¬q) ∨ (q ∧ ¬p)`. (`Q ↔ P` takes exponential
-- work in both.)
private def iffOrder : List Formula :=
  let P := (List.replicate 14 (Kernel.Body.or .tt .tt)).foldr .and (.or .tt .tt)
  let D := (List.replicate 14 (Kernel.Body.and .ff .ff)).foldr .or (.and .ff .ff)
  let Q (m : Nat) : Formula := (List.replicate (m - 1) Kernel.Body.ff).foldr .or .ff
  let Qs : List Formula := [.or (.or .ff .ff) .ff, Q 31, Q 30]
  Qs.map (.iff P ·) ++ Qs.flatMap fun Q => [.not (.iff D Q), .not (.iff Q D)]
#guard iffOrder.all fun φ => (produceRefute {} 0 (expand [nnf true φ]) 100).isSome
#guard iffOrder.all fun φ => cappedRefutes (expand [nnf true φ]) 100



-- The certificate producer, before its quantifiers were kept on a list.
namespace CertRef
/-- Produce a certificate for the prefix `qs` in prefix order, running `tick`
before each elimination and each replay check: eliminate innermost first,
simplifying each output, and keep the exact output when the simplification
would exceed the replay budget. Returns `none` when an elimination declines. -/
private def produceM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget := {}) (maxRows : Nat := 100000) :
    m (Option (List Proposal)) :=
  match qs with
  | [] => pure (some [])
  | q :: qs => do
    match ← produceM tick (n + 1) qs φ budget maxRows with
    | none => pure none
    | some cert =>
      let inner := (cert.head?.map (·.output)).getD φ
      tick
      match ← elimQuantM tick q n inner budget with
      | .success χ =>
        let ψ := simplify χ
        tick
        let ψ := if ← checkElimM tick q n inner { output := ψ } budget maxRows then ψ else χ
        pure (some ({ output := ψ } :: cert))
      | .declined _ => pure none

end CertRef

/-- The certificate and the number of ticks, of the producer and of the reference. -/
private def certRuns (n : Nat) (qs : List Quantifier) (φ : Formula) (maxRows : Nat) :
    Option (List Proposal) × Nat × Option (List Proposal) × Nat :=
  let a := Id.run ((produceM (m := StateM Nat) (modify (· + 1)) n qs φ {} maxRows).run 0)
  let b := Id.run ((CertRef.produceM (m := StateM Nat) (modify (· + 1)) n qs φ {} maxRows).run 0)
  (a.1, a.2, b.1, b.2)
#guard [(3, [ex], quad, 100000), (0, [all, all], .atom sq .ge, 100000),
    (0, [all, all], .atom sq .gt, 100000), (1, [ex], unitRecip, 0), (1, [ex], unitRecip, 100000),
    (0, [ex, all, ex], .atom [([1, 0, 1], 1), ([0, 1, 0], -1)] .lt, 100000), (0, [], .tt, 0),
    (1, [ex, ex], .atom [([0, 2, 0], 1)] .ge, 3)].all fun (n, qs, φ, rows) =>
  let (a, ta, b, tb) := certRuns n qs φ rows
  a.map (·.map (·.output)) == b.map (·.map (·.output)) && ta == tb

-- Long inputs to the list builders and prefix drivers, which run at constant native stack.
private def deep : Nat := 1000000
private def deepAtoms : List Formula := List.replicate deep (.atom [([1], 1)] .gt)
#guard match mkOrList deepAtoms with | .or .. => true | _ => false
#guard match conj deepAtoms with | .and .. => true | _ => false
#guard match Simplify.join true deepAtoms with | .and .. => true | _ => false
#guard Kernel.blocks (List.replicate deep ex) == [(ex, deep)]
#guard (Kernel.blocks ((List.range deep).map fun i => if i % 2 = 0 then ex else all)).length == deep
-- A million test points at `-∞` for one atom and for two.
private def negInfPts : List TestPoint := List.replicate deep ⟨.tt, .negInf⟩
#guard match Kernel.disjuncts 0 (.atom [([1], 1)] .gt) {} negInfPts 0 0 with
  | .success ds => ds.length == deep
  | _ => false
private def twoAtoms : Formula := .and (.atom [([1], 1)] .gt) (.atom [([1], 1), ([0], 1)] .lt)
#guard match Kernel.disjuncts 0 twoAtoms {} negInfPts 0 0 with
  | .success ds => ds.length == deep
  | _ => false
#guard match Id.run ((disjunctsM (m := StateM Nat) (modify (· + 1)) 0 twoAtoms {} negInfPts 0 0).run 0)
    with
  | (.success ds, t) => ds.length == deep && t == deep
  | _ => false
-- A prefix of 100000 alternating blocks over `true`, also through the public API.
private def longLen : Nat := 100000
private def longQs : List Quantifier := (List.range longLen).map fun i => if i % 2 = 0 then ex else all
#guard match Kernel.qeAux 0 longQs .tt {} with | .success .tt => true | _ => false
#guard match Id.run ((qeAuxM (m := StateM Nat) (modify (· + 1)) 0 longQs .tt {}).run 0) with
  | (.success .tt, _) => true
  | _ => false
private def longPrenex : (k n : Nat) → Prenex n
  | 0, _ => .matrix .tt
  | k + 1, _ => .quant (if k % 2 = 0 then ex else all) (longPrenex k _)
#guard (kernelParts (longPrenex longLen 0)).1.length == longLen
#guard match qe (longPrenex longLen 0) {} with | .success ψ => ψ.evalRat Fin.elim0 | _ => false
#guard (Kernel.checkPrefix 0 longQs .tt (List.replicate longLen { output := .tt })).isSome
#guard match Kernel.checkSteps 0 longQs .tt (List.replicate longLen { output := .tt }) {} 100000 with
  | .ok .tt => true
  | _ => false
#guard (Id.run (checkPrefixM (pure ()) 0 longQs .tt (List.replicate longLen { output := .tt }))).isSome
#guard (produce 0 longQs .tt).map List.length == some longLen

-- Deep formulas through the tree walks, which hold their pending work on lists.
private def leaf : Formula := .atom [([1], 1)] .gt
private def leftAnd : Formula := (List.range deep).foldl (fun φ _ => .and φ leaf) leaf
private def rightOr : Formula := (List.range deep).foldl (fun φ _ => .or leaf φ) leaf
private def leftOr : Formula := (List.range deep).foldl (fun φ _ => .or φ leaf) leaf
private def nots : Formula := (List.range deep).foldl (fun φ _ => .not φ) leaf
#guard Formula.nodeCount leftAnd == 2 * deep + 1 && Formula.nodeCount rightOr == 2 * deep + 1
#guard Formula.termCount leftAnd == deep + 1 && Formula.termCount nots == 1
-- The size walks on a small formula: six nodes, five terms; constants and an atom with no
-- terms contribute nodes but no terms.
private def sizeSmall : Formula := .and (.atom [([2], 1), ([1], -3), ([0], 2)] .le)
  (.not (.iff .tt (.atom [([1], 1), ([0], 1)] .eq)))
/-- info: (6, 5) -/
#guard_msgs in #eval (Formula.nodeCount sizeSmall, Formula.termCount sizeSmall)
/-- info: (1, 0) -/
#guard_msgs in #eval (Formula.nodeCount .ff, Formula.termCount .ff)
/-- info: (2, 0) -/
#guard_msgs in #eval (Formula.nodeCount (.not (.atom [] .eq)), Formula.termCount (.not (.atom [] .eq)))
-- `Formula.swap j k` exchanges exponent entries `j` and `k` in every atom, in either argument
-- order; `Formula.swapTo` is that exchange, or nothing when `j = k`.
private def swapIn : Formula := .and (.atom [([1, 2, 3], 4), ([0, 1, 0], -1)] .lt)
  (.not (.iff .tt (.or .ff (.atom [([2, 0, 1], 1)] .eq))))
private def swapOut : Formula := .and (.atom [([3, 2, 1], 4), ([0, 1, 0], -1)] .lt)
  (.not (.iff .tt (.or .ff (.atom [([1, 0, 2], 1)] .eq))))
private def swapRun₁ : Formula := Formula.swap 0 2 swapIn
#guard swapRun₁ == swapOut
example : swapRun₁ = swapOut := by decide
private def swapRun₂ : Formula := Formula.swap 2 0 swapIn
#guard swapRun₂ == swapOut
example : swapRun₂ = swapOut := by decide
private def swapRun₃ : Formula := Formula.swap 1 1 swapIn
#guard swapRun₃ == swapIn
example : swapRun₃ = swapIn := by decide
private def swapToRun₁ : Formula := Formula.swapTo 0 2 swapIn
#guard swapToRun₁ == swapOut
example : swapToRun₁ = swapOut := by decide
private def swapToRun₂ : Formula := Formula.swapTo 2 2 swapIn
#guard swapToRun₂ == swapIn
example : swapToRun₂ = swapIn := by decide
private def swapToOut₃ : Formula := .atom [([0, 1], 2), ([1, 0], 1)] .gt
private def swapToRun₃ : Formula := Formula.swapTo 1 0 (.atom [([1, 0], 2), ([0, 1], 1)] .gt)
#guard swapToRun₃ == swapToOut₃
example : swapToRun₃ = swapToOut₃ := by decide
#guard (Formula.polys leftAnd).length == deep + 1 && (Formula.polys rightOr).length == deep + 1
#guard Formula.lastDegree 0 leftAnd == 1 && Formula.lastDegree 0 rightOr == 1
#guard Formula.nodeCount (Formula.normalizeAtoms leftAnd) == 2 * deep + 1
#guard Formula.nodeCount (Formula.normalizeAtoms rightOr) == 2 * deep + 1
#guard signEval (fun _ => 1) leftAnd && signEval (fun _ => 1) rightOr && !signEval (fun _ => -1) leftOr
#guard signEval (fun _ => 1) nots == (deep % 2 == 0)
#guard (disjuncts leftOr).length == deep + 1 && (disjuncts rightOr).length == deep + 1
#guard (conjuncts leftAnd).length == deep + 1
-- On small formulas: a sign per polynomial, all signs zero, and a disjunction that fails.
/-- info: [true, true, false] -/
#guard_msgs in #eval [signEval (fun q => if q == p₀ then 1 else -1) (.and a₀ (.or (.atom p₁ .lt) .ff)),
  signEval (fun _ => 0) (.iff (.atom p₀ .ge) (.atom p₀ .le)),
  signEval (fun _ => 0) (.or (.atom p₀ .gt) (.not (.atom p₀ .eq)))]
#guard Formula.cmp leftAnd leftAnd == .eq && Formula.cmp rightOr rightOr == .eq
/-- info: Ordering.lt -/
#guard_msgs in #eval Formula.cmp leftAnd (.and leftAnd .tt)
-- Atoms of one polynomial order by comparison (`>` after `<`), different constructors by
-- constructor (`⊤` before `¬`).
/-- info: [Ordering.gt, Ordering.lt] -/
#guard_msgs in #eval [Formula.cmp a₀ a₁, Formula.cmp .tt (.not a₀)]
#guard (modifyAt (fun _ => some .tt) (List.replicate deep 0) nots).map Formula.nodeCount == some (deep + 1)
#guard match modifyC (withCounts fun _ => some .tt) (List.replicate deep 0) nots with
  | .done ψ oN _ nN _ => Formula.nodeCount ψ == deep + 1 && oN == 1 && nN == 1
  | .fail => false
#guard (Order.orderBy 0 longLen [] [] fun _ => 0).length == longLen + 1

-- Deep formulas through the syntax rebuilds, which hold their pending work on lists.
private def alt : Formula := (List.range deep).foldl (fun φ i =>
  let a : Formula := .atom [([i + 2], 1)] .gt
  if i % 2 == 0 then .and φ a else .or φ a) leaf
#guard Formula.nodeCount (Formula.swap 0 1 leftAnd) == 2 * deep + 1
#guard Formula.nodeCount (Gauss.truncate 1 leftAnd) == 2 * deep + 1
#guard Formula.nodeCount (Gauss.substFormula 1 1 [([0], 1)] leftAnd) == 2 * deep + 1
#guard Formula.nodeCount (Gauss.substKeep 1 1 [([0], 1)] rightOr) == 2 * deep + 1
#guard Formula.nodeCount (substitute 1 .negInf leftAnd) == 2 * deep + 1
#guard Formula.nodeCount (eliminateAt 1 (testPoints 1 leftAnd) leftAnd) == 2 * deep + 1
#guard Kernel.disjuncts 1 leftAnd { maxNodes := 10 * deep, maxTerms := 10 * deep }
  (Kernel.elimSet 1 leftAnd) 0 0 matches .success _
#guard Formula.nodeCount (nnf false leftAnd) == 2 * deep + 1 && Formula.nodeCount (nnf true nots) == 1
#guard Formula.nodeCount (Formula.simplify alt) == 2 * deep + 1
#guard Formula.simplify leftAnd == Formula.simplify leaf
#guard Formula.nodeCount (simplify alt) == 2 * deep + 1 && simplify leftOr == leaf
private def wide : Formula := .or ((List.range deep).foldl (fun φ i =>
  .and φ (.atom [([1], 1), ([0], Int.ofNat i + 1)] .gt)) leaf) (.atom [([0, 1], 1)] .gt)
#guard Formula.nodeCount (Formula.simplify wide) == 2 * deep + 3
#guard Kernel.disjuncts 1 nots { maxNodes := 10 * deep, maxTerms := 10 * deep }
  [⟨.tt, .negInf⟩] 0 0 matches .success [_]
#guard Kernel.evalClosed leftAnd && Kernel.evalClosed nots == (deep % 2 == 0)
#guard signEquivImpl leftAnd leaf 100 && !signEquivImpl nots (.not leaf) 100 == (deep % 2 == 0)
private def gaussDeep : Formula :=
  (List.range deep).foldl (fun φ _ => .and φ (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)) gaussB₁
#guard (Gauss.batch 3 [0, 0] gaussDeep).map Formula.nodeCount == some (2 * deep + 6)
private def treeNots : Kernel.Tree := (List.range deep).foldl (fun t _ => .not t) (.body .tt)
private def treeAnd : Kernel.Tree :=
  (List.range deep).foldl (fun t _ => .and t (.body .tt)) (.quant ex (.body (.atom [([1], 1)] .gt)))
#guard treeNots.nodeCount == deep + 1 && treeAnd.nodeCount == 2 * deep + 2
#guard Kernel.decideTree treeNots == some (deep % 2 == 0) && Kernel.decideTree treeAnd == some true
#guard Kernel.nested 0 treeAnd matches .success .tt
#guard Id.run (nestedLoop (pure ()) {} [.visit 0 treeAnd] []) matches .success .tt

/-! # Moderate-size eliminations

`SPEC/testing.md` §"Profile sizes" states its ranges for polynomial degrees and matrix
dimensions; the measure here is the matrix. SPEC §"Complexity and Phase 4" bounds one
elimination's expanded size by `L' ≤ C*(6m+1)*(L+1)`, quadratic in the input size `L`, and,
when every coefficient has degree at most `d` in a remaining coordinate, the output atoms'
degree in it by the conservative `6d`; both are upper bounds, not predictions. Because each
later elimination needs degree at most two in its variable, these cases stop at four distinct
quadratic atoms over three parameters and at three alternating quantifiers over atoms linear
in the outer variables; larger growth cases belong to the `local` oracle campaign. Each expected value is a closed form
derived by hand and checked at a grid of rational samples, or a closed truth value. -/

-- `∃ x, x² ≤ a ∧ x² ≤ b ∧ x² ≥ c ∧ x² + x + 1 > 0`: four distinct quadratic atoms, the last
-- always positive. With `t = x²` ranging over `[0, ∞)` this asks for `t` in
-- `[max c 0, min a b]`, nonempty exactly when `a, b ≥ 0` and `a, b ≥ c`.
private def boxSq : Formula :=
  .and (.atom [([0, 0, 0, 2], 1), ([1, 0, 0, 0], -1)] .le)
    (.and (.atom [([0, 0, 0, 2], 1), ([0, 1, 0, 0], -1)] .le)
      (.and (.atom [([0, 0, 0, 2], 1), ([0, 0, 1, 0], -1)] .ge)
        (.atom [([0, 0, 0, 2], 1), ([0, 0, 0, 1], 1), ([0, 0, 0, 0], 1)] .gt)))
private def boxSqHolds (a b c : Rat) : Bool := 0 ≤ a && 0 ≤ b && c ≤ a && c ≤ b
private def grid₃ (as bs cs : List Rat) : List (List Rat) :=
  as.flatMap fun a => bs.flatMap fun b => cs.map fun c => [a, b, c]
#guard match Kernel.qe 3 [ex] boxSq with
  | .success ψ => (grid₃ [-1, 0, 1, 2] [-1, 0, 1 / 2, 2] [-2, 0, 1, 3]).all fun s =>
      ψ.evalRat s == boxSqHolds s[0]! s[1]! s[2]!
  | .residual .. => false
-- `∃ y, ∀ x, a*x² + b*x + c ≥ y` with `a, b, c` free: the quadratic is bounded below exactly
-- when `a > 0`, or `a = b = 0`.
private def boundedBelow : Formula :=
  .atom [([1, 0, 0, 0, 2], 1), ([0, 1, 0, 0, 1], 1), ([0, 0, 1, 0, 0], 1), ([0, 0, 0, 1, 0], -1)] .ge
#guard match Kernel.qe 3 [ex, all] boundedBelow with
  | .success ψ => (grid₃ [-1, 0, 1 / 2, 2] [-1, 0, 3] [-2, 0, 5]).all fun s =>
      ψ.evalRat s == (0 < s[0]! || (s[0]! == 0 && s[1]! == 0))
  | .residual .. => false
-- Continuity of `x²` at `0` in three alternating quantifiers:
-- `∀ ε, ∃ δ, ∀ x, ε > 0 → δ > 0 ∧ (x² < δ → x² < ε)` holds (`δ = ε`); with `∃ δ` outermost it
-- fails, since `x² = δ/2` and `ε = δ/2` refute every `δ > 0`.
private def continuity (e d : List Nat) : Formula :=
  .or (.atom [(e, 1)] .le) (.and (.atom [(d, 1)] .gt)
    (.or (.atom [([0, 0, 2], 1), (d, -1)] .ge) (.atom [([0, 0, 2], 1), (e, -1)] .lt)))
/-- info: some true -/
#guard_msgs in #eval Kernel.decide? [all, ex, all] (continuity [1, 0, 0] [0, 1, 0])
/-- info: some false -/
#guard_msgs in #eval Kernel.decide? [ex, all, all] (continuity [0, 1, 0] [1, 0, 0])

end Hex.VirtualSubst.Conformance
