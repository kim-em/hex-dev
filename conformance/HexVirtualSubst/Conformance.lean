/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexVirtualSubst
public import HexVirtualSubst

/-!
Oracle: none for core. Emitted fixtures (`EmitFixtures.lean`) are checked by
pinned Z3 in `scripts/oracle/virtual_subst_z3.py`, by Redlog (REDUCE `rlqe`) in
`scripts/oracle/virtual_subst_redlog.py` and by the exported AFP
`Virtual_Substitution` code in `scripts/oracle/virtual_subst_isabelle.py`, all
mode `if_available` in `ci`; the Redlog and Isabelle legs are `required` under
`--profile local`.
Mode: core is always enabled.

Covered operations: coefficient extraction in the last coordinate, test-point
generation, the finite-root, root-plus-ε and negative-infinity substitution
tables, `Kernel.elim`, `Kernel.elimForall`, `Kernel.qe`, `Kernel.decide?`,
`Kernel.nested`, `Kernel.decideTree`, the certificate checkers `Kernel.checkElim`,
`Kernel.checkPrefix` and `Kernel.decideCert` with the reference producer and
rewrite traces, the refutation checkers `Kernel.checkRefute`,
`Kernel.proveForall` and `Kernel.refuteSentence` with their producer, and
the public `elim` and `qe` wrappers.

Covered properties: closed decisions of the four SPEC acceptance examples;
parameterized exact outputs agree with hand-derived closed forms at rational
samples (both signs of a symbolic leading coefficient, all three discriminant
signs, `a = b = c = 0`); every comparison at all three point kinds, both
through `decide?` and through `substitute` directly; the
syntactic test-point bound `6*m + 1`; residuals retain the unchanged input;
produced certificates are accepted and the checker rejects an omitted
disjunct, a weakened or reversed comparison, a wrong arity, a stale input, a
wrong certificate length, and an exceeded replay budget; traces reject forged
scaling and guard identities, absent guards, and guards from a sibling
disjunct; refutations reject missing strictness, wrong squares, sign-compatible
clashes, `≠` premises, and unfinished branches.

Covered edge cases: identically zero polynomials, absent (vacuous) binders,
linear and constant degenerations, coincident roots (`D = 0`), irrational roots,
equality just right of a root, a root's own polynomial right of it,
unnormalized atoms, nonconstant radicals, strict versus non-strict boundaries, quantifier
alternation, degree refusal, malformed arity, and each budget dimension.
-/

namespace Hex.VirtualSubst.Conformance

open Hex.RealFormula

/-! # Coefficients and test points -/

-- `y*x² + 3*x - y`, with `x` the last of two coordinates.
private def p : ListPoly := [([1, 2], 1), ([0, 1], 3), ([1, 0], -1)]

/-- info: { a := [([1], 1)], b := [([0], 3)], c := [([1], -1)] } -/
#guard_msgs in #eval ListPoly.quadratic 1 p
#guard ListPoly.lastDegree 1 p == 2
#guard ListPoly.lastDegree 1 [([3, 0], 5)] == 0
#guard ListPoly.coeff 1 1 [] == []
-- Repeated exponents are combined, and cancellation removes the term.
#guard ListPoly.coeff 1 0 [([1, 0], 1), ([1, 0], -1)] == []

-- One quadratic atom with symbolic leading coefficient: −∞, two quadratic roots and
-- their ε-shifts, and a linear root and its ε-shift.
#guard (testPoints 1 (.atom p .eq)).length == 7
-- A constant leading coefficient and a zero discriminant give one repeated root.
#guard (testPoints 1 (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .eq)).length == 3
-- Repeated atoms contribute their boundaries once; `m` distinct atoms give at most `6m+1`.
#guard (testPoints 1 (.and (.atom p .eq) (.not (.atom p .lt)))).length == 7
#guard let φ : Formula := .and (.atom p .eq) (.atom [([0, 1], 1), ([1, 0], 1)] .lt)
  (testPoints 1 φ).length ≤ 6 * 2 + 1
-- `pointBound` counts the symbolic atom's points exactly. It bounds the repeated
-- root of a nonconstant coefficient by four without its discriminant, and drops
-- the linear points under a nonzero constant leading coefficient.
#guard Kernel.pointBound false 1 (.atom p .gt) == 7
#guard Kernel.pointBound false 1 (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .gt) == 5
#guard Kernel.pointBound false 1 (.atom [([2, 0], 1), ([0, 0], -2)] .gt) ==
  (testPoints 1 (.atom [([2, 0], 1), ([0, 0], -2)] .gt)).length
-- `ListPoly.distinct` keeps one copy of each polynomial, in `ListPoly.cmp` order;
-- feasibility reads degrees and the point bound from it.
#guard ListPoly.distinct [p, [([0, 1], 1)], p, [([0, 1], 1)]] == [[([0, 1], 1)], p]
#guard ListPoly.distinct [] == []
#guard Kernel.degreeAt 1 (ListPoly.distinct (Formula.polys (.and (.atom p .eq) (.atom p .lt)))) ==
  Formula.lastDegree 1 (.and (.atom p .eq) (.atom p .lt))
-- An equation whose coefficient `3` of `y` is a nonzero constant restricts the
-- elimination set to its roots: two quadratic roots and the linear root, without
-- `−∞` or the intervals to their right.
#guard Kernel.nonvanishing 1 p
#guard Kernel.elimSet 1 (.and (.atom p .eq) (.atom [([0, 1], 1)] .gt)) == Kernel.rootPoints 1 p
#guard (Kernel.rootPoints 1 p).length == 3
#guard Kernel.pointBound false 1 (.atom p .eq) == 3
-- Under `∀` the matrix `p ≠ 0 ∨ y > 0` has the counterexample matrix `p = 0 ∧ y ≤ 0`,
-- whose equation restricts the set.
#guard Kernel.pointBound true 1 (.or (.atom p .ne) (.atom [([0, 1], 1)] .gt)) == 3
-- `∀ x, x² - a ≠ 0 ∨ x ≥ 0` holds exactly when `a ≤ 0`, from the two roots alone.
#guard Kernel.decide? [.forallReal] (.or (.atom [([2], 1), ([0], 4)] .ne) (.atom [([1], 1)] .ge))
  { maxSteps := 2 } == some true
#guard Kernel.decide? [.forallReal] (.or (.atom [([2], 1), ([0], -4)] .ne) (.atom [([1], 1)] .ge))
  { maxSteps := 2 } == some false
-- `∃ x, a x² + b x + 1 = 0` at `(a, b) = (0, 1), (1, 2)` and not at `(0, 0), (1, 1)`.
#guard [(0, 1), (1, 2), (0, 0), (1, 1)].map (fun (a, b) =>
    Kernel.decide? [.existsReal] (.atom [([2], a), ([1], b), ([0], 1)] .eq) { maxSteps := 3 }) ==
  [some true, some true, some false, some false]
-- `x*y - x = 0` vanishes identically in `y` at `x = 0`, so the full set is used.
#guard !Kernel.nonvanishing 1 [([1, 1], 1), ([1, 0], -1)]
#guard Kernel.elimSet 1 (.atom [([1, 1], 1), ([1, 0], -1)] .eq) ==
  testPoints 1 (.atom [([1, 1], 1), ([1, 0], -1)] .eq)
-- The disjuncts are built atom by atom, and stop at the first over the budget.
#guard Kernel.disjuncts 1 (.atom p .eq) { maxTerms := 1 } (testPoints 1 (.atom p .eq)) 0 0 ==
  .declined .termBudget
#guard (Kernel.substituteWithin 1 .negInf 1000 (.atom p .gt) 0).map (·.1) ==
  some (substitute 1 .negInf (.atom p .gt))
#guard Kernel.substituteWithin 1 .negInf 0 (.atom p .gt) 0 == none

/-! # Closed decisions -/

private def ex := Quantifier.existsReal
private def all := Quantifier.forallReal

-- SPEC example 1: `∀ x y, x² + y² ≥ 2xy`, and the strict version is false.
private def sq : ListPoly := [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)]
#guard Kernel.decide? [all, all] (.atom sq .ge) == some true
#guard Kernel.decide? [all, all] (.atom sq .gt) == some false
-- SPEC example 3: `∀ ε, ε > 0 → ∃ δ, δ > 0 ∧ 2δ < ε`.
private def eps : Formula :=
  .or (.not (.atom [([1, 0], 1)] .gt)) (.and (.atom [([0, 1], 1)] .gt)
    (.atom [([0, 1], 2), ([1, 0], -1)] .lt))
#guard Kernel.decide? [all, ex] eps == some true
-- SPEC example 4: `∃ x, x³ = 2` exceeds the quadratic core.
#guard Kernel.decide? [ex] (.atom [([3], 1), ([0], -2)] .eq) == none
-- `∀ y, ∃ x, (x = 0 ↔ y³ = 0)`: the constant operands of the substituted biconditionals
-- fold, so the cubic is never eliminated.
#guard Kernel.decide? [all, ex] (.iff (.atom [([0, 1], 1)] .eq) (.atom [([3, 0], 1)] .eq)) ==
  some true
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
#guard Kernel.decide? [ex, ex] (.not (.iff (.atom [([1, 0], 1)] .ne)
    (.or (.atom [([1, 0], 1)] .ne) (.atom [([3, 0], 1)] .eq)))) == some true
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

-- Every comparison at a finite (here irrational) root: `x² - 2`.
private def two : ListPoly := [([2], 1), ([0], -2)]
#guard [Cmp.eq, .ne, .lt, .le, .gt, .ge].map (fun c => Kernel.decide? [ex] (.atom two c)) ==
  [some true, some true, some true, some true, some true, some true]
-- `x² + 1`: only `≠`, `>` and `≥` are satisfiable.
private def pos : ListPoly := [([2], 1), ([0], 1)]
#guard [Cmp.eq, .ne, .lt, .le, .gt, .ge].map (fun c => Kernel.decide? [ex] (.atom pos c)) ==
  [some false, some true, some false, some false, some true, some true]
-- Root plus ε: `x² = 0 ∧ x > 0` is false (equality needs every derivative to vanish),
-- while `x² > 0 ∧ x > 0` is witnessed only right of the double root.
#guard Kernel.decide? [ex] (.and (.atom [([2], 1)] .eq) (.atom [([1], 1)] .gt)) == some false
#guard Kernel.decide? [ex] (.and (.atom [([2], 1)] .gt) (.atom [([1], 1)] .gt)) == some true
#guard Kernel.decide? [ex] (.and (.atom [([1], 1)] .gt) (.atom [([1], 1), ([0], -1)] .lt)) ==
  some true
#guard Kernel.decide? [ex] (.and (.atom [([1], 1)] .gt) (.atom [([1], 1)] .le)) == some false
-- Negative infinity: `x < -5 ∧ x² - 2 > 0`, and `x ≤ -5 ∧ x ≥ 0` is false.
#guard Kernel.decide? [ex] (.and (.atom [([1], 1), ([0], 5)] .lt) (.atom two .gt)) == some true
#guard Kernel.decide? [ex] (.and (.atom [([1], 1), ([0], 5)] .le) (.atom [([1], 1)] .ge)) ==
  some false
-- Identically zero polynomials.
#guard Kernel.decide? [ex] (.atom [] .eq) == some true
#guard Kernel.decide? [ex] (.atom [] .lt) == some false
-- Alternation: `∀ x ∃ y, y > x` holds; `∃ y ∀ x, y > x` does not.
#guard Kernel.decide? [all, ex] (.atom [([0, 1], 1), ([1, 0], -1)] .gt) == some true
#guard Kernel.decide? [ex, all] (.atom [([1, 0], 1), ([0, 1], -1)] .gt) == some false

-- Atoms are normalized before the degree check: `x³ - x³ + x > 0`.
#guard Kernel.decide? [ex] (.atom [([3], 1), ([3], -1), ([1], 1)] .gt) == some true
-- A nonconstant radical: `∀ b ∃ x, x² + b*x - 1 = 0`, also checked by the kernel.
private def unitRoot : Formula := .atom [([0, 2], 1), ([1, 1], 1), ([0, 0], -1)] .eq
#guard Kernel.decide? [all, ex] unitRoot == some true
example : Kernel.decide? [all, ex] unitRoot = some true := by decide +kernel

/-! # Substitution at each point kind -/

-- The six comparisons of `x` at the root `0`, at `0 + ε`, and at `−∞`.
private def zero : Root := ⟨[], [], [([], 1)], [], [], []⟩
private def atPoint (t : Point) : List Bool :=
  [Cmp.eq, .ne, .lt, .le, .gt, .ge].map fun c => (substitute 0 t (.atom [([1], 1)] c)).evalRat []
#guard atPoint (.root zero) == [true, false, false, true, false, true]
#guard atPoint (.eps zero) == [false, true, false, false, true, true]
#guard atPoint .negInf == [false, true, true, true, false, false]
-- A root's own polynomial is nonzero just right of it, even before its guard is applied.
#guard (substitute 0 (.eps { zero with src := [([1], 1)] }) (.atom [([1], 1)] .eq)) == .ff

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

-- Example 3's inner existential alone eliminates to `ε > 0`.
private def delta : Formula := .and (.atom [([0, 1], 1)] .gt) (.atom [([0, 1], 2), ([1, 0], -1)] .lt)
#guard [(-1 : Rat), 0, 1 / 3, 5].all fun e => elimAt 1 delta [e] == some (decide (0 < e))

-- Symbolic leading coefficient of either sign: `∃ x, a*x > 1` iff `a ≠ 0`.
private def lin : Formula := .atom [([1, 1], 1), ([0, 0], -1)] .gt
#guard [(-2 : Rat), 0, 3].all fun a => elimAt 1 lin [a] == some (a != 0)

-- `∃ x, y*x = 1` is exactly `y ≠ 0`, so `∀ y, y = 0 ∨ ∃ x, y*x = 1` decides.
private def recip : Formula := .atom [([1, 1], 1), ([0, 0], -1)] .eq
#guard Kernel.elim 1 recip == .success (.atom [([1], 1)] .ne)
#guard Kernel.decide? [all, ex] (.or (.atom [([1, 0], 1)] .eq) recip) == some true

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
#guard Kernel.decideTree (.quant all (.iff sqrtEx nonneg)) == some true
#guard Kernel.decideTree (.quant all (.and (.or (.not sqrtEx) nonneg) (.or (.not nonneg) sqrtEx))) ==
  some true
#guard Kernel.decideTree (.quant all (.iff sqrtEx (.not nonneg))) == some false
#guard (Kernel.Tree.iff sqrtEx nonneg).nodeCount == sqrtEx.nodeCount + nonneg.nodeCount + 1
-- A leaf of the wrong arity, and a cubic leaf, are declined.
#guard Kernel.decideTree (.quant ex (.body (.atom [([1, 0], 1)] .eq))) == none
#guard Kernel.nested 0 (.quant ex (.body (.atom [([3], 1), ([0], -2)] .eq))) matches
  .declined (.degreeExceeded 0 3 2)

/-! # Gauss pivots -/

-- `∃ x₁, x₁ = x₀ ∧ x₁³ > 2` is `x₀³ > 2`: a pivot lifts the degree bound.
#guard Kernel.elim 1 (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq)
  (.atom [([0, 3], 1), ([0, 0], -2)] .gt)) == .success (.atom [([3], 1), ([0], -2)] .gt)
-- `∃ x, -2x + y = 0 ∧ x²y < 5`, scaled by `(-2)² > 0`.
#guard Kernel.elim 1 (.and (.atom [([0, 1], -2), ([1, 0], 1)] .eq)
  (.atom [([1, 2], 1), ([0, 0], -5)] .lt)) == .success (.atom [([3], 1), ([0], -20)] .lt)
-- `∃ x, 2x = 1 ∧ x⁷ > 1` is false.
#guard Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt)) ==
  .success .ff
-- Above the work cap the pivot is skipped, and the decline names the refused pivot.
#guard Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt))
  { maxTerms := 2 } == .declined (.pivotBudget 0 7)
-- A pivot refused only for the size of its result also declines as `pivotBudget`.
#guard Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt))
  { maxNodes := 0 } == .declined (.pivotBudget 0 7)
-- Without Gauss elimination (`maxSteps = 0`) no pivot was refused: the degree bound applies.
#guard Kernel.elim 0 (.and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt))
  { maxSteps := 0 } == .declined (.degreeExceeded 0 7 2)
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
#guard Kernel.elim 2 (.and (.atom [([0, 0, 1], -2), ([1, 0, 0], 1), ([0, 1, 0], 1)] .eq)
  (.atom [([0, 0, 3], 1), ([0, 0, 0], -1)] .gt)) ==
  .success (.atom [([3, 0], 1), ([2, 1], 3), ([1, 2], 3), ([0, 3], 1), ([0, 0], -8)] .gt)
-- An equation reaches the top level through a negated disjunction, but not
-- through a disjunction.
#guard Kernel.elim 1 (.not (.or (.atom [([0, 1], 1), ([1, 0], -1)] .ne) (.atom [([0, 3], 1)] .le))) ==
  .success (.atom [([3], 1)] .gt)
#guard Kernel.elim 1 (.or (.atom [([0, 1], 1), ([1, 0], -1)] .eq) (.atom [([0, 3], 1)] .gt)) ==
  .declined (.degreeExceeded 1 3 2)
-- A pivot whose result is over the node budget gives way to a later one.
#guard Kernel.elim 1 (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq)
  (.and (.atom [([0, 1], 1)] .eq) (.atom [([0, 3], 1)] .gt))) { maxNodes := 1 } == .success .ff
-- Sparse high powers: `x = 0` substitutes into `x⁵⁰⁰⁰⁰⁰` by repeated squaring,
-- and the estimate for `x = y + z` against `x^(10¹²)` is capped, not expanded.
#guard Kernel.elim 0 (.and (.atom [([1], 1)] .eq) (.atom [([500000], 1)] .eq)) == .success .tt
#guard Kernel.elim 2 (.and (.atom [([0, 0, 1], 1), ([1, 0, 0], -1), ([0, 1, 0], -1)] .eq)
  (.atom [([0, 0, 1000000000000], 1)] .gt)) == .declined (.pivotBudget 2 1000000000000)
-- The same in kernel replay, and `x = 0` against `x^(10¹²) + 1 > 0`, whose
-- scaling powers of the unit `b = 1` the kernel must not hand to `Nat.pow`.
example : Kernel.elim 0 (.and (.atom [([1], 1)] .eq) (.atom [([500000], 1)] .eq)) = .success .tt := by
  decide +kernel
example : Kernel.elim 2 (.and (.atom [([0, 0, 1], 1), ([1, 0, 0], -1), ([0, 1, 0], -1)] .eq)
    (.atom [([0, 0, 1000000000000], 1)] .gt)) =
    .declined (.pivotBudget 2 1000000000000) := by
  decide +kernel
example : Kernel.elim 0 (.and (.atom [([1], 1)] .eq)
    (.atom [([1000000000000], 1), ([0], 1)] .gt)) = .success .tt := by
  decide +kernel
-- Under `∀`, the size check on a pivot's result includes the outer negation,
-- so an oversized first pivot gives way to a later one.
#guard Kernel.elimForall 1 (.not (.and (.atom [([0, 1], 1), ([1, 0], -1)] .eq)
  (.and (.atom [([0, 1], 1)] .eq) (.atom [([0, 3], 1)] .gt)))) { maxNodes := 5 } == .success .tt
-- A parametric coefficient is not a pivot.
#guard Kernel.elim 1 (.and (.atom [([1, 1], 1), ([0, 0], -1)] .eq) (.atom [([0, 3], 1)] .gt)) ==
  .declined (.degreeExceeded 1 3 2)

/-! # Order within a block -/

/-- `Order.orderBy` with the degrees of `φ`. -/
private def rank (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) : List Nat :=
  Order.orderBy n b slots (Gauss.equations (q == .forallReal) φ) (Formula.lastDegree · φ)

-- `∃ x y, x = 0 ∧ xy³ + y² = 1`: the pivot `x` is eliminated before the
-- innermost `y`, of degree three, and leaves `y² = 1`.
private def pivotOuter : Formula :=
  .and (.atom [([1, 0], 1)] .eq) (.atom [([1, 3], 1), ([0, 2], 1), ([0, 0], -1)] .eq)
#guard Kernel.qe 0 [ex, ex] pivotOuter == .success .tt
#guard Kernel.elim 1 pivotOuter == .declined (.degreeExceeded 1 3 2)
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
#guard rank ex 0 1 [0, 1] pivotOuter == [0, 1]
#guard rank ex 0 1 [0, 1] cubicQuartic == [0, 1]
-- Ties go to the innermost source binder.
#guard rank ex 0 1 [0, 1] (.atom [([2, 0], 1), ([0, 2], 1)] .eq) == [1, 0]
#guard rank ex 0 1 [1, 0] (.atom [([2, 0], 1), ([0, 2], 1)] .eq) == [0, 1]
-- The tie key does not depend on the block's current width.
#guard rank ex 0 1 [2, 3] (.atom [([3, 0], 1), ([0, 3], 1)] .eq) == [1, 0]
-- A declining first candidate gives way to the next, which is reported.
private def cubeSquare : Formula :=
  .and (.atom [([3, 0], 1), ([0, 0], -1)] .gt) (.atom [([0, 2], 1)] .gt)
#guard Kernel.elimFirst ex 1 cubeSquare {} id [0, 1] ==
  .success (1, .atom [([3], 1), ([0], -1)] .gt)
-- When every candidate declines, the first one's reason names its source binder.
#guard Kernel.elimFirst ex 1 cubicQuartic {} (· + 5) [0, 1] == .declined (.degreeExceeded 5 3 2)
-- After the pivot `x` of `∃ x y z, x = 0 ∧ y⁴ + z³ = 1` takes the innermost slot,
-- `z` occupies slot 0, and the residual's reason names its source binder 2.
#guard Kernel.qe 0 [ex, ex, ex] (.and (.atom [([1, 0, 0], 1)] .eq)
    (.atom [([0, 4, 0], 1), ([0, 0, 3], 1), ([0, 0, 0], -1)] .eq)) ==
  .residual [ex, ex] (.atom [([3, 0], 1), ([0, 4], 1), ([0, 0], -1)] .eq) (.degreeExceeded 2 3 2)
-- A candidate whose test points times the matrix size exceed the budget is not
-- attempted; with none left, the step declines with `sizeEstimate`.
#guard Kernel.candidates ex 0 1 [0, 1] (.atom [([2, 0], 1), ([0, 2], 1), ([0, 0], -1)] .eq)
  { maxNodes := 1 } == []
#guard Kernel.qe 0 [ex, ex] (.atom [([2, 0], 1), ([0, 2], 1), ([0, 0], -1)] .eq) { maxNodes := 1 } ==
  .residual [ex, ex] (.atom [([2, 0], 1), ([0, 2], 1), ([0, 0], -1)] .eq) .sizeEstimate
-- Pivots and degrees above two stay candidates whatever the size.
#guard Kernel.candidates ex 0 1 [0, 1] pivotOuter { maxNodes := 1 } == [0, 1]
-- With `reorder` off, a block is eliminated innermost first.
#guard Kernel.qe 0 [ex, ex] pivotOuter { reorder := false } ==
  .residual [ex, ex] pivotOuter (.degreeExceeded 1 3 2)

/-! # Refusals and budgets -/

-- SPEC example 4: `∀ y ∃ x, x³ = y` reports the offending coordinate and degree.
#guard Kernel.elim 1 (.atom [([0, 3], 1), ([1, 0], -1)] .eq) == .declined (.degreeExceeded 1 3 2)
#guard Kernel.qe 0 [all, ex] (.atom [([0, 3], 1), ([1, 0], -1)] .eq) ==
  .residual [all, ex] (.atom [([0, 3], 1), ([1, 0], -1)] .eq) (.degreeExceeded 1 3 2)
-- An exponent list of the wrong length is malformed input.
#guard Kernel.elim 1 (.atom [([1], 1)] .eq) == .declined .malformed
#guard Kernel.elim 0 (.atom two .gt) { maxSteps := 2 } == .declined .stepBudget
-- The equation's two roots are its whole elimination set.
#guard Kernel.elim 0 (.atom two .eq) { maxSteps := 1 } == .declined .stepBudget
#guard (Kernel.elim 0 (.atom two .eq) { maxSteps := 2 }) matches .success _
#guard Kernel.elim 0 (.atom two .eq) { maxNodes := 0 } == .declined .nodeBudget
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
#guard eliminateAt 1 [] shared == .ff
private def sharedCaps : List Bool :=
  [0, 12, 25, 26, 1000].map fun k =>
    Kernel.disjuncts 1 shared { maxTerms := k } (Kernel.elimSet 1 shared) 0 0 matches .success _
#guard sharedCaps == [false, false, false, true, true]
example : sharedCaps = [false, false, false, true, true] := by decide
#guard Kernel.elim 3 quad.not { maxTerms := 1 } == .declined .termBudget
-- The node budget of `∀` applies to the simplified output, after the outer
-- negation: the negated fifteen-node disjunction simplifies to `x² - 4 < 0`.
private def posQuad : Formula := .atom [([0, 2], 1), ([1, 1], 1), ([0, 0], 1)] .gt
#guard match Kernel.elimCore 1 posQuad.not {} with
  | .success ψ => Kernel.elimForall 1 posQuad { maxNodes := Formula.nodeCount ψ } ==
      .success (.atom [([2], 1), ([0], -4)] .lt)
  | .declined _ => false
#guard Kernel.elimForall 1 posQuad { maxNodes := 0 } == .declined .nodeBudget
-- Terms are counted before folding across disjuncts too: at `−∞`, `y*x + 1 > 0`
-- becomes `y < 0 ∨ y = 0`, two terms, even where a false guard folds the
-- disjunct away.
private def yxPlusOne : Formula := .atom [([1, 1], 1), ([0, 0], 1)] .gt
#guard Kernel.disjuncts 1 yxPlusOne { maxTerms := 3 } [⟨.ff, .negInf⟩, ⟨.ff, .negInf⟩] 0 0 ==
  .declined .termBudget
#guard Kernel.disjuncts 1 yxPlusOne { maxTerms := 4 } [⟨.ff, .negInf⟩, ⟨.ff, .negInf⟩] 0 0 ==
  .success [.ff, .ff]
-- A guard's terms are charged even when its disjunct folds to `false`.
private def yPos : Formula := .atom [([1], 1)] .gt
#guard Kernel.disjuncts 1 .ff { maxTerms := 1 } [⟨yPos, .negInf⟩, ⟨yPos, .negInf⟩] 0 0 ==
  .declined .termBudget
#guard Kernel.disjuncts 1 .ff { maxTerms := 2 } [⟨yPos, .negInf⟩, ⟨yPos, .negInf⟩] 0 0 ==
  .success [.ff, .ff]
-- The matrix arity is checked even under an empty prefix.
#guard Kernel.qe 0 [] (.atom [([1], 1)] .gt) == .residual [] (.atom [([1], 1)] .gt) .malformed
#guard Kernel.decide? [] (.atom [([1], 1)] .gt) == none

/-! # Certificates -/

private def out (ψ : Formula) (trace : List Step := []) : Proposal := { output := ψ, trace }

-- The reference producer's output is accepted and no larger than the exact one,
-- which is already simplified.
private def quadCert : List Proposal := (produce 3 [ex] quad).getD []
#guard quadCert.length == 1
#guard Kernel.checkPrefix 3 [ex] quad quadCert |>.isSome
#guard match Kernel.elim 3 quad with
  | .success ψ => quadCert.all (Formula.nodeCount ·.output ≤ Formula.nodeCount ψ)
  | .declined _ => false
#guard (produce 0 [all, all] (.atom sq .ge)).bind (Kernel.decideCert [all, all] (.atom sq .ge))
  == some true
#guard (produce 0 [all, all] (.atom sq .gt)).bind (Kernel.decideCert [all, all] (.atom sq .gt))
  == some false
-- The exact output is itself a certificate.
#guard match Kernel.elim 3 quad with
  | .success ψ => Kernel.checkPrefix 3 [ex] quad [out ψ] == some ψ
  | .declined _ => false
-- `∃ x, y*x = 1` is `y ≠ 0`.
private def unitRecip : Formula := .atom [([1, 1], 1), ([0, 0], -1)] .eq
private def yNe : Formula := .atom [([1], 1)] .ne
#guard Kernel.checkElim ex 1 unitRecip (out yNe)
-- Rejected: an omitted disjunct, a weakened or reversed comparison, a constant.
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
#guard Kernel.checkPrefix 1 [ex] (.atom [([0, 2], 1), ([1, 0], 1)] .eq) [out yNe] == none
#guard Kernel.checkPrefix 1 [ex] unitRecip [] == none
#guard Kernel.checkPrefix 1 [ex] unitRecip [out yNe, out .tt] == none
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
-- Diagnosis of a rejection names the failing coordinate and reason.
#guard Kernel.failure 1 [ex] unitRecip [out (.atom [([1], 1)] .gt)] ==
  some (1, .certificateRejected)
#guard Kernel.failure 1 [ex] unitRecip [out (.and yNe .tt)] (maxRows := 2) ==
  some (1, .replayBudget)
#guard Kernel.failure 1 [ex] unitRecip [out yNe] == none
#guard Kernel.failure 1 [ex] unitRecip [] == some (1, .certificateRejected)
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
#guard (Step.guarded [] [1] [([([1], 1)], [([0], 1)])] []).apply
  (.or (.atom [([1], 1)] .eq) (.atom [([1], 1)] .gt)) == none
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
#guard Kernel.failure 1 [ex] unitRecip [out (.and yNe .tt)] { maxNodes := 2 } (maxRows := 2) ==
  some (1, .certificateRejected)
-- Folding normalizes and evaluates constant atoms; a bad path is rejected.
#guard (Step.fold []).apply (.atom [([0], 1), ([0], -1)] .eq) == some .tt
#guard (Step.fold [1]).apply (.not (.atom [([0], 1)] .eq)) == none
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
#guard replays == [some r₁, some r₁, none, some r₁, none, none, some r₀, some r₃, none]
example : replays = [some r₁, some r₁, none, some r₁, none, none, some r₀, some r₃, none] := by
  decide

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
#guard (produceRefute {} 2 (expand [nnf true belowNeg]) 100).map (Kernel.checkRefute 1 belowNeg)
  == some true
#guard (produceRefute {} 2 (expand [nnf false (.atom sq .ge)]) 100).map
  (Kernel.proveForall 2 (.atom sq .ge)) == some true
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
#guard cubicRef.map (Kernel.proveForall 2 cubicImp) == some true
#guard (cubicRef.map fun | .swap 0 _ => true | _ => false) == some true
-- An exchange index out of range rejects, as does an exchange at arity zero.
#guard (cubicRef.map fun
  | .swap 0 rest => !Kernel.proveForall 2 cubicImp (.swap 2 rest)
  | _ => false) == some true
#guard !Kernel.proveForall 0 .ff (.swap 0 (.leaf (.absurd 0)))
-- The exchange needs valid conjuncts: swapping coordinates 0 and 1 of the short
-- exponent vector in `x = 0` would read it as `1 = 0`, which a constant leaf closes.
#guard Kernel.refute {} 2 [.atom [([1], 1)] .eq] (.leaf (.constant 0)) == false
#guard Kernel.refute {} 2 [.atom [([1], 1)] .eq] (.swap 0 (.leaf (.constant 0))) == false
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
#guard Psatz.monomialCount 200 4 3000 == 3001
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
#guard (Psatz.MinTree.build #[1, 2, 3]).next 3 4 == 3
#guard (Psatz.MinTree.build #[]).next 0 1 == 0
#guard [#[], #[5], #[1, 2, 3], #[4, 0, 7, 2, 2, 9]].all fun ds =>
  let t := Psatz.MinTree.build ds
  (List.range (ds.size + 3)).all fun pos => (List.range 11).all fun bound =>
    t.next pos bound ==
      (((List.range ds.size).filter fun j => pos ≤ j && ds[j]! ≤ bound).head?.getD ds.size)
-- A square family above the column cap is not built: four variables give 6
-- differences and 12 centered differences.
#guard (Psatz.squareFamily 4 [0, 1, 2, 3] {} 2).map List.length == some 18
#guard Psatz.squareFamily 4 [0, 1, 2, 3] { maxColumns := 17 } 2 == none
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

/-! # Public wrappers -/

private def xq : QF 1 := .atom ⟨MvPoly.X 0 * MvPoly.X 0 - MvPoly.C 2, .lt⟩
#guard match elim xq with | .success ψ => ψ.evalRat Fin.elim0 | .declined _ => false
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
#guard Formula.dedup ([] : List Formula) == []

-- Each function with a proved compiled twin, run compiled (`#guard`) and reduced by the
-- kernel (`decide`) on the same input: both paths give the same value.
private def p₀ : ListPoly := [([1], 1)]
private def p₁ : ListPoly := [([2], 1)]
private def p₂ : ListPoly := [([0, 1], 3)]
#guard dedup [p₀, p₁, p₀, p₂, p₁, p₁, p₂, p₀] == [p₁, p₂, p₀]
example : dedup [p₀, p₁, p₀, p₂, p₁, p₁, p₂, p₀] = [p₁, p₂, p₀] := by decide
#guard dedup [p₀, p₀] == [p₀]
#guard dedup [p₀, p₁] == [p₀, p₁]
-- Ascending degree, then descending source binder; equal ranks keep coordinate order.
#guard Order.orderBy 2 2 [5, 5, 3] [] (10 - ·) == [4, 3, 2]
example : Order.orderBy 2 2 [5, 5, 3] [] (10 - ·) = [4, 3, 2] := by decide
#guard Order.orderBy 2 2 [1, 3, 2] [] (fun _ => 0) == [3, 4, 2]
#guard Order.orderBy 2 2 [7, 7, 7] [] (fun _ => 0) == [2, 3, 4]
-- Past the end of `slots` each coordinate ranks by itself.
#guard Order.orderBy 2 2 [0] [] (fun _ => 0) == [4, 3, 2]
example : Order.orderBy 2 2 [0] [] (fun _ => 0) = [4, 3, 2] := by decide
example : Order.orderBy 2 2 [7, 7, 7] [] (fun _ => 0) = [2, 3, 4] := by decide
-- `cmp` order: `p₂ < p₀ < p₁`.
#guard ListPoly.distinct [p₁, p₀, p₂, p₀, p₁, p₂] == [p₂, p₀, p₁]
example : ListPoly.distinct [p₁, p₀, p₂, p₀, p₁, p₂] = [p₂, p₀, p₁] := by decide
#guard ListPoly.distinct [p₂, p₀, p₁] == [p₂, p₀, p₁]
-- Literals over one polynomial merge at its first position; repeated children drop.
private def b₀ : Formula := .not (.atom p₂ .eq)
#guard Simplify.combine true
    [.atom p₀ .ge, .atom p₁ .lt, b₀, .atom p₀ .ne, .atom p₁ .le, b₀] ==
  .and (.atom p₀ .gt) (.and (.atom p₁ .lt) b₀)
example : Simplify.combine true
    [.atom p₀ .ge, .atom p₁ .lt, b₀, .atom p₀ .ne, .atom p₁ .le, b₀] =
  .and (.atom p₀ .gt) (.and (.atom p₁ .lt) b₀) := by decide
#guard Simplify.combine false [.atom p₁ .gt, .atom p₂ .lt, .atom p₀ .eq, .atom p₂ .gt] ==
  .or (.atom p₁ .gt) (.or (.atom p₂ .ne) (.atom p₀ .eq))
example : Simplify.combine false [.atom p₁ .gt, .atom p₂ .lt, .atom p₀ .eq, .atom p₂ .gt] =
  .or (.atom p₁ .gt) (.or (.atom p₂ .ne) (.atom p₀ .eq)) := by decide
#guard Simplify.combine false [.atom p₀ .lt, .atom p₀ .ge] == .tt
-- Above the short-input cutoffs (48 entries, 32 children), on the balanced trees.
private def mono (i : Nat) : ListPoly := [([i + 1], 1)]
#guard ListPoly.distinct ((List.range 30).reverse.flatMap fun i => [mono i, mono i]) ==
  (List.range 30).map mono
example : ListPoly.distinct ((List.range 30).reverse.flatMap fun i => [mono i, mono i]) =
    (List.range 30).map mono := by decide
private def longChain : List Formula :=
  ((List.range 20).reverse.map fun i => .atom (mono i) .ge) ++
    ((List.range 20).reverse.map fun i => .atom (mono i) .ne)
#guard Simplify.combine true longChain ==
  Simplify.join true ((List.range 20).reverse.map fun i => .atom (mono i) .gt)
example : Simplify.combine true longChain =
    Simplify.join true ((List.range 20).reverse.map fun i => .atom (mono i) .gt) := by decide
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
#guard Formula.nodeCount (Formula.simplify (.and (deepIff 300000 0) (deepIff 300000 0))) ==
  599997
-- The same for repeated deep children of a chain, on both sides of the 32-child cutoff of
-- `combine`.
private def deepAlt (k : Nat) : Formula :=
  (List.range k).foldl (fun φ (i : Nat) =>
    let a : Formula := .atom [([1], 1), ([0], -(Int.ofNat i))] .gt
    if i % 2 = 0 then .or φ a else .and φ a) (.atom [([1], 1)] .gt)
#guard Formula.nodeCount (Simplify.combine true [deepAlt 300000, deepAlt 300000]) == 600001
#guard Formula.nodeCount (Simplify.combine true
    ((List.range 33).map (fun i => .atom [([1], 1), ([0], -(Int.ofNat i) - 1000000)] .gt) ++
      [deepAlt 300000, deepAlt 300000])) == 600067
private def sₐ : SignSet := ⟨true, false, false⟩
#guard Simplify.byPosition [(2, p₀, sₐ), (1, p₁, sₐ), (2, p₂, sₐ), (0, p₀, sₐ)] ==
  [(0, p₀, sₐ), (1, p₁, sₐ), (2, p₀, sₐ), (2, p₂, sₐ)]
example : Simplify.byPosition [(2, p₀, sₐ), (1, p₁, sₐ), (2, p₂, sₐ), (0, p₀, sₐ)] =
    [(0, p₀, sₐ), (1, p₁, sₐ), (2, p₀, sₐ), (2, p₂, sₐ)] := by decide
#guard disjuncts (.or (.or a₀ (.or a₁ a₂)) (.and a₀ a₁)) == [a₀, a₁, a₂, .and a₀ a₁]
example : disjuncts (.or (.or a₀ (.or a₁ a₂)) (.and a₀ a₁)) = [a₀, a₁, a₂, .and a₀ a₁] := by
  decide
#guard conjuncts (.and (.and a₀ (.and a₁ a₂)) (.or a₀ a₁)) == [a₀, a₁, a₀, .not a₁, .or a₀ a₁]
example : conjuncts (.and (.and a₀ (.and a₁ a₂)) (.or a₀ a₁)) =
    [a₀, a₁, a₀, .not a₁, .or a₀ a₁] := by decide
-- Simplification passes a chain exposed below a unit up unmaterialized: growing at the
-- back and at the front, two such chains merged, a merge absorbing to `⊤`, literals of one
-- polynomial merged across chains, and a chain under the opposite connective and under `¬`.
private def lit (i : Nat) (c : Cmp := .gt) : Formula := .atom (mono i) c
private def growing (k : Nat) : Formula :=
  (List.range k).foldl (fun c i => .or (.and c .tt) (lit (i + 1))) (lit 0)
private def growingLeft (k : Nat) : Formula :=
  (List.range k).foldl (fun c i => .or (lit (i + 1)) (.and c .tt)) (lit 0)
private def pend (φ ψ : Formula) : Formula := .and (.or φ ψ) .tt
#guard Formula.simplify (growing 12) == Simplify.join false ((List.range 13).map (lit ·))
example : Formula.simplify (growing 12) = Simplify.join false ((List.range 13).map (lit ·)) := by
  decide
#guard Formula.simplify (growingLeft 12) ==
  Simplify.join false ((List.range 13).reverse.map (lit ·))
example : Formula.simplify (growingLeft 12) =
    Simplify.join false ((List.range 13).reverse.map (lit ·)) := by decide
#guard Formula.simplify (.or (pend (lit 0) (lit 1)) (pend (lit 2) (lit 3))) ==
  .or (lit 0) (.or (lit 1) (.or (lit 2) (lit 3)))
example : Formula.simplify (.or (pend (lit 0) (lit 1)) (pend (lit 2) (lit 3))) =
    .or (lit 0) (.or (lit 1) (.or (lit 2) (lit 3))) := by decide
#guard Formula.simplify (.or (pend (lit 0) (lit 1)) (lit 0 .le)) == .tt
example : Formula.simplify (.or (pend (lit 0) (lit 1)) (lit 0 .le)) = .tt := by decide
#guard Formula.simplify (.or (pend (lit 0) (lit 1)) (pend (lit 0 .eq) (lit 2))) ==
  .or (lit 0 .ge) (.or (lit 1) (lit 2))
example : Formula.simplify (.or (pend (lit 0) (lit 1)) (pend (lit 0 .eq) (lit 2))) =
    .or (lit 0 .ge) (.or (lit 1) (lit 2)) := by decide
#guard Formula.simplify (.and (.or (pend (lit 0) (lit 1)) (lit 2)) (lit 3)) ==
  .and (lit 3) (.or (lit 0) (.or (lit 1) (lit 2)))
example : Formula.simplify (.and (.or (pend (lit 0) (lit 1)) (lit 2)) (lit 3)) =
    .and (lit 3) (.or (lit 0) (.or (lit 1) (lit 2))) := by decide
#guard Formula.simplify (.not (.or (pend (lit 0) (lit 1)) (lit 2))) ==
  .and (lit 0 .le) (.and (lit 1 .le) (lit 2 .le))
example : Formula.simplify (.not (.or (pend (lit 0) (lit 1)) (lit 2))) =
    .and (lit 0 .le) (.and (lit 1 .le) (lit 2 .le)) := by decide
-- Merging into a larger pending chain from the front, with a shared polynomial; chains of
-- alternating connectives, each materialized once under its parent; a repeated child.
#guard Formula.simplify (.or (pend (lit 0) (lit 1)) (.and (.or (lit 1 .eq) (.or (lit 2) (lit 3))) .tt)) ==
  .or (lit 0) (.or (lit 1 .ge) (.or (lit 2) (lit 3)))
example : Formula.simplify
    (.or (pend (lit 0) (lit 1)) (.and (.or (lit 1 .eq) (.or (lit 2) (lit 3))) .tt)) =
    .or (lit 0) (.or (lit 1 .ge) (.or (lit 2) (lit 3))) := by decide
#guard Formula.simplify (.or (pend (lit 3) (lit 1)) (.and (.or (lit 0) (.or (lit 1) (lit 2))) .tt)) ==
  .or (lit 3) (.or (lit 1) (.or (lit 0) (lit 2)))
example : Formula.simplify
    (.or (pend (lit 3) (lit 1)) (.and (.or (lit 0) (.or (lit 1) (lit 2))) .tt)) =
    .or (lit 3) (.or (lit 1) (.or (lit 0) (lit 2))) := by decide
private def alternating (k : Nat) : Formula :=
  (List.range k).foldl (fun c i => if i % 2 = 0 then .and c (lit (i + 1)) else .or c (lit (i + 1)))
    (lit 0)
private def alternatingOut : Nat → Formula
  | 0 => lit 0
  | 1 => .and (lit 0) (lit 1)
  | k + 1 => if k % 2 = 0 then .and (lit (k + 1)) (alternatingOut k)
    else .or (lit (k + 1)) (alternatingOut k)
#guard Formula.simplify (alternating 12) == alternatingOut 12
example : Formula.simplify (alternating 12) = alternatingOut 12 := by decide
#guard Formula.simplify (.or (.and (lit 0) (lit 1)) (.or (.and (lit 1) (lit 0)) (.and (lit 0) (lit 1)))) ==
  .or (.and (lit 0) (lit 1)) (.and (lit 1) (lit 0))
example : Formula.simplify
    (.or (.and (lit 0) (lit 1)) (.or (.and (lit 1) (lit 0)) (.and (lit 0) (lit 1)))) =
    .or (.and (lit 0) (lit 1)) (.and (lit 1) (lit 0)) := by decide
-- The same families above `Simplify.small` nodes, where chains are collected as states;
-- a pending chain with a repeated written-out child, checked against `goShort`.
-- These use `decide +kernel`, as the tactic path does: elaboration-time evaluation of
-- `Formula.simplify` needs recursion depth linear in the formula size, the kernel does not.
#guard Formula.simplify (growing 20) == Simplify.join false ((List.range 21).map (lit ·))
example : Formula.simplify (growing 20) = Simplify.join false ((List.range 21).map (lit ·)) := by
  decide +kernel
#guard Formula.simplify (growingLeft 20) ==
  Simplify.join false ((List.range 21).reverse.map (lit ·))
example : Formula.simplify (growingLeft 20) =
    Simplify.join false ((List.range 21).reverse.map (lit ·)) := by decide +kernel
#guard Formula.simplify (alternating 40) == alternatingOut 40
example : Formula.simplify (alternating 40) = alternatingOut 40 := by decide +kernel
private def repeated : Formula :=
  .or (pend (alternating 33) (lit 50)) (.or (alternating 33) (.or (growing 8) (lit 50 .eq)))
#guard Formula.simplify repeated == Simplify.goShort (Formula.nodeCount repeated) true repeated
example : Formula.simplify repeated =
    Simplify.goShort (Formula.nodeCount repeated) true repeated := by decide +kernel
-- Closed decisions of `tₖ ↔ ±1 > 0` chains, evaluated once per node, and one with a
-- quantified side.
private def iffChain (k : Nat) : Kernel.Tree :=
  (List.range k).foldl (fun t i => .iff t (.body (.atom [([], if i % 2 = 0 then -1 else 1)] .gt)))
    (.body (.atom [([], 1)] .gt))
#guard (List.range 8).map (fun k => Kernel.decideTree (iffChain k)) ==
  [some true, some false, some false, some true, some true, some false, some false, some true]
example : (List.range 8).map (fun k => Kernel.decideTree (iffChain k)) =
    [some true, some false, some false, some true, some true, some false, some false,
      some true] := by decide
#guard Kernel.decideTree (.iff (iffChain 5) (.quant ex (.body (.atom [([1], 1)] .gt)))) ==
  some false
example : Kernel.decideTree (.iff (iffChain 5) (.quant ex (.body (.atom [([1], 1)] .gt)))) =
    some false := by decide
-- Equations in order, through negation and left-deep chains.
#guard Gauss.equations false
    (.and (.and (.atom p₀ .eq) (.not (.atom p₁ .ne))) (.and (.atom p₂ .lt) (.atom p₂ .eq))) ==
  [p₀, p₁, p₂]
example : Gauss.equations false
    (.and (.and (.atom p₀ .eq) (.not (.atom p₁ .ne))) (.and (.atom p₂ .lt) (.atom p₂ .eq))) =
  [p₀, p₁, p₂] := by decide
#guard Gauss.equations true (.or (.atom p₀ .ne) (.not (.atom p₁ .eq))) == [p₀, p₁]
example : Gauss.equations true (.or (.atom p₀ .ne) (.not (.atom p₁ .eq))) = [p₀, p₁] := by
  decide
-- The work estimate's helpers at their boundaries: word counts at the word
-- boundaries, bit lengths, and capped powers at unit bases, exponent zero and the cap.
#guard [Gauss.words 0, Gauss.words (2 ^ 64 - 1), Gauss.words (2 ^ 64), Gauss.words (2 ^ 128 - 1),
  Gauss.words (2 ^ 128)] == [1, 1, 2, 2, 3]
example : [Gauss.words 0, Gauss.words (2 ^ 64 - 1), Gauss.words (2 ^ 64),
    Gauss.words (2 ^ 128 - 1), Gauss.words (2 ^ 128)] = [1, 1, 2, 2, 3] := by decide
#guard [Gauss.bitLen 0, Gauss.bitLen 1, Gauss.bitLen 2, Gauss.bitLen 3, Gauss.bitLen 255,
  Gauss.bitLen 256] == [0, 1, 2, 2, 8, 9]
example : [Gauss.bitLen 0, Gauss.bitLen 1, Gauss.bitLen 2, Gauss.bitLen 3, Gauss.bitLen 255,
    Gauss.bitLen 256] = [0, 1, 2, 2, 8, 9] := by decide
#guard [Gauss.capPow 10 0 5, Gauss.capPow 10 1 5, Gauss.capPow 10 2 0, Gauss.capPow 10 3 2,
  Gauss.capPow 10 3 3, Gauss.capPow 1000 2 9, Gauss.capPow 1000 2 10, Gauss.capPow 1023 2 10,
  Gauss.capPow 1024 2 10, Gauss.capPow 0 5 1] == [0, 1, 1, 9, 11, 512, 1001, 1024, 1024, 1]
example : [Gauss.capPow 10 0 5, Gauss.capPow 10 1 5, Gauss.capPow 10 2 0, Gauss.capPow 10 3 2,
    Gauss.capPow 10 3 3, Gauss.capPow 1000 2 9, Gauss.capPow 1000 2 10, Gauss.capPow 1023 2 10,
    Gauss.capPow 1024 2 10, Gauss.capPow 0 5 1] = [0, 1, 1, 9, 11, 512, 1001, 1024, 1024, 1] := by
  decide
-- An exponent past the cap's bit length saturates at once, however large.
#guard [Gauss.capPow 0 2 (2 ^ 200), Gauss.capPow 5 3 (2 ^ 100), Gauss.capPow 7 2 3,
  Gauss.capPow 7 2 2] == [1, 6, 8, 4]
example : [Gauss.capPow 0 2 (2 ^ 200), Gauss.capPow 5 3 (2 ^ 100), Gauss.capPow 7 2 3,
    Gauss.capPow 7 2 2] = [1, 6, 8, 4] := by decide
-- Exponents of 8 or more: a base past the cap, a partial power past the cap, and powers
-- at and below the cap.
#guard [Gauss.capPow (2 ^ 64) (2 ^ 65) 64, Gauss.capPow 1000000 1001 8, Gauss.capPow 1000000 10 8,
  Gauss.capPow 1000000000 10 9, Gauss.capPow 1000000000 10 8, Gauss.capPow 1000000000 3 9,
  Gauss.capPow 999999999 10 9] ==
  [2 ^ 64 + 1, 1000001, 1000001, 1000000000, 100000000, 19683, 1000000000]
example : [Gauss.capPow (2 ^ 64) (2 ^ 65) 64, Gauss.capPow 1000000 1001 8,
    Gauss.capPow 1000000 10 8, Gauss.capPow 1000000000 10 9, Gauss.capPow 1000000000 10 8,
    Gauss.capPow 1000000000 3 9, Gauss.capPow 999999999 10 9] =
    [2 ^ 64 + 1, 1000001, 1000001, 1000000000, 100000000, 19683, 1000000000] := by decide
-- Work estimates of the pivots of the Gauss examples above, below and at the cap,
-- with a single-term, a two-term and an empty `c`.
private def gaussW₁ : Formula :=
  .and (.atom [([1], 2), ([0], -1)] .eq) (.atom [([7], 1), ([0], -1)] .gt)
private def gaussW₂ : Formula :=
  .and (.atom [([0, 0, 1], 1), ([1, 0, 0], -1), ([0, 1, 0], -1)] .eq)
    (.and (.atom [([0, 0, 1], 1)] .eq) (.atom [([0, 0, 30], 1), ([0, 0, 0], -1)] .lt))
#guard [Gauss.formulaWork 0 2 2 [([], -1)] gaussW₁,
  Gauss.formulaWork 0 1000000 2 [([], -1)] gaussW₁,
  Gauss.formulaWork 2 1000000 1 [([1, 0], -1), ([0, 1], -1)] gaussW₂,
  Gauss.formulaWork 2 30 1 [([1, 0], -1), ([0, 1], -1)] gaussW₂,
  Gauss.formulaWork 2 1000000 1 [] gaussW₂] == [3, 32, 1000001, 31, 20]
example : [Gauss.formulaWork 0 2 2 [([], -1)] gaussW₁,
    Gauss.formulaWork 0 1000000 2 [([], -1)] gaussW₁,
    Gauss.formulaWork 2 1000000 1 [([1, 0], -1), ([0, 1], -1)] gaussW₂,
    Gauss.formulaWork 2 30 1 [([1, 0], -1), ([0, 1], -1)] gaussW₂,
    Gauss.formulaWork 2 1000000 1 [] gaussW₂] = [3, 32, 1000001, 31, 20] := by decide
-- Substitution through the shared power table: a power shared by two atoms, an atom
-- free of `x`, a power and one it is built from (`x⁵` from `x⁴` from `x²`), a
-- negative pivot coefficient, and an empty `c`.
private def gaussS₁ : Formula := .and (.atom [([0, 3], 1), ([1, 0], 1)] .gt)
  (.or (.atom [([0, 3], 2), ([0, 1], 1)] .lt) (.not (.atom [([1, 0], 1), ([0, 0], -1)] .eq)))
private def gaussS₂ : Formula :=
  .and (.atom [([0, 5], 1), ([0, 2], -3)] .ge) (.atom [([1, 2], 1), ([0, 0], 4)] .gt)
#guard Gauss.substFormula 1 1 [([1], 1), ([0], 1)] gaussS₁ ==
  .and (.atom [([3], -1), ([2], -3), ([1], -2), ([0], -1)] .gt)
    (.or (.atom [([3], -2), ([2], -6), ([1], -7), ([0], -3)] .lt)
      (.not (.atom [([1], 1), ([0], -1)] .eq)))
example : Gauss.substFormula 1 1 [([1], 1), ([0], 1)] gaussS₁ =
    .and (.atom [([3], -1), ([2], -3), ([1], -2), ([0], -1)] .gt)
      (.or (.atom [([3], -2), ([2], -6), ([1], -7), ([0], -3)] .lt)
        (.not (.atom [([1], 1), ([0], -1)] .eq))) := by decide
#guard Gauss.substKeep 1 1 [([1], 1), ([0], 1)] gaussS₁ ==
  .and (.atom [([3], -1), ([2], -3), ([1], -2), ([0], -1)] .gt)
    (.or (.atom [([3], -2), ([2], -6), ([1], -7), ([0], -3)] .lt)
      (.not (.atom [([1, 0], 1), ([0, 0], -1)] .eq)))
example : Gauss.substKeep 1 1 [([1], 1), ([0], 1)] gaussS₁ =
    .and (.atom [([3], -1), ([2], -3), ([1], -2), ([0], -1)] .gt)
      (.or (.atom [([3], -2), ([2], -6), ([1], -7), ([0], -3)] .lt)
        (.not (.atom [([1, 0], 1), ([0, 0], -1)] .eq))) := by decide
#guard Gauss.substFormula 1 (-2) [([1], 1), ([0], -1)] gaussS₂ ==
  .and (.atom [([5], 2), ([4], -10), ([3], 20), ([2], -68), ([1], 106), ([0], -50)] .ge)
    (.atom [([3], 1), ([2], -2), ([1], 1), ([0], 16)] .gt)
example : Gauss.substFormula 1 (-2) [([1], 1), ([0], -1)] gaussS₂ =
    .and (.atom [([5], 2), ([4], -10), ([3], 20), ([2], -68), ([1], 106), ([0], -50)] .ge)
      (.atom [([3], 1), ([2], -2), ([1], 1), ([0], 16)] .gt) := by decide
#guard Gauss.substKeep 1 (-2) [([1], 1), ([0], -1)] gaussS₂ ==
  .and (.atom [([5], 2), ([4], -10), ([3], 20), ([2], -68), ([1], 106), ([0], -50)] .ge)
    (.atom [([3], 1), ([2], -2), ([1], 1), ([0], 16)] .gt)
example : Gauss.substKeep 1 (-2) [([1], 1), ([0], -1)] gaussS₂ =
    .and (.atom [([5], 2), ([4], -10), ([3], 20), ([2], -68), ([1], 106), ([0], -50)] .ge)
      (.atom [([3], 1), ([2], -2), ([1], 1), ([0], 16)] .gt) := by decide
#guard Gauss.substFormula 1 3 [] gaussS₂ == .tt
example : Gauss.substFormula 1 3 [] gaussS₂ = .tt := by decide
-- Exponents past `2 ^ 64`, and `1`, in one table: `x := y` keeps every exponent visible.
#guard Gauss.substFormula 1 1 [([1], -1)] (.and (.atom [([0, 2 ^ 64], 1), ([0, 0], 1)] .gt)
  (.atom [([0, 2 ^ 65], 1), ([0, 2 ^ 64], 1), ([0, 1], 1)] .ge)) ==
  .and (.atom [([2 ^ 64], 1), ([0], 1)] .gt) (.atom [([2 ^ 65], 1), ([2 ^ 64], 1), ([1], 1)] .ge)
example : Gauss.substFormula 1 1 [([1], -1)] (.and (.atom [([0, 2 ^ 64], 1), ([0, 0], 1)] .gt)
    (.atom [([0, 2 ^ 65], 1), ([0, 2 ^ 64], 1), ([0, 1], 1)] .ge)) =
    .and (.atom [([2 ^ 64], 1), ([0], 1)] .gt)
      (.atom [([2 ^ 65], 1), ([2 ^ 64], 1), ([1], 1)] .ge) := by decide +kernel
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
#guard Gauss.batch 3 [0, 0] gaussB₁ == some (.and (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)
  (.or (.atom [([2], 4), ([1], 3), ([0], 1)] .lt) (.not (.atom [([2], 2), ([0], -3)] .ne))))
example : Gauss.batch 3 [0, 0] gaussB₁ = some (.and (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)
    (.or (.atom [([2], 4), ([1], 3), ([0], 1)] .lt) (.not (.atom [([2], 2), ([0], -3)] .ne)))) := by
  decide
#guard Gauss.batch 3 [0] gaussB₁ == some (.and (.atom [([0, 1, 0], 1), ([1, 0, 0], -2)] .eq)
  (.and (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)
    (.or (.atom [([1, 0], -1), ([0, 2], 1), ([0, 1], 2), ([0, 0], 1)] .lt)
      (.not (.atom [([1, 1, 0], 1), ([0, 0, 0], -3)] .ne)))))
example : Gauss.batch 3 [0] gaussB₁ = some (.and (.atom [([0, 1, 0], 1), ([1, 0, 0], -2)] .eq)
    (.and (.atom [([2, 0, 0], 1), ([0, 0, 0], 1)] .gt)
      (.or (.atom [([1, 0], -1), ([0, 2], 1), ([0, 1], 2), ([0, 0], 1)] .lt)
        (.not (.atom [([1, 1, 0], 1), ([0, 0, 0], -3)] .ne))))) := by decide
#guard Gauss.batch 2 [0] gaussB₂ == some (.not (.atom [([2], 1), ([0], -4)] .lt))
example : Gauss.batch 2 [0] gaussB₂ = some (.not (.atom [([2], 1), ([0], -4)] .lt)) := by decide
#guard [Gauss.batch 3 [1] gaussB₁, Gauss.batch 3 [5] gaussB₁, Gauss.batch 0 [0] gaussB₁] ==
  [none, none, none]
example : [Gauss.batch 3 [1] gaussB₁, Gauss.batch 3 [5] gaussB₁, Gauss.batch 0 [0] gaussB₁] =
    [none, none, none] := by decide
#guard Gauss.batch 3 [] gaussB₁ == some gaussB₁
example : Gauss.batch 3 [] gaussB₁ = some gaussB₁ := by decide
-- The first pivot of a deep left-nested chain is read in constant stack, and fails.
#guard Gauss.batch 2 [0]
  ((List.range 100000).foldl (fun φ _ => .and φ .tt) (.atom [([1, 0], 1)] .eq)) == none
-- A pivot at a nonzero index, and an atom with an exponent past the arity, kept.
private def gaussB₃ : Formula := .and (.atom [([0, 1, 0, 0], 1), ([1, 0, 0, 0], -1)] .eq)
  (.and (.atom [([0, 0, 1, 0], 1), ([0, 1, 0, 0], -1), ([0, 0, 0, 0], 2)] .eq)
    (.and (.atom [([1, 0, 0, 1], 1), ([0, 0, 0, 0], -1)] .ge)
      (.atom [([0, 0, 2, 0], 1), ([0, 1, 0, 0], 1)] .gt)))
#guard Gauss.batch 3 [1, 0] gaussB₃ == some (.and (.atom [([1, 0, 0, 1], 1), ([0, 0, 0, 0], -1)] .ge)
  (.atom [([2], 1), ([1], -3), ([0], 4)] .gt))
example : Gauss.batch 3 [1, 0] gaussB₃ =
    some (.and (.atom [([1, 0, 0, 1], 1), ([0, 0, 0, 0], -1)] .ge)
      (.atom [([2], 1), ([1], -3), ([0], 4)] .gt)) := by decide
-- Premises read by index; an index past the end or at the wrong kind of premise fails.
private def prem : List Formula := [.atom p₀ .gt, .atom p₁ .eq, .atom p₂ .le]
#guard inequalityRows prem [(0, 2), (2, 1)] ==
  some ([ListPoly.smul 2 p₀, ListPoly.smul 1 (ListPoly.neg p₂)], true)
example : inequalityRows prem [(0, 2), (2, 1)] =
    some ([ListPoly.smul 2 p₀, ListPoly.smul 1 (ListPoly.neg p₂)], true) := by decide
#guard inequalityRows prem [(0, 1), (5, 1)] == none
example : inequalityRows prem [(0, 1), (5, 1)] = none := by decide
#guard inequalityRows prem [(1, 1)] == none
#guard equalityRows prem [(1, p₀)] == some [ListPoly.mul p₀ p₁]
example : equalityRows prem [(1, p₀)] = some [ListPoly.mul p₀ p₁] := by decide
#guard equalityRows prem [(1, p₀), (3, p₀)] == none
example : equalityRows prem [(1, p₀), (3, p₀)] = none := by decide
#guard productValues prem [⟨[0, 2], [p₁], 3⟩] ==
  some [(ListPoly.smul 3 (prodList [p₀, ListPoly.neg p₂, ListPoly.mul p₁ p₁]), false)]
example : productValues prem [⟨[0, 2], [p₁], 3⟩] =
    some [(ListPoly.smul 3 (prodList [p₀, ListPoly.neg p₂, ListPoly.mul p₁ p₁]), false)] := by
  decide
#guard productValues prem [⟨[0], [], 1⟩, ⟨[7], [], 1⟩] == none
example : productValues prem [⟨[0], [], 1⟩, ⟨[7], [], 1⟩] = none := by decide
-- The sign table: equivalent and inequivalent pairs, the `3^d ≤ maxRows` cap at its
-- edge, no polynomial at all, and polynomials only in `ψ` whose one disagreement is
-- the last row.
private def tφ : Formula := .and (.atom p₀ .gt) (.or (.atom p₁ .eq) (.not (.atom p₁ .ne)))
private def tψ : Formula := .and (.atom p₁ .eq) (.atom p₀ .gt)
private def tχ : Formula := .or (.atom p₀ .ge) (.atom p₂ .lt)
#guard [signEquiv tφ tψ 9, signEquiv tφ tψ 8, signEquiv tφ (.and tψ tψ) 100,
  signEquiv (.atom p₀ .gt) (.atom p₀ .ge) 100, signEquiv tχ (.or (.atom p₂ .lt) (.atom p₀ .ge)) 100,
  signEquiv tχ (.or (.atom p₂ .le) (.atom p₀ .ge)) 100, signEquiv .tt (.not .ff) 1,
  signEquiv .tt .tt 0, signEquiv .ff (.and (.atom p₀ .gt) (.atom p₂ .gt)) 9] ==
  [true, false, true, false, true, false, true, false, false]
example : [signEquiv tφ tψ 9, signEquiv tφ tψ 8, signEquiv tφ (.and tψ tψ) 100,
    signEquiv (.atom p₀ .gt) (.atom p₀ .ge) 100, signEquiv tχ (.or (.atom p₂ .lt) (.atom p₀ .ge)) 100,
    signEquiv tχ (.or (.atom p₂ .le) (.atom p₀ .ge)) 100, signEquiv .tt (.not .ff) 1,
    signEquiv .tt .tt 0, signEquiv .ff (.and (.atom p₀ .gt) (.atom p₂ .gt)) 9] =
    [true, false, true, false, true, false, true, false, false] := by decide
-- Guards: three use the hash-set index, two the specification body.
private def gEq : Formula := .and (.atom p₂ .eq) (.and (.atom p₀ .eq) (.atom p₁ .eq))
private def gGe : Formula := .and (.atom p₂ .eq) (.and (.atom p₀ .eq) (.atom p₁ .ge))
#guard guardsIn [(p₀, []), (p₁, []), (p₂, [])] gEq
example : guardsIn [(p₀, []), (p₁, []), (p₂, [])] gEq = true := by decide
#guard !guardsIn [(p₀, []), (p₁, []), (p₂, [])] gGe
example : guardsIn [(p₀, []), (p₁, []), (p₂, [])] gGe = false := by decide
#guard guardsIn [(p₀, []), (p₂, [])] gGe
example : guardsIn [(p₀, []), (p₂, [])] gGe = true := by decide
#guard !guardsIn [(p₁, []), (p₂, [])] gGe
example : guardsIn [(p₁, []), (p₂, [])] gGe = false := by decide
-- Repeated non-literal children above the 32-child cutoff, on the hash set of seen children.
private def notChain : List Formula :=
  let cs := (List.range 17).map fun i => (.not (.atom (mono i) .eq) : Formula)
  cs ++ cs
#guard Simplify.combine true notChain ==
  Simplify.join true ((List.range 17).map fun i => .not (.atom (mono i) .eq))
example : Simplify.combine true notChain =
    Simplify.join true ((List.range 17).map fun i => .not (.atom (mono i) .eq)) := by decide
-- First candidate's reason, renamed once; slots past the end name a coordinate by itself.
example : Kernel.elimFirst ex 1 cubicQuartic {} (· + 5) [0, 1] =
    .declined (.degreeExceeded 5 3 2) := by decide +kernel
#guard Kernel.elimFirst ex 1 cubicQuartic {} (· + 5) [] == .declined .sizeEstimate
#guard Kernel.elimBlock ex 0 {} 2 [9] [] cubicQuartic ==
  .residual [ex, ex] cubicQuartic (.degreeExceeded 9 3 2)
example : Kernel.elimBlock ex 0 {} 2 [9] [] cubicQuartic =
    .residual [ex, ex] cubicQuartic (.degreeExceeded 9 3 2) := by decide +kernel
#guard Kernel.elimBlock ex 0 {} 2 [] [] cubicQuartic ==
  .residual [ex, ex] cubicQuartic (.degreeExceeded 0 3 2)
example : Kernel.qe 0 [ex, ex, ex] (.and (.atom [([1, 0, 0], 1)] .eq)
    (.atom [([0, 4, 0], 1), ([0, 0, 3], 1), ([0, 0, 0], -1)] .eq)) =
  .residual [ex, ex] (.atom [([3, 0], 1), ([0, 4], 1), ([0, 0], -1)] .eq)
    (.degreeExceeded 2 3 2) := by decide +kernel
-- The first failing step, innermost first.
#guard Kernel.failure 1 [ex] unitRecip [out yNe] == none
#guard Kernel.failure 1 [ex] unitRecip [out .tt] == some (1, .certificateRejected)
#guard Kernel.failure 1 [ex] unitRecip [] == some (1, .certificateRejected)
#guard Kernel.failure 1 [ex, ex] unitRecip [out yNe, out yNe] == some (3, .malformed)
-- An accepted inner step, then a rejected outer one.
private def unitRecip₃ : Formula := .atom [([0, 1, 1], 1), ([0, 0, 0], -1)] .eq
#guard match Kernel.elim 2 unitRecip₃ with
  | .success ψ => Kernel.failure 1 [ex, ex] unitRecip₃ [out .ff, out ψ] ==
      some (1, .certificateRejected)
  | .declined _ => false
-- Above the short-input cutoffs (eight references, four products), on the array.
private def premLong : List Formula := (List.range 12).map fun i => .atom (mono i) .ge
#guard inequalityRows premLong ((List.range 12).reverse.map (·, 1)) ==
  some ((List.range 12).reverse.map fun i => ListPoly.smul 1 (mono i), false)
example : inequalityRows premLong ((List.range 12).reverse.map (·, 1)) =
    some ((List.range 12).reverse.map fun i => ListPoly.smul 1 (mono i), false) := by decide
#guard equalityRows (premLong.map fun | .atom p _ => .atom p .eq | φ => φ)
    ((List.range 9).map (·, p₀)) ==
  some ((List.range 9).map fun i => ListPoly.mul p₀ (mono i))
#guard productValues premLong ((List.range 5).map fun i => ⟨[i, 11], [], 1⟩) ==
  some ((List.range 5).map fun i => (ListPoly.smul 1 (prodList [mono i, mono 11]), false))
example : productValues premLong ((List.range 5).map fun i => ⟨[i, 11], [], 1⟩) =
    some ((List.range 5).map fun i => (ListPoly.smul 1 (prodList [mono i, mono 11]), false)) := by
  decide
example : equalityRows (premLong.map fun | .atom p _ => .atom p .eq | φ => φ)
    ((List.range 9).map (·, p₀)) =
  some ((List.range 9).map fun i => ListPoly.mul p₀ (mono i)) := by decide
-- One product with many factors also takes the array.
#guard productValues premLong [⟨List.range 12, [], 1⟩] ==
  some [(ListPoly.smul 1 (prodList ((List.range 12).map mono)), false)]
#guard inequalityRows premLong ((List.range 9).map (·, 1) ++ [(12, 1)]) == none
-- Sparse premise references read only the needed prefix.
#guard inequalityRows (prem ++ List.replicate 1000 .tt) ((List.range 9).map fun _ => (0, 1)) ==
  some ((List.range 9).map fun _ => ListPoly.smul 1 p₀, true)
#guard equalityRows prem [] == some []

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
#guard runLoop 0 [.or .tt deepAnd] (.branch 0 (.leaf (.absurd 0)) (.leaf (.absurd 0))) ==
  (false, 1)
#guard Id.run ((refuteM (m := StateM Nat) (modify (· + 1)) {} 0 chainCs chain).run 0) ==
  (true, chainLen)
-- Products: a repeated `≠` premise squared once, a zero factor, on both premise readers.
private def neCs : List Formula := [.atom x0 .ne, .atom [] .ge, .atom (ListPoly.add x0 one) .gt]
private def neProducts : List (List Product) :=
  [[⟨[0, 0, 2], [], 1⟩, ⟨[0], [x0], 2⟩], [⟨[0, 1], [], 1⟩], [⟨[1, 5], [], 1⟩],
    (List.range 6).map fun i => ⟨List.replicate (i + 1) 0 ++ [2], [one], i⟩,
    (List.range 3).map fun i => ⟨List.replicate 9 (i % 3), [], 1⟩]
#guard neProducts.all fun ts => productValues neCs ts == RefuteRef.productValues neCs ts
example : neProducts.all fun ts => productValues neCs ts == RefuteRef.productValues neCs ts := by
  decide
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
#guard iffRefCases.map (fun (cs, r) => (runRef 2 cs r).1) == [true, false, false, false, true]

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
#guard match qe (longPrenex longLen 0) {} with | .success _ => true | _ => false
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
#guard (Formula.polys leftAnd).length == deep + 1 && (Formula.polys rightOr).length == deep + 1
#guard Formula.lastDegree 0 leftAnd == 1 && Formula.lastDegree 0 rightOr == 1
#guard Formula.nodeCount (Formula.normalizeAtoms leftAnd) == 2 * deep + 1
#guard Formula.nodeCount (Formula.normalizeAtoms rightOr) == 2 * deep + 1
#guard signEval (fun _ => 1) leftAnd && signEval (fun _ => 1) rightOr && !signEval (fun _ => -1) leftOr
#guard signEval (fun _ => 1) nots == (deep % 2 == 0)
#guard (disjuncts leftOr).length == deep + 1 && (disjuncts rightOr).length == deep + 1
#guard (conjuncts leftAnd).length == deep + 1
#guard Formula.cmp leftAnd leftAnd == .eq && Formula.cmp rightOr rightOr == .eq
#guard Formula.cmp leftAnd (.and leftAnd .tt) == .lt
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

end Hex.VirtualSubst.Conformance
