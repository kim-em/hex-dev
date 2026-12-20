# hex-virtual-subst

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-virtual-subst` implements Weispfenning's virtual substitution for
real polynomial formulas. It eliminates one quantified variable at a time
when every atom has degree at most two in that variable, or at any degree
when an equation is linear in it with a nonzero integer coefficient. The
result is a quantifier-free formula in the remaining variables, with no
radicals, divisions, infinitesimals or infinities, so it decides real
formulas of low degree in their quantified variables, with any quantifier
structure. The library also checks certificates for simplified outputs and
refutations. It depends on
[`hex-real-formula`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormula),
whose list form it runs on, so the same definitions are evaluated by compiled
code and by kernel reduction. The correctness proofs and the
`virtual_subst` tactic are in
[`hex-virtual-subst-theory`](https://github.com/kim-em/hex-dev/tree/main/HexVirtualSubstTheory).

# Quickstart

`hex-virtual-subst` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexVirtualSubst`.

```lean
import HexVirtualSubst

open Hex.VirtualSubst Hex.RealFormula

-- ∀ x y, x² + y² ≥ 2xy. A term is an exponent vector over [x, y] and a coefficient.
#guard Kernel.decide? [.forallReal, .forallReal]
  (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .ge) == some true

-- ∀ y, ∃ x, x² = y is false: a negative y has no square root.
#guard Kernel.decide? [.forallReal, .existsReal]
  (.atom [([0, 2], 1), ([1, 0], -1)] .eq) == some false

-- Eliminate x from ∃ x, a*x > 1 with a free: the result is a ≠ 0.
#guard match Kernel.elim 1 (.atom [([1, 1], 1), ([0, 0], -1)] .gt) with
  | .success ψ => ψ == .atom [([1], 1)] .ne
  | _ => false

-- A cubic is outside the quadratic fragment, so the decision declines.
#guard Kernel.decide? [.existsReal] (.atom [([3], 1), ([0], -2)] .eq) == none
```

The eliminated variable is always the last coordinate; a prefix lists its
quantifiers outermost first, after the free parameters.

# Functionality

- `testPoints n φ` is the guarded elimination set: `−∞`, and for every
  distinct atom polynomial `a*x² + b*x + c` its roots `(-b ± √D)/(2a)`
  (guarded by `a ≠ 0 ∧ D ≥ 0`), its root `-c/b` (guarded by
  `a = 0 ∧ b ≠ 0`), and the point immediately to the right of each root.
- `substitute n t φ` applies the sign tables for a root, a root plus an
  infinitesimal, and `−∞`, producing atoms with integer polynomials only.
- `Gauss.eliminate?` uses a top-level equation `b*x + c = 0` with `b` a
  nonzero integer (`Gauss.linear?`) to substitute `x := -c/b` exactly at any
  degree, scaling each atom by an even power of `b`; the eliminator tries
  such a pivot before the degree check. `Kernel.elimSet` restricts the test
  points to the roots of a top-level equation when one of its coefficients in
  the eliminated variable is a nonzero constant.
- `Kernel.elim`, `Kernel.elimForall`, `Kernel.qe` and `Kernel.decide?` are
  the budgeted list-form entry points; universal quantifiers are eliminated as
  `¬∃¬`. `Kernel.qe` eliminates each block of like quantifiers in the order
  chosen by `Order.orderBy` (a Gauss pivot first, then least degree), moving
  the chosen variable last by `Formula.swap`. `Kernel.nested` and
  `Kernel.decideTree` eliminate quantified subformulas under connectives,
  innermost first, and each side of a `↔` once. `elim` and `qe` are the
  wrappers over `QF` and `Prenex`.
- A step that cannot proceed declines with a `Reason` such as
  `degreeExceeded coordinate degree bound`, `pivotBudget coordinate degree`,
  `nodeBudget` or `termBudget`;
  `qe` then returns a `residual` holding the remaining prefix and the
  partially eliminated matrix. Each `Budget` field limits one elimination
  step.
- `Kernel.qe` and `Kernel.decide?` take an optional `plan`: for each maximal
  block, outermost first, the coordinates to eliminate in turn. A step whose
  entry is missing or outside the block ranks its candidates as usual.
  `qeM` reports each step's coordinate and output (`note`), from which the
  tactic builds the plan or a step-by-step proof.
- `Kernel.checkElim`, `Kernel.checkPrefix` and `Kernel.decideCert` check
  certificates: a proposed output for each quantifier is accepted when it is
  the regenerated exact output, or equivalent to it by the sign truth table
  over its distinct polynomials within `maxRows` rows. `produce` is the
  untrusted producer of such proposals, and `Kernel.failure` diagnoses a
  rejection.
- `Kernel.checkRefute`, `Kernel.proveForall` and `Kernel.refuteSentence`
  check refutations (of the matrix for an existential, of its negation for a
  universal): exact elimination steps, case splits on disjunctions, and
  leaves closed by a `false` conjunct, a sign clash, a linear combination
  with sums of squares, or a Positivstellensatz leaf (`Leaf.psatz`): a
  nonnegative combination of products of premises and squares, plus
  polynomial multiples of equality premises, that normalizes to a negative
  constant, or to zero when one of the products is strictly positive. `produceRefute` is the producer, and
  `Psatz.produce` finds Positivstellensatz refutations by linear programming,
  solving the support exactly over `ℚ` and keeping only leaves that
  `Leaf.check` accepts.

# Verification

This library is executable code only; every correctness theorem is in
[`hex-virtual-subst-theory`](https://github.com/kim-em/hex-dev/tree/main/HexVirtualSubstTheory).
There every elimination step, including a residual, is proved to be an
equivalence over `ℝ` at every valuation of the free parameters, and the
closed decisions, the certificate checker, the refutation checker and the
hand-off of univariate residuals to
[`hex-rcf`](https://github.com/leanprover/hex-rcf) are proved sound. The producers `produce` and `produceRefute` need no proof:
their output is accepted only after it is checked. Outputs are tested against
Z3 on fixed fixtures in the development repository.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
