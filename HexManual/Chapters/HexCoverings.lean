/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexCoveringsTheory.Tactic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexCoverings: nonlinear real arithmetic by cylindrical coverings" =>
%%%
tag := "hex-coverings"
%%%

`nra` decides whether a system of polynomial constraints in several real
variables has a solution. It proves goals of the form `∀ x₁ … xₙ, φ` and
`∃ x₁ … xₙ, φ` with `φ` quantifier-free, in any degree. It is the third
method of {ref "hex-real-tactic"}[`rcf`] and lives in `HexCoveringsTheory`.

# The problem it solves
%%%
tag := "hex-coverings-problem"
%%%

The underlying question is satisfiability: is there a point of `ℝⁿ` at which
the quantifier-free formula `φ` holds? The tactic answers it in two
directions:

* An existential goal `∃ x, φ x` is proved by a *model*: an exact point,
  whose coordinates may be irrational algebraic numbers, at which `φ` holds.
* A universal goal `∀ x, φ x` is proved by showing that `¬ φ` has no
  solution: a *refutation*.

```lean
example : ∃ x y : ℝ, x * x + y * y = 1 ∧
    (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by
  nra

example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by
  nra

example : ∃ x : ℝ, x ^ 5 - x - 1 = 0 := by
  nra
```

The model of the first goal is `(1/2, √3/2)`; that of the third is the real
root of a quintic that is not solvable by radicals. Neither is written by the
user.

Real variables of the local context are treated as universally quantified,
and hypotheses that are quantifier-free polynomial formulas are used:

```lean
example (x : ℝ) (hx : x > 0) : x * x * x > 0 := by
  nra

example (x : ℝ) (hx : x * x = 1) :
    ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by
  nra
```

# How the search works
%%%
tag := "hex-coverings-method"
%%%

The search follows the model-constructing approach of NLSAT (Jovanović and
de Moura) and the cylindrical algebraic coverings of Ábrahám, Davenport,
England and Kremer. It assigns the variables one at a time to sample values.
When a partial assignment `x₁ = a₁, …, xₖ = aₖ` cannot be extended to a
solution, it builds a *cell* around the sample: a connected region, defined
by the roots of polynomials obtained by projection (resultants,
discriminants and coefficients), on which every relevant polynomial has
constant sign, so the formula is false on the whole cell. It then continues
with a sample outside the cells found so far. Cells over the same base are
combined into a *covering* of the line above it, and coverings over a base
cell are lifted to the cylinder above it.

If the search finds a point where `φ` holds, that point is a model. If the
cells it builds cover all of `ℝⁿ`, the formula has no solution. Both are
exported as certificates: a model is checked by exact evaluation of every
atom at the point; a refutation is checked cell by cell, by sign and
root-count facts at literal sample points and by the coverage of each
cylinder. Soundness of the check rests on Collins' delineability theorem,
used through the Tau Ceti library.

# Results and budgets
%%%
tag := "hex-coverings-limits"
%%%

When the search refutes the negation of a universal goal it proves the goal;
when it finds a model of the negation, the goal is false:

```lean
/--
error: nra: the goal is false; the search found a
  counterexample
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x * x > 0 := by
  nra
```

The search runs within a budget. `nra (cells := n)` sets the number of cells
it may build (default 2,000). Exhausting a budget leaves the goal open and
says which budget ran out:

```lean
/--
error: nra: failed: cell budget exhausted
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by
  nra (cells := 1)

example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by
  nra (cells := 20000)
```

The projection polynomials grow in degree with each eliminated variable, so
the cost rises steeply with the number of variables and the degree. `nra`
has no quantifier alternation: a goal that mixes `∀` and `∃` needs
{ref "hex-virtual-subst"}[virtual substitution] or {ref "hex-cad"}[`cad`].

An existential goal is decided without hypotheses, and may not mention real
  variables of the local context:

```lean
/--
error: nra: an existential goal may not mention real
  variables of the local context
-/
#guard_msgs (whitespace := lax) in
example (x : ℝ) : ∃ y : ℝ, y > x := by
  nra
```

References: D. Jovanović and L. de Moura, _Solving non-linear arithmetic_,
IJCAR 2012; E. Ábrahám, J. H. Davenport, M. England and G. Kremer, _Deciding
the consistency of non-linear real arithmetic constraints with a conflict
driven search using cylindrical algebraic coverings_, JLAMP 119 (2021);
G. E. Collins, _Quantifier elimination for real closed fields by cylindrical
algebraic decomposition_, 1975.
