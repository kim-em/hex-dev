/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexCADTheory.Tactic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexCAD: cylindrical algebraic decomposition and quantifier elimination" =>
%%%
tag := "hex-cad"
%%%

`cad` decides any first-order formula over `ℝ` built from polynomial
equations and inequalities, with any alternation of quantifiers, and checks
quantifier elimination statements. It is the last method of
{ref "hex-real-tactic"}[`rcf`], the most general and usually the most
expensive. It lives in `HexCADTheory`.

# The problem it solves
%%%
tag := "hex-cad-problem"
%%%

*Quantifier elimination* over the reals asks, for a formula
`Q₁ y₁ … Qₘ yₘ, φ(x, y)` with free variables `x`, for a quantifier-free
formula `ψ(x)` equivalent to it for every `x`. Tarski proved that such a `ψ`
always exists; Collins' cylindrical algebraic decomposition (CAD) computes it.
With no free variables, `ψ` is `True` or `False`, and the formula is decided.

`cad` proves true goals of any quantifier structure:

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  cad

example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by
  cad
```

A goal `P ↔ R` with `R` quantifier-free is read as a quantifier elimination
statement: `cad` checks that `R` is equivalent to `P` for every value of the
free variables. You state the answer; `cad` checks it.

```lean
example (a : ℝ) :
    (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad

/--
error: cad: the stated answer disagrees with the elimination
-/
#guard_msgs in
example (a : ℝ) :
    (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a > 0 := by
  cad
```

An equivalence whose right-hand side is quantified is proved as an ordinary
sentence. Real variables of the local context are free variables, and
hypotheses about them that are quantifier-free polynomial formulas are
assumptions:

```lean
example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by
  cad

/--
error: cad: the goal is false for some value of the
  parameters
-/
#guard_msgs (whitespace := lax) in
example (x : ℝ) : ∃ y : ℝ, x * y = 1 := by
  cad
```

# How a decomposition decides a formula
%%%
tag := "hex-cad-method"
%%%

Order the variables with the free ones first and the bound ones in
quantifier order. A CAD of `ℝⁿ` for a family of polynomials is a partition
into connected *cells* on which every polynomial has constant sign, arranged
in cylinders: over each cell of `ℝᵏ⁻¹`, the cells of `ℝᵏ` above it are the
graphs of finitely many continuous root functions (*sections*) and the
regions between them (*sectors*), a *stack*.

* *Projection* eliminates variables from the innermost outwards. It replaces
  the polynomials in `xₖ` by polynomials in `x₁ … xₖ₋₁` (coefficients,
  discriminants, resultants and subresultant coefficients) whose sign
  invariance on a cell guarantees that the roots in `xₖ` do not cross or
  vanish over it (delineability). `cad` uses Collins' projection; the
  library also implements McCallum's and Lazard's smaller projections.
* *Lifting* builds the cells from the bottom up. Over each cell it isolates
  the real roots of the polynomials at a sample point of the cell, giving the
  stack's sections and sectors, each with an exact sample point.
* *Evaluation* reads off the truth value of the quantifier-free matrix on
  each cell of the full space at its sample point, and folds the quantifiers
  over stacks: an `∃` cell is true when some cell of its stack is, a `∀` cell
  when every cell is. Partial CAD (Collins and Hong) stops lifting where the
  truth value is already determined.
* The *solution formula* for free variables describes the true cells by the
  signs of projection polynomials.

The kernel checks the decomposition, not the search that found it: projection
identities by polynomial multiplication, each sample point and its cell by
root counts, coverage of each stack, the signs of the atoms at the samples,
and the quantifier folds. Soundness rests on Collins' delineability theorem,
through the Tau Ceti library, as for {ref "hex-coverings"}[`nra`].

# Limits and failures
%%%
tag := "hex-cad-limits"
%%%

The number of cells of a CAD is in the worst case doubly exponential in the
number of variables (Davenport and Heintz), and the degrees of the projection
polynomials grow with each elimination. `cad` therefore runs within degree,
determinant and cell budgets and declines with the budget it exceeded:

```lean
/--
error: cad: failed: projection exceeds the degree budget
-/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0 := by
  cad
```

The atoms of a stated answer `R` must be products of projection factors of
`P`, within the export budgets; otherwise the check declines, with
`certificate export failed`, rather than disagrees.

References: G. E. Collins, _Quantifier elimination for real closed fields by
cylindrical algebraic decomposition_, 1975; G. E. Collins and H. Hong,
_Partial cylindrical algebraic decomposition for quantifier elimination_,
J. Symbolic Comput. 12 (1991); S. McCallum, _An improved projection operation
for cylindrical algebraic decomposition_, 1998; D. Lazard, _An improved
projection for cylindrical algebraic decomposition_, 1994; S. McCallum,
A. Parusiński and L. Paunescu, _Validity proof of Lazard's method for CAD
construction_, J. Symbolic Comput. 92 (2019); J. H. Davenport and J. Heintz,
_Real quantifier elimination is doubly exponential_, J. Symbolic Comput. 5
(1988).
