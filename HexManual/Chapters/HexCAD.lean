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

`cad` decides first-order formulas over `ℝ` built from polynomial equations
and inequalities, with any alternation of quantifiers, and checks quantifier
elimination statements. It is the last method of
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

A top-level goal `P ↔ R` with `R` quantifier-free is read as a quantifier
elimination statement: `cad` checks that `R` is equivalent to `P` for every
value of the free variables that satisfies the hypotheses it uses. You state
the answer; `cad` checks it.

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

* *Projection* runs first and eliminates variables from the innermost
  outwards. It replaces the polynomials in `xₖ` by polynomials in
  `x₁ … xₖ₋₁`: for Collins' operator, the coefficients of the polynomials and
  the principal subresultant coefficients of their reducta, among them
  discriminants and resultants. Over a connected cell of `ℝᵏ⁻¹` on which all
  of these have constant sign, each polynomial in `xₖ` either vanishes
  identically over the whole cell or has a constant number of distinct real
  roots, given by continuous ordered functions that do not cross
  (delineability). McCallum's and Lazard's operators are smaller: both keep
  the discriminant of each factor and the resultants of pairs of factors.
  McCallum's adds the coefficients in the main variable and needs a
  squarefree, well-oriented basis; the implementation is stricter and
  refuses any factor that vanishes identically over a sample. Lazard's adds
  the leading and trailing coefficients, needs only a squarefree basis, and
  handles such a factor by its Lazard evaluation.
* *Lifting* builds the cells from the bottom up. Over each cell it isolates
  the real roots of the polynomials at a sample point of the cell, giving the
  stack's sections and sectors, each with an exact sample point.
* *Evaluation* reads off the truth value of the quantifier-free matrix on
  each cell of the full space at its sample point, and folds the quantifiers
  over stacks: an `∃` cell is true when some cell of its stack is, a `∀` cell
  when every cell is. Partial CAD (Collins and Hong) does not lift a cell
  whose truth value the signs known so far already fix, and stops a stack
  at the first true cell under `∃` or false cell under `∀`. The free
  variables are always lifted completely.
* The *solution formula* describes the true cells of the free variables by
  sign conditions on projection polynomials that separate them from the
  false ones. When true and false cells have the same signs, the projection
  is enlarged with derivatives (Hong's augmented projection) and the
  construction retried; it can still decline.

`cad` tries Lazard's operator first. A level whose factors are not a
certified squarefree basis, a run whose answer cannot be stated in the
projection factors even after augmentation, or a certificate that fails to
export or check, falls back to Collins' operator. `cad (operator := .mcCallum)` or
`cad (operator := .collins)` chooses the operator tried first:

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  cad (operator := .mcCallum)

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  cad (operator := .collins)
```

The certificate records its operator. The kernel checks a certificate built
from the decomposition, not the search that found it: projection identities by polynomial multiplication, each
sample point and its cell by root counts, coverage of each stack where a
quantifier needs it, the signs of the atoms at the samples, and the
quantifier folds. Soundness rests on the delineability theorem of the
operator used: Collins', McCallum's, or Lazard's as proved by McCallum,
Parusiński and Paunescu, through the Tau Ceti library, as for
{ref "hex-coverings"}[`nra`].

# Limits and failures
%%%
tag := "hex-cad-limits"
%%%

The number of cells of a CAD is in the worst case doubly exponential in the
number of variables (Davenport and Heintz), and the degrees of the projection
polynomials grow with each elimination. `cad` has no cell budget and no
projection degree bound:
a long decomposition runs until it finishes or reaches `maxHeartbeats`
(see {ref "hex-real-tactic-hard-goals"}[hard goals]). The
exporter keeps two uninterruptible-evaluation guards, on the product of a
sample's coordinate degrees (`exportDegree`, default 64), which bounds the
compiled search for one number field containing them, and on the precision of
its isolating interval (`exportFuel`). A decline at one names the guard and its
value:

```lean
/--
error: cad: certificate export failed: sample field
  degree (uninterruptible-evaluation guard)
  exportDegree = 64 exceeded: a sample's coordinate
  degrees have product 75
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0 := by
  cad
```

To certify a stated answer `R`, the polynomials of its atoms must be,
up to constant factors, products of projection factors of `P`. Otherwise the
check declines with `certificate export failed`, even when `R` is
equivalent to `P`; restating `R` in terms of the polynomials of `P` can
help.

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
