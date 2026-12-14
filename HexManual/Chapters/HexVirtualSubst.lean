/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexVirtualSubstTheory.Tactic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexVirtualSubst: quantifier elimination by virtual substitution" =>
%%%
tag := "hex-virtual-subst"
%%%

`virtual_subst` decides real formulas of low degree in their quantified
variables, with any quantifier structure. It is the second method of
{ref "hex-real-tactic"}[`rcf`], and usually the fastest on goals with more
than one variable. It lives in `HexVirtualSubstTheory`.

# The problem it solves
%%%
tag := "hex-virtual-subst-problem"
%%%

Given a formula `∃ x, φ(x, y)` in which `x` occurs with degree at most two in
every atom, virtual substitution computes a quantifier-free formula `ψ(y)`
equivalent to it for every value of the parameters `y`. A universal
quantifier is eliminated as `¬ ∃ x, ¬ φ`. Eliminating the quantifiers from the
innermost outwards turns a goal into a quantifier-free formula in its free
variables, which is then checked by exact rational arithmetic. Each step is
an equivalence, so the method decides the goal: it proves a true goal and
reports a false one.

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  virtual_subst

example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by
  virtual_subst

example : ∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0 := by
  virtual_subst
```

The elimination gives exact criteria for parameterized statements. The
solvability of a general quadratic equation is a single call:

```lean
example : ∀ a b c : ℝ,
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔
      (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨
      (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by
  virtual_subst
```

# How elimination works
%%%
tag := "hex-virtual-subst-method"
%%%

The method is Weispfenning's quadratic virtual substitution. Fix the
parameters. The real roots of the atoms of `φ`, as polynomials in `x`, cut
the line into finitely many points and open intervals, and every atom has a
constant sign on each piece. So `∃ x, φ(x)` holds exactly when `φ` holds at
one of finitely many *test points*:

* `-∞`, standing for every sufficiently small `x`;
* each root `r` of each atom;
* `r + ε`, standing for every `x` slightly larger than `r`.

For an atom `a x² + b x + c` the roots are given symbolically by the
quadratic formula, under the guard `a ≠ 0 ∧ b² - 4ac ≥ 0`, together with the
degenerate cases `a = 0 ∧ b ≠ 0` (root `-c/b`) and `a = b = 0`. The test
points are never computed as numbers. Substituting `(-b ± √D)/(2a)` into an
atom and clearing the square root and the denominator gives a formula in the
parameters, by sign rules on `p + q √D`. At `r + ε` the sign of an atom is
the sign of the first of the atom and its derivatives that does not vanish at
`r`, and at `-∞` it is read off the coefficients from the leading one down,
with the parity of the degree. The result is
a polynomial formula with no radicals, so the next quantifier can be
eliminated in the same way.

Two refinements extend the degree bound:

* *Gauss elimination.* An equation `b x + c = 0` with `b` a nonzero integer,
  as a conjunct of the matrix, determines `x`, which is then substituted at
  any degree.
* *Hand-off to the univariate method.* When the elimination leaves a single
  quantified variable and no parameter, the remaining sentence, of any degree,
  is decided by {ref "hex-rcf"}[the univariate procedure].

```lean
example : ∀ x y : ℝ,
    y = 2 * x + 1 → y ^ 3 = (2 * x + 1) ^ 3 := by
  virtual_subst

example : ∃ x : ℝ,
    (∀ y : ℝ, y ^ 2 + x * y + 1 > 0) ∧ x ^ 3 = 2 := by
  virtual_subst
```

In the second goal the inner quantifier is quadratic and is eliminated, and
the cubic residual in `x` goes to the univariate method.

`virtual_subst?` reports the route taken and the size of the elimination:

```lean
/--
info: Try this:
  [apply] virtual_subst
---
info: route: reflect (prenex) + rcf; 0 parameter(s)
  closed, 1 binder(s), 1 node(s)
-/
#guard_msgs (whitespace := lax) in
example : ∃ x : ℝ, x ^ 3 = 2 := by
  virtual_subst?
```

# Limits and failures
%%%
tag := "hex-virtual-subst-limits"
%%%

A quantified variable that occurs with degree three or more, with no Gauss
pivot and more than one variable left, is refused with `degreeExceeded`,
naming the variable:

```lean
/--
error: virtual_subst: degreeExceeded: `x` has degree 3,
above the quadratic bound 2
-/
#guard_msgs (whitespace := lax, substring := true) in
example : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by
  virtual_subst
```

The number of test points grows with the number of atoms at each step, and
substitution can multiply the size of the formula, so goals with many
quantified variables and many atoms can exceed the step budgets
`maxSteps`, `maxNodes` and `maxTerms`. These are options, as in
`virtual_subst (maxSteps := 1000)`.

A false goal is reported, not proved:

```lean
/--
error: virtual_subst: the closed computation is false; the
goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs (whitespace := lax) in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y := by
  virtual_subst
```

# Hypotheses
%%%
tag := "hex-virtual-subst-hypotheses"
%%%

Real variables of the local context are parameters and are universally
closed. `virtual_subst` uses only the hypotheses listed, as in
`virtual_subst [h]`; through `rcf` it also receives the hypotheses of the
context that are in the formula language. A false result computed without some
hypothesis leaves the goal undecided and names the hypotheses not used:

```lean
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by
  virtual_subst [h]

/--
error: virtual_subst: could not decide the goal: without
  the hypotheses it did not use, the closed computation
  is false. The goal may hold under them. Not used:
h : y ≠ 0
  it is not selected: `virtual_subst [h₁, …]` uses only
  the listed hypotheses
-/
#guard_msgs (whitespace := lax) in
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by
  virtual_subst
```

# What the kernel checks
%%%
tag := "hex-virtual-subst-kernel"
%%%

By default the elimination itself is the certificate: the kernel evaluates the
eliminator on the reified formula and applies the theorem that each step is
an equivalence. `(mode := .certificate)` instead replays a sign truth table
produced by compiled code, and `(mode := .refute)` proves a universal
sentence by a refutation of its negation.

The executable algorithm is Mathlib-free. Its correctness theorem follows the
formal treatment of quadratic virtual substitution by Scharager, Cordwell,
Mitsch and Platzer (FM 2021, in Isabelle/HOL), extended to arbitrary Boolean
structure and to Gauss pivots.

References: V. Weispfenning, _Quantifier elimination for real algebra — the
quadratic case and beyond_, AAECC 8 (1997); R. Loos and V. Weispfenning,
_Applying linear quantifier elimination_, The Computer Journal 36 (1993);
M. Scharager, K. Cordwell, S. Mitsch and A. Platzer, _Verified quadratic
virtual substitution for real arithmetic_, FM 2021.
