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

As for {ref "hex-real-tactic-imports"}[`rcf`], run files that use
`virtual_subst` through `lake build`, `lake lean <file>` or the editor. Plain
`lean` and `lake env lean` do not load the native libraries, so the tactic's
compiled code, including the hand-off to the univariate method, runs in Lean's
interpreter. On a strict linear system of eight inequalities with four
parameters and four existential quantifiers, which the tactic declines by its
size estimate, elaboration took 31 seconds under `lake env lean` against 3.6
seconds under `lake lean`, with about 58% of the profiler samples in the
interpreter.

# The problem it solves
%%%
tag := "hex-virtual-subst-problem"
%%%

Given a formula `∃ x, φ(x, y)` with `φ` quantifier-free and `x` of degree at
most two in every atom, virtual substitution computes a quantifier-free
formula `ψ(y)` equivalent to it for every value of the parameters `y`. A
universal quantifier is eliminated as `¬ ∃ x, ¬ φ`. The degree condition is
checked at each step, for the variable being eliminated; substitution can
raise the degree of the remaining variables. Within a block of like
quantifiers the variables may be eliminated in any order, and the tactic
picks a variable that it can eliminate.

The tactic first closes the real variables of the context universally, so
eliminating every quantifier leaves a closed formula, which is evaluated by
exact rational arithmetic. Each step is an equivalence, so when every
elimination succeeds the method decides the goal: it proves a true goal and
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
parameters. The real roots of the atoms of `φ` that are nonzero as
polynomials in `x` cut the line into finitely many points and open intervals,
and every atom has a constant sign on each piece; an atom that vanishes
identically has sign zero everywhere. So `∃ x, φ(x)` holds exactly when `φ` holds at
one of finitely many *test points*:

* `-∞`, standing for every sufficiently small `x`;
* each root `r` of each atom;
* `r + ε`, standing for every `x` slightly larger than `r`.

For an atom `a x² + b x + c` the roots are given symbolically by the
quadratic formula, under the guard `a ≠ 0 ∧ b² - 4ac ≥ 0`, together with the
degenerate cases `a = 0 ∧ b ≠ 0` (root `-c/b`) and `a = b = 0`. The test
points are never computed as numbers. The result of the elimination is the
disjunction, over the test points, of the guard of the point and of `φ` with
the point substituted *virtually*:

* at a root `(-b ± √D)/(2a)`, an atom `p(x) ⋈ 0` becomes a condition on the
  parameters: write `p` at the root as `(u + v √D) / w`, multiply by a
  positive even power of the denominator, and decide the sign of `u + v √D`
  by cases on the signs of `u` and `v` and of `u² - v² D`;
* at `r + ε`, the sign of an atom is that of the first of the atom and its
  successive derivatives that does not vanish at `r`, and zero if all vanish;
* at `-∞`, the sign is read off the coefficients from the leading one down,
  with the parity of the degree.

The result is a polynomial formula with no radicals, so the next quantifier
can be eliminated in the same way.

Two refinements extend the degree bound:

* *Gauss elimination.* An equation `b x + c = 0` with `b` a nonzero integer,
  as a conjunct of the matrix, determines `x`: `∃ x, φ` is equivalent to `φ`
  at `x = -c/b`, with no other test points, whatever the degree of `x`
  elsewhere in `φ`.
* *Hand-off to the univariate method.* When the elimination stops with a
  single quantified variable and no parameter left, the remaining sentence is
  decided by {ref "hex-rcf"}[the univariate procedure], which stops at
  `maxHeartbeats`.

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

When no remaining variable can be eliminated, because each occurs with
degree three or more and has no Gauss pivot, and the residual cannot be handed
to the univariate method, the tactic declines with `degreeExceeded`, naming
the variable:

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
an equivalence. `(mode := .certificate)` instead checks an output proposed by
compiled code, with a sign truth table that the kernel replays, and `(mode := .refute)` proves a universal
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
