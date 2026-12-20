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

`virtual_subst` eliminates quantified variables that occur with degree at
most two, by substituting finitely many symbolic test points. It handles any
arrangement of quantifiers and symbolic parameters. It is one of the methods
of {ref "hex-real-tactic"}[`rcf`], and lives in `HexVirtualSubstTheory`.

# Eliminating a quadratic variable
%%%
tag := "hex-virtual-subst-examples"
%%%

The simplest elimination criterion: `x ^ 2 = a` has a real solution exactly
when `a ≥ 0`.

```lean
example : ∀ a : ℝ, (∃ x : ℝ, x ^ 2 = a) ↔ a ≥ 0 := by
  virtual_subst
```

The general quadratic equation, including the cases where it is linear or
constant, which are easy to forget:

```lean
example : ∀ a b c : ℝ,
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔
      (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨
      (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by
  virtual_subst
```

A hypothesis about a parameter. A quadratic with negative discriminant has
no real root, so it keeps the sign of its leading coefficient:

```lean
example (b : ℝ) (h : b ^ 2 < 4) :
    ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by
  virtual_subst [h]
```

A cubic that succeeds. No variable of degree two remains to eliminate, but
the goal is a sentence in one variable, so it is handed to the univariate
procedure of {ref "hex-rcf"}[HexRCF]. `virtual_subst?` reports the route
taken:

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

A cubic that fails, although it is true. With the outer bound variable `y`,
the residual is not a one-variable sentence, so it cannot be handed on:

```lean
/--
error: virtual_subst: degreeExceeded: `x` has degree 3,
above the quadratic bound 2
-/
#guard_msgs (whitespace := lax, substring := true) in
example : ∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y := by
  virtual_subst
```

`rcf` proves this goal with {ref "hex-cad"}[`cad`].

# Using `virtual_subst`
%%%
tag := "hex-virtual-subst-usage"
%%%

Quantifiers may alternate, and the formula may have any Boolean structure:

```lean
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by
  virtual_subst

example : ∃ x : ℝ,
    (∀ y : ℝ, y ^ 2 + x * y + 1 > 0) ∧ x ^ 3 = 2 := by
  virtual_subst
```

In the second goal the inner quantifier is quadratic and is eliminated, and
the cubic residual in `x` goes to the univariate procedure.

A high degree elsewhere in the formula is not an obstacle when the variable
being eliminated occurs linearly in an equation with a constant coefficient.
Here `y = x ^ 5 / 3` is substituted directly:

```lean
example : ∀ x : ℝ, ∃ y : ℝ, 3 * y = x ^ 5 := by
  virtual_subst
```

## Hypotheses
%%%
tag := "hex-virtual-subst-hypotheses"
%%%

Real variables of the local context are parameters: the goal is proved for
all of their values. `virtual_subst` uses only the hypotheses you list, as in
`virtual_subst [h]`. Run through `rcf` without hints, it receives the
hypotheses of the context that are in the formula language (see
{ref "hex-real-tactic-hypotheses"}[hypotheses in `rcf`]). A false result
computed without some hypothesis leaves the goal undecided and names the
hypotheses not used:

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

## Results and failures
%%%
tag := "hex-virtual-subst-limits"
%%%

When every elimination succeeds, the method decides the goal: it proves a
true goal and reports a false one. A false verdict is a diagnostic, not a
proof of the negation:

```lean
/--
error: virtual_subst: the closed computation is false; the
goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs (whitespace := lax) in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 > 2 * x * y := by
  virtual_subst
```

It fails in three ways:

* `degreeExceeded`: the next elimination the quantifier structure requires
  is of a variable with degree three or more and no linear equation to
  substitute, and the residual cannot be handed to the univariate procedure.
  The message names the variable and its degree.
* Formula growth. The number of test points grows with the number of atoms,
  and each substitution can multiply the size of the formula. The budgets
  bound this: `maxSteps` (default 100000) the test points of one
  elimination, and `maxNodes` and `maxTerms` (default 1000000 each) the
  formula nodes and polynomial terms. They can be raised on a direct call, as
  in
  `virtual_subst (maxSteps := 1000000)`. Through `rcf` the defaults apply.
* Time: the elimination stops at `maxHeartbeats`. A residual handed to the
  univariate procedure also has a guard on its number of dense coefficients
  (see {ref "hex-real-tactic-limits"}[limits]).

Within a block of like quantifiers the variables may be eliminated in any
order. For a prenex goal the tactic ranks them, and when the elimination in
ranked order is declined, retries in the order of the goal
(`(reorder := false)` turns the ranking off). The order is a heuristic: when
one order fails, rewriting the goal so that another variable comes first can
succeed.

# How elimination works
%%%
tag := "hex-virtual-subst-method"
%%%

The method is Weispfenning's quadratic virtual substitution. Given
`∃ x, φ(x, y)` with `φ` quantifier-free and `x` of degree at most two in
every atom, it computes a quantifier-free `ψ(y)` equivalent to it for every
value of the parameters `y`. A universal quantifier is eliminated as
`¬ ∃ x, ¬ φ`. The degree condition is checked at each step, for the variable
being eliminated: a substitution can raise the degree of the variables that
remain.

Fix the parameters. The real roots of the atoms of `φ` that do not vanish
identically in `x` cut the line into finitely many points and open
intervals. Every atom has constant sign on each piece; an atom that vanishes
identically has sign zero everywhere and contributes no root. So
`∃ x, φ(x)` holds exactly when `φ` holds at one of finitely many *test
points*:

* `-∞`, standing for every sufficiently negative `x`;
* each root `r` of each atom;
* `r + ε`, standing for every `x` slightly larger than `r`.

Neither `-∞` nor `r + ε` is a real number; each stands for the values of `x`
on one piece. For an atom `a x² + b x + c` the roots are given symbolically
by the quadratic formula, under the guard `a ≠ 0 ∧ b² - 4ac ≥ 0`, together
with the linear case `a = 0 ∧ b ≠ 0` (root `-c/b`). When `a = b = 0` the atom
is a condition on the parameters alone and contributes no test point. The
test points are never computed as numbers. The result of the elimination is
the disjunction, over the test points, of the guard of the point and of `φ`
with the point substituted *virtually*:

* at a root `r = (u + v √d) / w`, an atom `q` of degree at most two becomes
  a condition on the parameters. Write
  `w² q((u + v √d) / w) = U + V √d`, with `U` and `V` polynomials in the
  parameters. Since `w² > 0`, `q(r)` has the sign of `U + V √d`, which is
  decided by cases on the signs of `U`, `V` and `U² - V² d`;
* at `r + ε`, the sign of an atom is that of the first of the atom and its
  successive derivatives that does not vanish at `r`, and zero if all vanish;
* at `-∞`, the sign is read off the coefficients from the leading one down,
  with the parity of the degree.

The result is a polynomial formula with no radicals, so the next quantifier
can be eliminated in the same way. Three refinements reduce the work or
extend the degree bound:

* *Restricted elimination sets.* When a top-level conjunct of `φ` is an
  equation `p = 0` one of whose coefficients in `x` is a nonzero constant,
  `p` does not vanish identically in `x` for any value of the parameters.
  Every solution is then a root of `p`, so the roots of `p` are the only test
  points needed.
* *Gauss elimination.* An equation `b x + c = 0` with `b` a nonzero integer,
  as a conjunct, determines `x`: `∃ x, φ` is equivalent to `φ` at `x = -c/b`,
  whatever the degree of `x` elsewhere in `φ`.
* *Hand-off to the univariate procedure.* When the elimination stops with a
  single quantified variable and no parameter left, the remaining sentence is
  decided by {ref "hex-rcf"}[the univariate procedure].

The tactic first closes the parameters universally, so eliminating every
quantifier leaves a closed formula, which is evaluated by exact rational
arithmetic. The default route tries to eliminate the quantifiers where they
stand in the formula, and otherwise brings the goal to prenex form first: a
prefix of quantifiers followed by a quantifier-free formula.

# What the kernel checks
%%%
tag := "hex-virtual-subst-kernel"
%%%

By default the elimination itself is the certificate. The kernel evaluates
the eliminator on the reified formula, step by step, and applies the theorem
that each step is an equivalence, together with the univariate certificate
when the residual is handed on. The tactic has two other proof modes, which
`rcf` does not use. `(mode := .certificate)` has compiled code propose the
output of the elimination, and the kernel checks it, with a sign table when
it is small. `(mode := .refute)` proves a universal sentence by a refutation
of its negation. The
[SPEC](https://github.com/kim-em/hex-dev/blob/main/HexVirtualSubst/SPEC/hex-virtual-subst.md)
describes both.

The executable algorithm is Mathlib-free. Its correctness theorem follows the
formal treatment of quadratic virtual substitution by Scharager, Cordwell,
Mitsch and Platzer, an Isabelle/HOL development with exported code. The Hex
version applies the test-point argument directly to Boolean formulas, without
requiring a conversion to disjunctive normal form, and adds Gauss pivots and
the univariate hand-off.

References: V. Weispfenning, _Quantifier elimination for real algebra — the
quadratic case and beyond_, AAECC 8 (1997); R. Loos and V. Weispfenning,
_Applying linear quantifier elimination_, The Computer Journal 36 (1993);
M. Scharager, K. Cordwell, S. Mitsch and A. Platzer, _Verified quadratic
virtual substitution for real arithmetic_, FM 2021.
