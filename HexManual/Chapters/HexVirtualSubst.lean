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

The quadratic guard contributes `a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0`. With
`a = 0`, a nonzero `b` gives a linear root, and `a = b = 0` leaves the
condition `c = 0`.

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

The non-strict inequality, equivalent to `(x - y) ^ 2 ≥ 0`, is proved:

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  virtual_subst
```

Quantifier elimination can stop for any of the following reasons:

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

# The executable library
%%%
tag := "hex-virtual-subst-api"
%%%

Import `HexVirtualSubst` to compute elimination results, inspect residuals,
or check certificates directly. The executable API is Mathlib-free and
returns data or Boolean verdicts. `HexVirtualSubstTheory` supplies their
semantics over `ℝ` and the `virtual_subst` tactic, which reifies the goal and
builds a proof from the relevant kernel-checked computation (see
{ref "hex-virtual-subst-kernel"}[the Mathlib correspondence]).

The library works on the list form of
{ref "hex-real-formula"}[HexRealFormula]: a polynomial is a list of terms,
each an exponent vector over the coordinates and an integer coefficient. The
atom polynomials use the sparse term lists of {ref "hex-mv-poly"}[HexMvPoly].
Coordinates are zero-based. In `Kernel.elim n φ`, each exponent vector has
length `n + 1`, and the step eliminates coordinate `n`. In
`Kernel.qe n qs φ`, coordinates `0` through `n - 1` are free and the
following coordinates correspond to `qs`, outermost first. Within a block of
like quantifiers, the prefix driver may move a chosen binder to the last slot
before eliminating it. The examples below use

```lean
open Hex.VirtualSubst Hex.RealFormula
```

## Eliminating one variable
%%%
tag := "hex-virtual-subst-elim"
%%%

Take `∃ x, a * x > 1`, with `a` free. The coordinates are `[a, x]`, so the
polynomial `a * x - 1` is the list `[([1, 1], 1), ([0, 0], -1)]`, and
`.atom p .gt` is the atom `p > 0`. Eliminating `x`, the last coordinate,
leaves the single coordinate `[a]`, and the result `.atom [([1], 1)] .ne` is
`a ≠ 0`:

```lean
#guard Kernel.elim 1
  (.atom [([1, 1], 1), ([0, 0], -1)] .gt) ==
  .success (.atom [([1], 1)] .ne)
```

{docstring Hex.VirtualSubst.Kernel.elim}

{docstring Hex.VirtualSubst.ElimResult}

{docstring Hex.VirtualSubst.Reason}

{docstring Hex.VirtualSubst.Budget}

With the default budget, `Kernel.elim` declines `x ^ 3 = 2` because no Gauss
pivot applies. `.degreeExceeded 0 3 2` identifies coordinate `0`, the first
offending atom's degree `3`, and the bound `2`:

```lean
#guard Kernel.elim 0
  (.atom [([3], 1), ([0], -2)] .eq) ==
  .declined (.degreeExceeded 0 3 2)
```

The proved semantics is over `ℝ`. The test-point construction covers degree
at most two in the eliminated coordinate. Cubic virtual substitution would
require cubic root descriptions or Thom encodings, degeneration and
clustering rules, new substitution tables and a completeness proof, revised
degree and complexity bounds, and independent fixtures. The guard filter
drops points whose guards fold to `false`, and {name Hex.VirtualSubst.Root.reduce}`Root.reduce` drops a
quadratic coefficient that matches the root's recorded zero coefficient.
Higher-degree inputs may still admit a Gauss pivot or the tactic's
univariate hand-off to HexRCF.

{name Hex.VirtualSubst.Kernel.elimForall}`Kernel.elimForall` eliminates
a universal quantifier as `¬ ∃ ¬`. For typed formulas,
{name Hex.VirtualSubst.elim}`elim` eliminates an existential, and
{name Hex.VirtualSubst.elimQuant}`elimQuant` takes the quantifier explicitly:

{docstring Hex.VirtualSubst.elim}

## Test points and substitution
%%%
tag := "hex-virtual-subst-test-points"
%%%

Use these routines on a valid formula of arity `n + 1` whose normalized atom
polynomials have degree at most two in coordinate `n`.

{docstring Hex.VirtualSubst.Root}

{docstring Hex.VirtualSubst.Point}

{docstring Hex.VirtualSubst.TestPoint}

{docstring Hex.VirtualSubst.testPoints}

For `x ^ 2 - 2 = 0`, `testPoints` returns the unrestricted set: negative
infinity, the roots `±√8 / 2`, and the right-hand interval of each root. The
zero linear coefficient suppresses the linear branch.

```lean
#guard (testPoints 0
  (.atom [([2], 1), ([0], -2)] .eq)).length == 5
```

{name Hex.VirtualSubst.Kernel.elimSet}`Kernel.elimSet` selects the first
equation it finds among the required conjuncts with a coefficient of `1`,
`x` or `x ^ 2` that is a nonzero integer independent of the parameters. It
returns that equation's finite root points whose guards do not fold to
`false`. If no such equation is found, it returns `testPoints`. For
`x ^ 2 - 2 = 0`, the restricted set has two points:

```lean
#guard (Kernel.elimSet 0
  (.atom [([2], 1), ([0], -2)] .eq)).length == 2
```

{docstring Hex.VirtualSubst.substitute}

Take `δ > 0 ∧ 2 * δ < ε` from the earlier example, with coordinates
`[ε, δ]`. Its test points are negative infinity, the root `δ = 0` of the
first atom, the root `δ = ε / 2` of the second, and the point immediately
right of each root, all with the guard `true`. Consider the test point
immediately right of `δ = 0`. Substituting it into the first atom gives
`true`. Substituting it into the second gives `-ε < 0`, that is `ε > 0`. For
each positive `ε`, every `δ` in a sufficiently small interval to the right of
zero satisfies both atoms. Every other point gives `false`:

```lean
#guard
  let φ : Formula :=
    .and (.atom [([0, 1], 1)] .gt)
      (.atom [([0, 1], 2), ([1, 0], -1)] .lt)
  let ts := testPoints 1 φ
  ts.all (·.guard == .tt) &&
    ts.map (fun t => substitute 1 t.point φ) ==
      [.ff, .ff, .atom [([1], -1)] .lt, .ff, .ff]
```

`substitute` replaces each atom and folds the surrounding connectives.
Elimination conjoins each substituted formula with its point's guard and
disjoins the results.

## Prefixes, residuals and decisions
%%%
tag := "hex-virtual-subst-qe"
%%%

{docstring Hex.VirtualSubst.Kernel.qe}

{docstring Hex.VirtualSubst.Kernel.Outcome}

{docstring Hex.VirtualSubst.Kernel.decide?}

`Kernel.qe` returns the remaining prefix, current matrix and reason when
validation or elimination declines. In `∀ y, ∃ x, x ^ 2 = y ^ 3 - y`,
eliminating `x` leaves `∀ y, y ^ 3 - y ≥ 0`, and `y` has degree three:

```lean
#guard Kernel.qe 0 [.forallReal, .existsReal]
  (.atom [([0, 2], 1), ([3, 0], -1), ([1, 0], 1)] .eq) ==
  .residual [.forallReal]
    (.atom [([3], 1), ([1], -1)] .ge)
    (.degreeExceeded 0 3 2)
```

The default tactic's prenex route can pass that closed one-binder residual
to HexRCF. The residual is false, for example at `y = 1/2`.
`Kernel.decide?` evaluates a successful result at free arity zero and
returns `none` for a residual. It returns `some true` for the non-strict
inequality `x ^ 2 + y ^ 2 ≥ 2 * x * y`, which is equivalent to
`(x - y) ^ 2 ≥ 0`:

```lean
#guard Kernel.decide? [.forallReal, .forallReal]
  (.atom [([2, 0], 1), ([1, 1], -2), ([0, 2], 1)] .ge) ==
  some true
```

Use {name Hex.VirtualSubst.qe}`qe` with
{name Hex.RealFormula.Prenex}`Prenex n`. Its
{name Hex.VirtualSubst.QeOutcome}`QeOutcome n` carries either `QF n` or a
remaining `Prenex n` with a reason:

{docstring Hex.VirtualSubst.qe}

{docstring Hex.VirtualSubst.QeOutcome}

Quantifiers under connectives are given as a tree:

{docstring Hex.VirtualSubst.Kernel.Tree}

{name Hex.VirtualSubst.Kernel.nested}`Kernel.nested n` eliminates a
`Kernel.Tree` from the inside out and returns a quantifier-free formula at
free arity `n` or a decline reason.
{name Hex.VirtualSubst.Kernel.decideTree}`Kernel.decideTree` runs at free
arity zero and returns the truth value on success or `none` on a decline. For
`(∃ x, x ^ 2 = a) ∧ a > 0`, with `a` free, the quantified leaf has the
coordinates `[a, x]` and the other leaf only `[a]`:

```lean
#guard Kernel.nested 1
  (.and
    (.quant .existsReal
      (.body (.atom [([0, 2], 1), ([1, 0], -1)] .eq)))
    (.body (.atom [([1], 1)] .gt))) ==
  .success (.and (.atom [([1], 1)] .ge)
    (.atom [([1], 1)] .gt))
```

## Certificates
%%%
tag := "hex-virtual-subst-certificates"
%%%

List one proposal per quantifier in outermost-first order. The checker works
from the inside out, regenerates each elimination, and replays the supplied
trace. It checks the proposal's arity and budgets, then accepts syntactic
equality with the replay result or agreement on every row of the bounded
sign table for both formulas' normalized atom polynomials.

{docstring Hex.VirtualSubst.Proposal}

{docstring Hex.VirtualSubst.Kernel.checkElim}

{docstring Hex.VirtualSubst.Kernel.checkPrefix}

{docstring Hex.VirtualSubst.Kernel.decideCert}

{docstring Hex.VirtualSubst.produce}

{docstring Hex.VirtualSubst.Kernel.failure}

For `∃ x, a * x > 1`, `produce` returns a single proposal with output
`a ≠ 0`. The proposal
`a > 0` is rejected: at `a = -1` the exact output `a ≠ 0` holds and the
proposal does not. `Kernel.failure` reports `(1, .certificateRejected)`,
where `1` is the zero-based coordinate of `x`:

```lean
#guard produce 1 [.existsReal]
  (.atom [([1, 1], 1), ([0, 0], -1)] .gt) ==
  some [{ output := .atom [([1], 1)] .ne }]

#guard Kernel.failure 1 [.existsReal]
  (.atom [([1, 1], 1), ([0, 0], -1)] .gt)
  [{ output := .atom [([1], 1)] .gt }] ==
  some (1, .certificateRejected)
```

A proposal need not be the exact output. The exact elimination of
`∃ x, x ^ 2 = a` is `a ≥ 0`. The proposal `a > 0 ∨ a = 0` is accepted,
because the two agree on every row of the sign table of `a`:

```lean
#guard Kernel.checkPrefix 1 [.existsReal]
  (.atom [([0, 2], 1), ([1, 0], -1)] .eq)
  [{ output := .or (.atom [([1], 1)] .gt)
      (.atom [([1], 1)] .eq) }] ==
  some (.or (.atom [([1], 1)] .gt)
    (.atom [([1], 1)] .eq))
```

## Refutations
%%%
tag := "hex-virtual-subst-refutations"
%%%

Successful elimination produces a quantifier-free formula equivalent to the
quantified input at every valuation of the free coordinates. An accepted
refutation proves less: it establishes that the matrix has no satisfying
valuation.
{name Hex.VirtualSubst.Kernel.checkRefute}`Kernel.checkRefute` checks
such a refutation. A certificate may
eliminate a coordinate exactly, swap coordinates, split a conjunct into
cases, or close the current branch with a leaf.
{name Hex.VirtualSubst.Kernel.proveForall}`Kernel.proveForall` checks a
refutation of the negated matrix, and
{name Hex.VirtualSubst.Kernel.refuteSentence}`Kernel.refuteSentence` checks
that the prefix is entirely universal. A refutation yields no
quantifier-free formula, so it cannot compute the condition under which an
existential holds.

{docstring Hex.VirtualSubst.Refutation}

{docstring Hex.VirtualSubst.Leaf}

{docstring Hex.VirtualSubst.Kernel.checkRefute}

{docstring Hex.VirtualSubst.Kernel.proveForall}

{docstring Hex.VirtualSubst.Kernel.refuteSentence}

{docstring Hex.VirtualSubst.produceRefute}

A refutation may weaken the matrix instead of eliminating it. For
`∃ x, x > 0 ∧ (x ≤ 0 ∧ x ^ 3 = 2)`, a leaf can cite the first two conjuncts.
The whole matrix implies `x > 0 ∧ x ≤ 0`, and `.leaf (.clash 0 1)` checks
that these two comparisons have no common sign. That implication suffices to
refute the original matrix, which `Kernel.elim` declines because of the
cubic:

```lean
#guard
  let φ : Formula :=
    .and (.atom [([1], 1)] .gt)
      (.and (.atom [([1], 1)] .le)
        (.atom [([3], 1), ([0], -2)] .eq))
  Kernel.checkRefute 0 φ (.leaf (.clash 0 1)) &&
    Kernel.elim 0 φ == .declined (.degreeExceeded 0 3 2)
```

{name Hex.VirtualSubst.Psatz.produce}`Psatz.produce` searches for a
refutation of a conjunct list. It can close trivial branches directly and
uses linear programming for Positivstellensatz leaves, reconstructing
solutions over `ℚ` and checking those leaves with
{name Hex.VirtualSubst.Leaf.check}`Leaf.check`.

# The Mathlib correspondence
%%%
tag := "hex-virtual-subst-kernel"
%%%

`HexVirtualSubstTheory` proves the soundness of elimination and certificate
checking over `ℝ`. {name Hex.RealFormula.Kernel.Body.toProp}`Body.toProp`,
defined in `HexRealFormulaTheory`, interprets a list-form matrix by
evaluating each atom's integer term list at the real valuation. When the
valuation and exponent vectors have the same arity, this agrees with real
evaluation of the decoded {ref "hex-mv-poly"}[HexMvPoly] polynomial of
{ref "hex-real-formula"}[HexRealFormula]. A prefix and a tree extend this
interpretation with real quantifiers:

{docstring Hex.VirtualSubst.Kernel.prenexToProp}

{docstring Hex.VirtualSubst.Kernel.Tree.toProp}

## Elimination and residuals
%%%
tag := "hex-virtual-subst-correctness"
%%%

{docstring Hex.VirtualSubst.eliminate_correct}

Successful elimination and residuals preserve truth at each real valuation
of the free coordinates:

{docstring Hex.VirtualSubst.Kernel.elim_sound}

{docstring Hex.VirtualSubst.Kernel.qe_correct}

{docstring Hex.VirtualSubst.Kernel.qe_residual}

{docstring Hex.VirtualSubst.Kernel.nested_correct}

The typed versions state the same over {name Hex.RealFormula.QF}`QF n` and
{name Hex.RealFormula.Prenex}`Prenex n`, and a closed decision of `true`
proves the sentence:

{docstring Hex.VirtualSubst.elim_sound}

{docstring Hex.VirtualSubst.qe_correct}

{docstring Hex.VirtualSubst.qe_residual}

{docstring Hex.VirtualSubst.decide_correct}

## Certificates, refutations and the univariate hand-off
%%%
tag := "hex-virtual-subst-certificate-theorems"
%%%

{docstring Hex.VirtualSubst.Kernel.checkPrefix_correct}

If {name Hex.VirtualSubst.Kernel.checkRefute}`checkRefute` accepts, `∃ x, φ` is false at each
real valuation of the free coordinates. If {name Hex.VirtualSubst.Kernel.proveForall}`proveForall` accepts a
refutation of `¬φ`, then `φ` holds at every valuation.
{name Hex.VirtualSubst.Kernel.refuteSentence}`refuteSentence` also checks that the prefix is entirely
universal:

{docstring Hex.VirtualSubst.Kernel.checkRefute_sound}

{docstring Hex.VirtualSubst.Kernel.proveForall_sound}

{docstring Hex.VirtualSubst.Kernel.refuteSentence_sound}

The hand-off applies when prenex elimination of a closed sentence leaves
exactly one quantifier and the residual matrix decodes at arity one. If
{ref "hex-rcf"}[HexRCF] accepts a certificate for the translated residual,
residual equivalence transfers that proof to the original sentence:

{docstring Hex.VirtualSubst.RCF.check_sound}

## What the kernel checks
%%%
tag := "hex-virtual-subst-trust"
%%%

In the default reflection mode, the tactic tries compiled nested elimination
during elaboration and falls back to prenex elimination if the nested run
declines. The tactic builds a proof from the corresponding kernel-checked computation
and uses the reifier's equivalence to prove the original goal.

On the nested route, the kernel reduces
{name Hex.VirtualSubst.Kernel.decideTree}`Kernel.decideTree` and the tactic applies
{name Hex.VirtualSubst.decideScoped_correct}`decideScoped_correct`. On a complete prenex run, the
kernel checks the recorded coordinate exchanges, elimination steps and Gauss
batches. The tactic composes their equivalences and applies
{name Hex.VirtualSubst.traceDecide}`traceDecide` once the closed output evaluates to
`true`. With `set_option virtual_subst.trace false`, the kernel instead
reduces {name Hex.VirtualSubst.Kernel.decide?}`Kernel.decide?` under the chosen plan and the
tactic applies {name Hex.VirtualSubst.decideLit_correct}`decideLit_correct`. For a
one-quantifier residual, {name Hex.VirtualSubst.RCF.check}`RCF.check` reruns
prefix elimination under that plan and checks the univariate certificate.
The tactic applies {name Hex.VirtualSubst.RCF.checkLit_sound}`RCF.checkLit_sound`, the
variant of {name Hex.VirtualSubst.RCF.check_sound}`RCF.check_sound` that takes the
precomputed kernel parts.

In `(mode := .certificate)`, the compiled producer proposes an output for
each quantifier. The kernel reduces
{name Hex.VirtualSubst.Kernel.decideCert}`Kernel.decideCert`, which regenerates each
elimination, replays the proposal's rewrite trace, and checks the proposed
output against the replay result by syntactic equality or agreement on a
bounded sign table. {name Hex.VirtualSubst.decideCert_correct}`decideCert_correct` proves
the sentence when the result is `some true`. In `(mode := .refute)`, the
kernel reduces {name Hex.VirtualSubst.Kernel.refuteSentence}`Kernel.refuteSentence` and
{name Hex.VirtualSubst.refuteSentence_correct}`refuteSentence_correct` proves the
universal sentence. The `rcf` virtual-substitution method uses reflection,
and its `psatz` method also applies
{name Hex.VirtualSubst.refuteSentence_correct}`refuteSentence_correct`. The
[SPEC](https://github.com/kim-em/hex-dev/blob/main/HexVirtualSubst/SPEC/hex-virtual-subst.md)
describes the routes.

The quadratic virtual-substitution proof follows the formal treatment of
Scharager, Cordwell, Mitsch and Platzer, an Isabelle/HOL development with
exported code. The Hex version applies the test-point argument directly to Boolean formulas, without
requiring a conversion to disjunctive normal form, and adds Gauss pivots and
the univariate hand-off.

References: V. Weispfenning, _Quantifier elimination for real algebra — the
quadratic case and beyond_, AAECC 8 (1997); R. Loos and V. Weispfenning,
_Applying linear quantifier elimination_, The Computer Journal 36 (1993);
M. Scharager, K. Cordwell, S. Mitsch and A. Platzer, _Verified quadratic
virtual substitution for real arithmetic_, FM 2021.
