/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealTactic
import HexRCF.RealCoefficients.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "Deciding real arithmetic with `rcf`" =>
%%%
tag := "hex-real-tactic"
%%%

`rcf` decides statements about real numbers built from polynomial equations
and inequalities. The statement may combine them with `∧`, `∨`, `¬`, `→` and
`↔`, quantify over `ℝ` with `∀` and `∃` in any arrangement, and mention real
variables and hypotheses of the local context. On such a goal `rcf` either
proves it, reports that it is false, or explains why it could not decide it.
Every proof is checked by the Lean kernel and uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

The first-order theory of the real numbers with addition, multiplication and
order is decidable: this is Tarski's theorem, and the structures it applies to
are the real closed fields. `rcf` is a front-end over four decision procedures
for that theory, each of which produces a certificate that the kernel checks.
It needs no hints and no witnesses.

# Imports
%%%
tag := "hex-real-tactic-imports"
%%%

```
import HexRealTactic
import HexRCF.RealCoefficients.Pi
```

`import HexRealTactic` provides `rcf` with rational coefficients; it depends
on Mathlib. The second import adds closed real constants as coefficients:
square roots and other real roots of rationals, such as `√2`, and `π`, with
Mathlib's twenty-digit bounds (see
{ref "hex-real-tactic-constants"}[constants]). Every example in this chapter
is checked with both imports. The libraries are still incubating
in `hex-dev` and have not been released.

# A first look
%%%
tag := "hex-real-tactic-first-look"
%%%

Each of the following is one call. The first is the two-variable case of the
inequality of arithmetic and geometric means, the second is Cauchy–Schwarz in
the plane, and the third follows from the hypothesis by a nonlinear argument
that `linarith` cannot find.

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf

example (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤
      (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  rcf

example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by
  rcf
```

Existential statements need no witness, even when every witness is
irrational. Here two unit circles meet in a point above the axis, and
`x ^ 4 + 4x + 3`, whose minimum is `0` at `x = -1`, is nonnegative:

```lean
example : ∃ x y : ℝ, x * x + y * y = 1 ∧
    (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by
  rcf

example (x : ℝ) : x ^ 4 + 4 * x + 3 ≥ 0 := by
  rcf
```

Quantifiers may alternate. The first goal below is the shape of an `ε`–`δ`
argument, the second says that every nonnegative real has a square root, and
the third that the reals are dense:

```lean
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by
  rcf

example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf

example : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by
  rcf
```

An equivalence between a quantified formula and a quantifier-free one is a
statement of quantifier elimination. `rcf` checks it like any other goal:
here, the quadratic `y ^ 2 - x * y + a` is nonnegative for every `y` for some
choice of `x` exactly when `a ≥ 0`.

```lean
example (a : ℝ) :
    (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  rcf
```

# What `rcf` decides
%%%
tag := "hex-real-tactic-scope"
%%%

The goal must be a formula of the language described in
{ref "hex-real-tactic-language"}[the formula language of `rcf`]. In short:

* *Terms* are polynomials in real variables with integer and rational
  literal coefficients: `+`, `-`, `*`, division by a nonzero numeral, and
  powers with a literal natural exponent.
* *Atoms* compare two terms with `=`, `≠`, `<`, `≤`, `>` or `≥`.
* *Formulas* combine atoms with `True`, `False`, `¬`, `∧`, `∨`, `→` and `↔`,
  and quantify over `ℝ` with `∀` and `∃`, including bounded forms such as
  `∀ x > 0, …` and `∃ x ∈ Set.Ioc a b, …`.
* Real variables of the local context are *parameters*: the goal is proved
  for every value of them. Hypotheses of the local context that are formulas
  of the same language are used as assumptions (see
  {ref "hex-real-tactic-hypotheses"}[hypotheses]).

Closed constants such as `√2` and `π` may appear as coefficients of
one-variable goals (see {ref "hex-real-tactic-constants"}[constants]).
Square roots and absolute values of variables, division by a variable, `max`
and `min`, `Real.exp` and other functions are outside this language. Any other occurrence of such a
term makes the polynomial methods refuse the goal, and a hypothesis that
contains one is not used. {ref "hex-real-tactic-nonpolynomial"}[Non-polynomial
terms] shows how to bring such a goal into the language by hand.

# How `rcf` chooses a method
%%%
tag := "hex-real-tactic-dispatch"
%%%

`rcf` tries four methods in a fixed order and stops at the first that proves
the goal:

1. *Univariate* (`rcf (method := .rcf)`): the decision procedure of
   {ref "hex-rcf"}[HexRCF] for one quantified real variable. It isolates the
   real roots of the polynomials in the goal, checks the formula on each
   root and on each interval between them, and certifies the result with
   Sturm sequences. It applies when the goal has exactly one real
   quantifier, at its head, and mentions no real variable of the local
   context.
2. *Virtual substitution* (`virtual_subst`, see
   {ref "hex-virtual-subst"}[virtual substitution]): quantifier elimination for
   goals of degree at most two in each quantified variable, with any
   quantifier structure.
3. *Cylindrical algebraic coverings* (`nra`, see
   {ref "hex-coverings"}[coverings]): a block of `∀` or a block of `∃` over a
   quantifier-free body, in any degree.
4. *Cylindrical algebraic decomposition* (`cad`, see
   {ref "hex-cad"}[CAD]): any formula of the language, including quantifier
   elimination statements `P ↔ R`.

The order follows the measured cost of each method on goals it proves
([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#dispatch-order)).
Before trying a method, `rcf` reads the shape of the goal and skips methods
that cannot apply: the univariate method when there is not exactly one
quantified variable, `nra` when quantifiers alternate, and the three
polynomial methods when the goal contains a non-polynomial term. A method is
never skipped on a goal it could prove. Each attempt runs with a fresh
heartbeat budget; if it fails, its partial work is discarded and the next
method runs on the original goal.

To see what happened, turn on the dispatch trace. It shows the shape that
was read, which methods were skipped and why, and the wall time of each
attempt:

```lean
set_option trace.rcf.dispatch true in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf
```

The method tactics `virtual_subst`, `nra` and `cad` are also available on
their own; `rcf` adds no proof step beyond theirs.

# Options
%%%
tag := "hex-real-tactic-options"
%%%

* `rcf (method := .m)` runs only the method `m`, one of `.rcf`,
  `.virtualSubst`, `.nra` and `.cad`, even where the shape check would skip
  it, and reports that method's own error.
* `rcf (methods := [.m₁, …])` restricts the methods that dispatch may try.
  The order stays the dispatch order.
* `rcf (cells := n)` sets the cell budget of the `nra` search (default
  2,000).
* `rcf [h₁, …]` lists the hypotheses that virtual substitution uses. See
  {ref "hex-real-tactic-hypotheses"}[hypotheses].

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf (methods := [.cad])

example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by
  rcf (method := .nra) (cells := 20000)
```

When dispatch tries `nra`, it limits the size of the determinants the search
may build, because a hopeless search can otherwise run for minutes in
compiled code before it fails. A goal that needs the larger default limit is
proved by pinning the method. On the quartic below dispatch gives up on
`nra` at once, while the pinned method proves it:

```lean
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by
  rcf (method := .nra)
```

The error message of a dispatched `nra` that hits this limit says so.

# Reading the result
%%%
tag := "hex-real-tactic-failures"
%%%

An `rcf` call ends in one of three ways.

*Proved.* The goal is closed by a kernel-checked proof.

*False.* A method found the goal false by an exact computation. `rcf`
reports this only when the verdict covers the goal as stated: when the local
context has no hypothesis and no hints were given, every method decides the
same sentence, so no other method is tried.

```lean
/--
error: rcf: the goal is false, so no other method was
  tried.
rcf: failed: rcf: the existential sentence is false.
  Every relevant decomposition cell was checked and
  found false, so there is no witness
-/
#guard_msgs (whitespace := lax) in
example : ∃ x : ℝ, x * x < 0 := by
  rcf
```

*Undecided.* No method proved the goal. The error has one line per method,
in dispatch order, saying why it was skipped or how it failed:

```lean
/--
error: rcf: no method proved the goal.
rcf: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not applicable: it needs one block of quantifiers
  that are all `∀` or all `∃`
cad: not allowed by `methods`
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf (methods := [.nra])
```

The common reasons are:

* `not applicable`: the goal has a shape the method does not accept. The
  line says which.
* `degreeExceeded` (virtual substitution): a quantified variable occurs with
  degree above two, and the residual could not be handed on.
* `projection exceeds the degree budget` (`cad`) and `projection determinant
  budget exhausted` (`nra`): the polynomials produced by projection grew
  beyond the method's limits.
* `cell budget exhausted` (`nra`): the search visited more cells than
  allowed; raise `cells`.
* `real-formula: …`: the goal contains something outside the formula
  language, such as `p / q` with `q` a variable.

A method that found the goal false *without using some hypothesis* does not
report the goal false: the hypothesis it ignored may be what makes the goal
true. It says `could not decide the goal` and names each hypothesis it did not
use and why. Here `|x|` is outside the formula language, so `cad` decides the
goal without `h`, finds it false for `x = 0`, and reports that it could not
decide it:

```lean
/--
error: cad: could not decide the goal: without the
  hypotheses it did not use, the goal is false for some
  value of the parameters. The goal may hold under them.
  Not used:
h : |x| < 1
  unsupported polynomial expression: `abs` is not a
  polynomial operation
    |x|
-/
#guard_msgs (whitespace := lax) in
example (x : ℝ) (h : |x| < 1) : ∃ y : ℝ, x * y = 1 := by
  rcf (method := .cad)
```

So a false verdict from `rcf` always means that the goal, with all its
hypotheses, is false.

# Hypotheses
%%%
tag := "hex-real-tactic-hypotheses"
%%%

The methods read hypotheses differently:

* The univariate method reads only the goal.
* `nra` uses, for a universal goal, every hypothesis of the local context
  that is a quantifier-free formula of the language over the real variables
  of the context. For an existential goal it uses none, and the goal may not
  mention real variables of the context.
* `cad` uses the same hypotheses as `nra`, and also on existential goals.
* Virtual substitution uses the hypotheses listed as hints `rcf [h₁, …]`.
  Without hints, dispatch first gives it the hypotheses `nra` and `cad` would
  use, and, if that fails, runs it again with none, since a hypothesis the
  goal does not need can raise its degree.

```lean
example (b : ℝ) (h : b ^ 2 < 4) :
    ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by
  rcf [h]

example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by
  rcf

example (x : ℝ) (hx : x * x = 1) :
    ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by
  rcf
```

Hypotheses about other types, and real hypotheses outside the language, are
not used. They never make a method report a true goal false.

# Constants: `π` and square roots
%%%
tag := "hex-real-tactic-constants"
%%%

With the coefficient import of {ref "hex-real-tactic-imports"}[imports],
`rcf` accepts closed real constants as coefficients of a one-variable goal:
square roots and other real roots of rationals, arithmetic combinations of
them, and `π`. The univariate method decides such a goal by exact arithmetic
in a real number field for algebraic constants, and by certified rational
bounds for `π`:

```lean
example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 > 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + Real.pi > 0 := by
  rcf

-- The discriminant π ^ 2 - 12 is negative.
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 := by
  rcf

example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by
  rcf
```

The univariate method needs exactly one quantified variable. The polynomial
methods do not read constants, so a goal with `π` and two variables is not
decided:

```lean
/--
error: rcf: no method proved the goal.
rcf: not applicable: it needs exactly one quantified real
  variable, and the goal has 2
virtual_subst: not applicable: the goal is not
  polynomial: it contains Real.pi
nra: not applicable: the goal is not polynomial: it
  contains Real.pi
cad: not applicable: the goal is not polynomial: it
  contains Real.pi
-/
#guard_msgs (whitespace := lax) in
example : ∀ x y : ℝ, x * Real.pi + y ^ 2 + 4 > 0 := by
  rcf
```

Algebraic constants are exact, so identities and non-strict comparisons
between them are decided. Bounds on `π` are finite, so the univariate method
proves a comparison involving `π` only when it holds with a margin that the
bounds resolve. Other constants, such as `Real.exp 1`, can be registered with
an enclosure of your own, as described in {ref "hex-rcf"}[HexRCF].

# Non-polynomial terms
%%%
tag := "hex-real-tactic-nonpolynomial"
%%%

A goal with `1 / x`, `Real.sqrt x` or `|x|` is outside the language of the
polynomial methods. The standard remedy is to replace the term by a fresh
variable and state the polynomial facts about it that the proof needs. For
`x + 1 / x ≥ 2` with `x > 0`, the fact is `x * t = 1` for `t = 1 / x`:

```lean
example (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  have h : x * (1 / x) = 1 := by field_simp
  generalize 1 / x = t at h ⊢
  rcf
```

The goal after `generalize` is a polynomial goal in `x` and `t`. It implies
the original, since `t` is replaced back by `1 / x`, so proving it is enough.
If the facts are too weak, `rcf` may find the generalized goal false; that
says nothing about the original goal. The usual facts are:

* `t = a / b`: `t * b = a`, given `b ≠ 0`.
* `t = Real.sqrt e`: `0 ≤ t` and `t ^ 2 = e`, given `0 ≤ e`.
* `t = |e|`: `0 ≤ t` and `t ^ 2 = e ^ 2`, or `t = e ∨ t = -e`.
* `t = max a b`: `a ≤ t`, `b ≤ t` and `t = a ∨ t = b`.

With these facts the generalized goal is equivalent to the original one, so
`rcf` also decides it.

# Performance
%%%
tag := "hex-real-tactic-performance"
%%%

All times below are wall-clock times on a shared development host, include
the kernel check, and depend on the host; they are observations, not
budgets.

* *Small goals.* On the twenty goals of the dispatch measurement, the
  univariate method takes 4 to 6 ms, virtual substitution 120 to 510 ms, and
  `nra` and `cad` from 0.2 s to several seconds
  ([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#dispatch-order),
  data in `reports/data/hex-real-tactic-dispatch.json`).
* *Goals from Mathlib, competitions and Zulip.* A study of 486 such goals
  ([kim-em/hex-dev#11365](https://github.com/kim-em/hex-dev/pull/11365),
  measured on the `rcf` front-end of kim-em/hex-dev#11284) found `rcf`
  typically takes 0.2 to 2 s, three to six times the time of `nlinarith` on
  goals both prove. On the polynomial miniF2F statements `rcf` proves 47 of
  55 and `nlinarith` without hints 28. On Mathlib's own `nlinarith` call
  sites both prove almost every goal, and `rcf` is about six times slower.
* *Larger goals.* Cost grows quickly with the number of variables and the
  degree; full CAD is doubly exponential in the number of variables in the
  worst case. In the study `rcf` timed out (60 s) on ten goals, among them
  Mathlib goals with eight to ten variables and many linear hypotheses that
  `nlinarith` proves in under 0.3 s. On 53 instances of the SMT-LIB QF\_NRA
  benchmarks it decides 27 within 900 s
  ([scoreboard](https://github.com/kim-em/hex-dev/blob/main/reports/data/hex-real-tactic-scoreboard.md)).

# `rcf`, `positivity`, `nlinarith` and `linear_combination`
%%%
tag := "hex-real-tactic-comparison"
%%%

Mathlib's tactics for real arithmetic solve different problems:

* `positivity` proves `0 < e`, `0 ≤ e` and `e ≠ 0` by the syntactic structure
  of `e`. It is fast, understands `Real.sqrt`, `Real.exp`, absolute values
  and many other functions, and uses no hypotheses beyond positivity facts
  about atoms.
* `nlinarith` multiplies pairs of hypotheses and hint terms and then calls
  `linarith`, which finds a nonnegative linear combination of the resulting
  facts that is contradictory. It is fast and treats any term it does not
  understand as an atom, but it is incomplete: many true inequalities need
  hints such as `sq_nonneg (x - y)`, and it gives no verdict when it fails.
  It proves goals of the form "hypotheses imply a comparison" and does not
  prove existential statements or disjunctions.
* `linear_combination e` proves an equality from equalities, given the
  coefficients `e`. `polyrith`, which found such coefficients with an
  external computer algebra service, no longer works in Mathlib.

`rcf` is a decision procedure for its fragment. It needs no hints, proves
existential, disjunctive, alternating and `↔` statements, and tells true
from false goals. It is slower, and only polynomial in the variables.

`rcf` runs only its own methods. It does not try `positivity` or
`nlinarith` first. To use the fast tactics where they apply and `rcf`
otherwise, combine them:

```lean
example (x : ℝ) : 0 ≤ Real.exp x + x ^ 2 := by
  first | positivity | nlinarith | rcf

example (x : ℝ) : x ^ 4 + 4 * x + 3 ≥ 0 := by
  first | positivity | nlinarith | rcf
```

The first goal is closed by `positivity`, which `rcf` could not do since
`Real.exp x` is outside its language. In the second, `positivity` and
`nlinarith` fail and `rcf` proves it. A project can name the combination
with a macro:

```lean
macro "real_arith" : tactic =>
  `(tactic| first | positivity | nlinarith | rcf)

example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by
  real_arith
```

As a rule of thumb: try `positivity` for sign goals, `nlinarith` for
inequalities a short product argument proves, and `rcf` for the rest, in
particular when a quantifier, a disjunction or an existential is involved,
when `nlinarith` needs hints you cannot find, or when you want to know
whether the goal is true at all.

# What the kernel checks
%%%
tag := "hex-real-tactic-trust"
%%%

`rcf` adds no trusted step. Each method searches outside the kernel, by
compiled code, and produces a certificate: sign tables and root counts for
the univariate method, an exact quantifier elimination for virtual
substitution, a covering of the space by cells or an exact model for `nra`,
and a decomposition with sample points for `cad`. The kernel replays the
certificate and applies the method's soundness theorem. No `native_decide`,
no `Lean.ofReduceBool` and no new axiom is involved:

```lean (name := realTacticAxioms)
theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf

#print axioms amGm
```
```leanOutput realTacticAxioms
'amGm' depends on axioms: [propext, Classical.choice, Quot.sound]
```
