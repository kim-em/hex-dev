/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealCoefficients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The `first | positivity | nlinarith | rcf` examples leave some
-- alternatives unused by design.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

#doc (Manual) "Deciding real arithmetic with `rcf`" =>
%%%
tag := "hex-real-tactic"
%%%

`rcf` proves statements about real numbers built from polynomial equations and
inequalities, with any arrangement of `∀` and `∃`, without hints and without
witnesses. Every proof is checked by the Lean kernel. When it does not prove a
goal, it reports that the goal is false, or says why it could not decide it:
for example, a method ran out of time, or the goal contains a term it cannot
read.

```
import HexRealCoefficients
```

`HexRealCoefficients` provides `rcf` together with closed constants such as
`√2` and `π`; `import HexRealTactic` gives `rcf` without them. Both libraries
are incubating in `hex-dev` and have not been released yet.

# A first look
%%%
tag := "hex-real-tactic-first-look"
%%%

An inequality that follows from a hypothesis by a nonlinear argument. Here
`2 * a * b ≤ a ^ 2 + b ^ 2 = 2`, because `(a - b) ^ 2 ≥ 0`; `rcf` needs no
hint to find this.

```lean
example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by
  rcf
```

A polynomial inequality whose proof needs the right factorization,
`x ^ 4 + 4 * x + 3 = (x + 1) ^ 2 * ((x - 1) ^ 2 + 2)`. The minimum is `0`, at
`x = -1`.

```lean
example (x : ℝ) : x ^ 4 + 4 * x + 3 ≥ 0 := by
  rcf
```

An existential statement with an irrational witness. Two unit circles, centred
at `(0, 0)` and `(1, 0)`, meet above the horizontal axis at `(1/2, √3/2)`. No
witness is supplied: `rcf` proves that one exists.

```lean
example : ∃ x y : ℝ, x * x + y * y = 1 ∧
    (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by
  rcf
```

Alternating quantifiers, and an equivalence. For some `x`, the quadratic
`y ^ 2 - x * y + a` in `y` is nonnegative for every `y` exactly when `a ≥ 0`.
If `a ≥ 0`, take `x = 0`. Conversely, setting `y = 0` gives `a ≥ 0`. A goal of
this form, a quantified formula equivalent to a quantifier-free one, is a
statement of quantifier elimination.

```lean
example (a : ℝ) :
    (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  rcf
```

Division by a variable. Strictly, `1 / x` is outside the polynomial language.
Since `0 < x`, `rcf` multiplies both sides by `x` and proves the equivalent
polynomial goal `2 * x ≤ x * x + 1` (see
{ref "hex-real-tactic-nonpolynomial"}[non-polynomial terms]).

```lean
example (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  rcf
```

A false goal is reported as false, with the reason:

```lean
/--
error: rcf: the goal is false, so no further method was
  tried.
  univariate  the existential sentence is false.
  Every relevant decomposition cell was checked and
  found false, so there is no witness
Its negation is proved (checked by rcf).
-/
#guard_msgs (whitespace := lax) in
example : ∃ x : ℝ, x * x < 0 := by
  rcf
```

# Using `rcf`
%%%
tag := "hex-real-tactic-usage"
%%%

## What goals it accepts
%%%
tag := "hex-real-tactic-scope"
%%%

The goal is a formula in the language described in
{ref "hex-real-tactic-language"}[the formula language of `rcf`]. In brief:

* *Terms* are polynomials in real variables with rational coefficients.
  Decimal literals such as `1.5` are allowed, and so is division by a nonzero
  numeral.
* *Atoms* compare two terms with `=`, `≠`, `<`, `≤`, `>` or `≥`.
* *Formulas* combine atoms with `¬`, `∧`, `∨`, `→` and `↔`. They quantify over
  `ℝ` with `∀` and `∃`, including bounded forms such as `∀ x > 0, …` and
  `∃ x ∈ Set.Ioc a b, …`.
* Real variables of the local context are *parameters*: the goal is proved
  for all of their values. Hypotheses of the context are used as assumptions
  (see {ref "hex-real-tactic-hypotheses"}[hypotheses]).

Goals with `1 / x`, `√x`, `|x|`, `max`, `min` and other functions are
outside this language. `rcf` brings many of them into it by replacing each
such term with a fresh variable and a constraint (see
{ref "hex-real-tactic-nonpolynomial"}[non-polynomial terms]). Closed constants
such as `√2` and `π` are handled as coefficients (see
{ref "hex-real-tactic-constants"}[constants]).

Quantifiers may alternate. The first goal below has the shape of an `ε`–`δ`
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

## Hypotheses and hints
%%%
tag := "hex-real-tactic-hypotheses"
%%%

Without hints, `rcf` uses the hypotheses of the local context that are
quantifier-free formulas of the language:

```lean
example (b : ℝ) (h : b ^ 2 < 4) :
    ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by
  rcf

example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by
  rcf

example (x : ℝ) (hx : x * x = 1) :
    ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by
  rcf
```

`rcf [h₁, …]` gives an explicit list instead. For `psatz` and virtual
substitution, the two methods that take hints, the list replaces the
automatic choice of hypotheses from the context; `rcf []` makes them choose
none. Antecedents written in the goal itself, as in `∀ x, x > 0 → …`, are
part of the goal and always count. When `rcf` purifies the goal, the
constraints it introduces are passed to both in addition to the list, even
with `rcf []`. A hypothesis the goal does not need can
make a method slower, so a short list can help. `nra` and `cad` always choose
their hypotheses from the context themselves. To see the effect of a hint,
pin the method:

```lean
example (b : ℝ) (h : b ^ 2 < 4) :
    ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by
  rcf (method := .virtualSubst) [h]
```

The methods differ in which hypotheses they read:

:::table +header
* * Method
  * Hypotheses used
* * univariate
  * None, except that the first hypothesis `a = c` or `c = a` giving a
    local `a` a closed value `c` lets the goal mention `a`.
* * `psatz`
  * The hints. Without hints, the hypotheses `nra` uses for a universal goal.
* * virtual substitution
  * The hints. Without hints, first the hypotheses `nra` and `cad` use, then,
    if that fails, none.
* * `nra`
  * For a universal goal, the hypotheses of the context in the language. For
    an existential goal, none, and the goal may not mention parameters.
* * `cad`
  * The hypotheses of the context in the language, for any goal.
:::

Hypotheses about other types are not used. A hypothesis with a term outside
the language, such as a division, is used after purification (see
{ref "hex-real-tactic-nonpolynomial"}[non-polynomial terms]). When a method
reaches a verdict without a hypothesis it dropped, it names that hypothesis
(see {ref "hex-real-tactic-failures"}[reading the result]).

## `rcf` and Mathlib's tactics
%%%
tag := "hex-real-tactic-comparison"
%%%

Mathlib's tactics for real arithmetic solve different problems:

* `positivity` proves `0 < e`, `0 ≤ e` and `e ≠ 0` from the syntactic
  structure of `e`. It is fast and understands `Real.sqrt`, `Real.exp`,
  absolute values and many other functions. It uses hypotheses only as sign
  facts about subterms.
* `nlinarith` adds the squares it detects, and products of pairs of
  hypotheses and hint terms, to the hypotheses, and then calls `linarith`.
  It is fast and treats any term it does not understand as an atom. It is
  incomplete: many true inequalities
  need hints such as `sq_nonneg (x - y)`, and it gives no verdict when it
  fails. It does not prove existential statements or disjunctions.
* `linear_combination e` proves an equality, or an inequality, from a
  combination `e` of hypotheses that you supply. (`polyrith`, which used to
  find such combinations through an external service, no longer works.)

Unlike these, `rcf` is built on decision procedures: the first-order theory
of the reals is decidable, and four of its five methods decide it on their
fragments. The implementation still has time and size limits, so a goal can
be left undecided (see {ref "hex-real-tactic-hard-goals"}[hard goals]). In
measurements it is slower than `positivity` and `nlinarith` on the goals
they prove, and they are not among its methods. To use the fast tactics
where they apply and `rcf` otherwise, combine them with `first`:

```lean
example (x : ℝ) : 0 ≤ Real.exp x + x ^ 2 := by
  first | positivity | nlinarith | rcf

example (x : ℝ) : x ^ 4 + 4 * x + 3 ≥ 0 := by
  first | positivity | nlinarith | rcf
```

The first goal is closed by `positivity`, the second by `rcf`. A project can
name the combination with a macro:

```lean
macro "real_arith" : tactic =>
  `(tactic| first | positivity | nlinarith | rcf)

example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by
  real_arith
```

As a rule of thumb: use `positivity` for sign goals, `nlinarith` for
inequalities that a short product argument proves, and `rcf` for the rest. In
particular, use `rcf` when a quantifier, a disjunction or an existential is
involved, when `nlinarith` needs hints you cannot find, or when you want to
know whether the goal is true at all.

## Constants: `√2` and `π`
%%%
tag := "hex-real-tactic-constants"
%%%

With `import HexRealCoefficients`, a one-variable goal may have closed real
constants as coefficients: square roots and other real roots of rationals,
arithmetic combinations of them, and `π`. Algebraic constants such as `√2` are
computed with exactly, in a real number field. `π` is known through certified
rational enclosures: Mathlib's twenty-digit bounds first, then finer bounds
from Machin's formula as needed.

```lean
-- (x - √2) ^ 2 ≥ 0, with equality at x = √2.
example : ∀ x : ℝ, x ^ 2 - 2 * Real.sqrt 2 * x + 2 ≥ 0 := by
  rcf

-- The discriminant π ^ 2 - 12 is negative.
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 := by
  rcf

example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by
  rcf
```

A comparison of constants alone works too. When both sides are irrational,
`rcf` first tries to split it at a rational `q`, proving `√2 + √3 < q` and
`q < √10` separately, which is often cheaper:

```lean
example : 3.1415 < Real.pi := by
  rcf

example : Real.sqrt 2 + Real.sqrt 3 < Real.sqrt 10 := by
  rcf
```

The support for `π` is incomplete. A goal is proved when finitely many
rational bounds on `π` certify it, as in the examples above, within the size
limits of the enclosure arithmetic. A statement that needs more than bounds,
such as an identity that holds only because of the exact value of `π`, is
not proved. Algebraic constants are exact, but their arithmetic
also has size limits (see {ref "hex-real-tactic-hard-goals"}[hard goals]).
Other constants, such as `Real.exp 1`, can be registered with a function
giving rational bounds of any requested precision and a proof that the bounds
contain the constant
([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealCoefficients/SPEC/hex-real-coefficients.md#registered-closed-constants)).

These constants are read only by the univariate method, which needs exactly
one real quantifier at the head of the goal. In a goal with several
variables, purification replaces `π` by a variable `t` with Mathlib's coarse
bounds `3.14 < t < 3.15`, which are not refined. This is enough when the goal
holds for every `t` in that range:

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + Real.pi > 3 := by
  rcf
```

`import HexRealTactic` alone gives `rcf` without the closed-coefficient
procedures and without the registration of `π`. Purification still works.

## Non-polynomial terms
%%%
tag := "hex-real-tactic-nonpolynomial"
%%%

When no method proves a goal that divides by an expression in its variables,
`rcf` first *clears* the denominators whose sign it knows, from a hypothesis,
an antecedent of the goal, or `positivity`: an order comparison needs each
divisor positive, an equation only nonzero. Each comparison becomes an
equivalent one without those divisions, such as `4 * a * b ≤ (a + b) ^ 2` for
the following, so a false verdict on it, from a method that read the
hypotheses that gave the signs, is a false verdict on the goal:

```lean
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / a + 1 / b ≥ 4 / (a + b) := by
  rcf
```

A divisor of unknown sign, one in a comparison under a quantifier inside the
goal, or more than eight divisors in one comparison, are left to purification.
`rcf (denominators := false)` turns clearing off.

When no method proves a goal that contains terms outside the language, `rcf`
*purifies* it. Each such term becomes a fresh variable with a constraint, and
the polynomial methods run again.

```lean
example : ∀ x : ℝ, |x| ≥ x := by
  rcf

example (x y : ℝ) (h : x ≤ y) : max x y = y := by
  rcf
```

Division, inverses, square roots, absolute values, `max`, `min` and powers
with a literal exponent are *interpreted*: the constraint determines the
value of the term exactly, including Lean's conventions `a / 0 = 0` and
`√e = 0` for `e < 0`. Other terms are *opaque*: `Real.exp x` gets only
`0 < t`, a cast `(n : ℝ)` of a natural number gets `0 ≤ t`, and `f x` gets no
fact at all. {ref "hex-real-tactic-language-purify"}[The formula language]
lists every constraint.

A proof of the purified goal proves the original goal. A failure after
purification decides nothing, since an opaque term loses information. Here
`Real.exp x ≥ 1` is true for `x ≥ 0`, but `0 < t` is not enough to prove
`t ≥ 1`:

```lean
/--
After purification (ρ₁ := Real.exp x (opaque terms
  generalized)):
  psatz          ladder exhausted at (k, D) = (4, 4); no
  Positivstellensatz certificate
  virtual_subst  the formula it read from the purified
  goal is false, which does not decide the goal
-/
#guard_msgs (whitespace := lax, substring := true) in
example (x : ℝ) (hx : 0 ≤ x) : Real.exp x ≥ 1 := by
  rcf
```

The remedy is to state the fact the proof needs as a hypothesis. It is
purified together with the goal:

```lean
example (x : ℝ) (hx : 0 ≤ x) (h : x + 1 ≤ Real.exp x) :
    Real.exp x ≥ 1 := by
  rcf
```

Purification replaces only terms that do not depend on a variable bound
inside the goal, other than the leading `∀` block. A term under an `∃`, such
as the `Real.exp y` in `∃ y, Real.exp y < y + 2`, is left in place, and the
methods refuse it. The exceptions are `|t|`, `max a b` and `min a b` in the
polynomial arithmetic of a comparison: such a comparison is rewritten by an
equivalence, so
`∀ ε > 0, ∃ δ > 0, ∀ x, |x| < δ → |x ^ 2| < ε` is read with `-δ < x ∧ x < δ`
and `-ε < x ^ 2 ∧ x ^ 2 < ε`, and a term inside arithmetic, as in
`|x| ^ 2 + |x| < ε`, is split on the sign of `x`. For the other terms, or
when you want to control exactly what `rcf` sees, prove the facts about the
term and generalize it yourself:

```lean
example (x : ℝ) (hx : 0 < x) :
    Real.exp x + 1 / Real.exp x ≥ 2 := by
  have h : Real.exp x * (1 / Real.exp x) = 1 := by
    field_simp
  have hp : 0 < Real.exp x := Real.exp_pos x
  generalize Real.exp x = t at h hp ⊢
  rcf
```

After `generalize`, the goal and hypotheses are

```
x t : ℝ
hx : 0 < x
h : t * (1 / t) = 1
hp : 0 < t
⊢ t + 1 / t ≥ 2
```

which `rcf` proves. This goal implies the original one, by taking
`t := Real.exp x`, so proving it is enough. If `rcf` finds it false, that
says nothing about the original goal.

# Reading the result
%%%
tag := "hex-real-tactic-failures"
%%%

An `rcf` call ends in one of three ways.

*Proved.* The goal is closed by a kernel-checked proof.

*False.* A method found the goal false by an exact computation, and `rcf`
stopped there. A pinned method reports its own verdict. For a goal with parameters, some values of the parameters
falsify the goal. A false verdict is a diagnostic computed by compiled code,
not a proof of the negation. In automatic dispatch `rcf` reports it only when the context cannot
constrain the goal: no hint list was given (not even `rcf []`), and a
conservative check finds nothing in the context that could constrain the
goal's variables, as for the false existential
{ref "hex-real-tactic-first-look"}[above].

*Undecided.* No method proved the goal, and `rcf` did not report it false.
The error has one line per method that ran, saying how it failed. Then come a
line for each method that does not accept the goal's shape, and one naming
the methods that `methods` excluded. An attempt that took a second or more
shows its time (`set_option rcf.times false` hides the times). With
hypotheses in the context, a method's own false verdict can appear on its
line: the methods read different hypotheses, so `rcf` goes on, and the error
says that the goal may be false. A false verdict after purification also
leaves the goal undecided. When there is a next step to try, the error ends
with it. A row that `rcf` shortens is shown in full by pinning its method.

```lean
/--
error: rcf: no method proved the goal.
  nra  not applicable: it needs one block of quantifiers
  that are all `∀` or all `∃`
  not allowed by `methods`: univariate, psatz,
  virtual_subst, cad
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf (methods := [.nra])
```

The common reasons a method gives are:

* `not applicable`: the method does not accept the goal's shape. The line
  says why.
* `` `y` has degree 5, above the quadratic bound 2`` (virtual substitution):
  a quantified variable has degree above two.
* `stopped at maxHeartbeats N, in <stage>`, or `stopped at its allowance of
  200000 under maxHeartbeats 0`: the method ran out of time. Raise
  `maxHeartbeats`, or pin the method (see
  {ref "hex-real-tactic-hard-goals"}[hard goals]).
* `kernel check timed out at maxHeartbeats N`, or the same `at its allowance
  of 200000 under maxHeartbeats 0`: the kernel stopped the method's replay of
  its certificate at its own limit. Raise `maxHeartbeats` as for a stop.
* `limit L = v reached`, or `L (uninterruptible-evaluation guard) exceeded`:
  the method reached a named limit (see
  {ref "hex-real-tactic-limits"}[limits]).
* a refusal of the formula language, such as `division by a non-constant
  expression is unsupported`, followed by the term.
* `could not decide the goal`: the method found the goal false without a
  hypothesis it dropped, so the goal may still hold. The message names the
  hypothesis and why it was dropped.

The last case looks like this. `|x|` is outside the language of `cad`, so
`cad` decides the goal without `h`, finds it false at `x = 0`, and reports
that it could not decide the goal:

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

# Choosing a method
%%%
tag := "hex-real-tactic-options"
%%%

`rcf` tries five methods in a fixed order and stops at the first that proves
the goal. Automatic dispatch skips a method whose shape requirement the goal
does not meet, as checked by {ref "hex-real-tactic-dispatch"}[the shape scan].
The degree bound of virtual substitution is not part of that scan: the method
checks it itself, for each variable as it is eliminated.

:::table +header
* * Method and option
  * Goals
* * univariate, `.rcf`
  * one real quantifier, at the head, or none (a dummy one is added);
    closed constants allowed
* * Positivstellensatz, `.psatz`
  * one block of `∀` at the head, or no quantifier, over a polynomial body
* * virtual substitution, `.virtualSubst`
  * any quantifiers; in general, degree at most two in each eliminated
    variable
* * cylindrical algebraic coverings, `.nra`
  * one block of `∀` or of `∃` at the head, or no quantifier, any degree; an
    `∃` block may not mention parameters
* * cylindrical algebraic decomposition, `.cad`
  * any formula, including `P ↔ R` with `R` quantifier-free
:::

Four of the methods are also tactics of their own: the univariate method is
`rcf` of {ref "hex-rcf"}[HexRCF], and the others are
{ref "hex-virtual-subst"}[`virtual_subst`], {ref "hex-coverings"}[`nra`] and
{ref "hex-cad"}[`cad`]. The Positivstellensatz method has no tactic of its own.
The exceptions to the degree bound of virtual substitution are described in
{ref "hex-virtual-subst-method"}[how elimination works].

The options are:

* `rcf (method := .m)` runs only the method `m`, even where the shape check
  would skip it, and reports that method's own error. A false verdict is
  checked as in dispatch: the report adds the evidence when it is verified,
  and says that it was not verified otherwise. It takes precedence over
  `methods`.
* `rcf (methods := [.m₁, …])` restricts the methods that dispatch may try.
  The order stays the dispatch order.
* `rcf [h₁, …]` gives the hints (see
  {ref "hex-real-tactic-hypotheses"}[hypotheses]).
* `rcf (purify := false)` turns off purification, and the special treatment
  of goals with no quantified variable described below.
* `rcf (denominators := false)` turns off clearing denominators (see
  {ref "hex-real-tactic-nonpolynomial"}[non-polynomial terms]).
* By default, a closed comparison of two irrational sides, such as
  `√2 + √3 < √10`, is first tried split at a rational `q` (see
  {ref "hex-real-tactic-constants"}[constants]). `rcf (separate := false)`
  skips the split.

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf (methods := [.cad])

example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by
  rcf (method := .nra)
```

The dispatch trace shows the quantifiers and parameters found in the goal,
which methods were skipped and why, and the wall time of each attempt.
`trace.rcf.limits` shows which
stages run under a heartbeat limit.

```lean
set_option trace.rcf.dispatch true in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf
```

# Hard goals
%%%
tag := "hex-real-tactic-hard-goals"
%%%

On a hard goal, a method usually runs until it reaches `maxHeartbeats`. Its
line in the error reads `stopped at maxHeartbeats N, in <stage>`, or
`kernel check timed out at maxHeartbeats N` when the kernel stopped its
replay, and `rcf` goes on to the next method with what is left. The attempts share the
declaration's budget, the cheaper methods first, and `rcf` keeps a fiftieth
of it for its report; a method reached once the budget is spent reads
`not tried: this call's maxHeartbeats was spent before it`. A single compiled
operation between two checks of the budget, such as one root isolation, can
run past the limit.

To spend more time on a goal:

* write `set_option maxHeartbeats N in` before the declaration. Inside the
  proof, as a tactic, `set_option maxHeartbeats` does not change the
  elaborator's limit of the running declaration; it changes the limit the
  kernel applies when it checks the proof, and the option from which three
  coefficient limits are computed (see {ref "hex-real-tactic-limits"}[limits]);
* pin the method you expect to succeed, with `(method := .m)`, so that no
  time is spent on the others. A pinned method runs with the declaration's
  own budget.

:::table +header
* * Setting
  * Effect
* * `maxHeartbeats N`, `N > 0`
  * the attempts share `N`, less a fiftieth kept for the report.
* * `maxHeartbeats 0`
  * the last applicable method runs without a limit, and every other attempt
    gets the default 200000. When no method applies to the goal as stated,
    the last method on the purified goal runs without a limit.
* * a pinned method under `maxHeartbeats 0`
  * that method runs without a limit.
:::

Two steps keep the default 200000 under `maxHeartbeats 0`, even when pinned
or last: the attempt to split a closed comparison at a rational, and the
second run of virtual substitution, without the hypotheses of the context.
Its first run, with them, gets the attempt's own budget, which is unlimited
only when it is the last attempt or pinned.

More time does not always help. Some steps of a method cannot be interrupted,
and the method declines them in advance (see
{ref "hex-real-tactic-limits"}[limits]). And some true goals are outside what
a method can certify: `cad`, for example, can decline a correct
quantifier-free answer that is not stated in terms of its projection
polynomials (see {ref "hex-cad"}[`cad`]).

Proof checking takes time too. After a method succeeds, the kernel checks
its proof, and a large proof can take seconds to check or end in
`(kernel) deterministic timeout`. The kernel's limit is also set by
`maxHeartbeats` (see {ref "hex-real-tactic-trust"}[what the kernel checks]).

## Limits
%%%
tag := "hex-real-tactic-limits"
%%%

The methods have no cell count or sample count limit on the goal. The table
lists the limits a user is most likely to meet. Most guard a single compiled
step that heartbeats cannot interrupt, such as one big-integer product. A
method that reaches one names it, and dispatch goes on to the next method.
The `rcf` error calls the guards that no option raises *fixed limits*. The
SPECs of the individual libraries list the remaining internal limits.

:::table +header
* * Method
  * Limit
  * Default
* * univariate
  * `reflected coefficient bits`: the numerators and denominators of a
    reflected value
  * 16384 bits
* * univariate
  * `polynomial coefficient bits`: an estimate of the cleared coefficients of
    a product of parsed polynomials, from its operands
  * 4096 bits
* * univariate
  * syntax nodes of a closed coefficient, or of a comparison outside the
    reflected syntax, which `rcf_ring` proves
  * 100000
* * univariate, closed coefficients
  * exponent or root degree of a closed coefficient
  * 64
* * univariate, closed coefficients
  * degree of the common number field of the algebraic coefficients
  * 64
* * univariate, closed coefficients
  * `coefficient bits`: a value in an algebraic number field
  * 2^18 bits
* * univariate, closed coefficients
  * `field operation bits`: one product or inverse in an algebraic number field
  * 2^23 bits
* * univariate, `π`
  * `coefficient bits` of an enclosure endpoint, or of the operands of one
    interval operation
  * 2^24 bits
* * all readers
  * `coefficient bits` of a rational that a reader evaluates in one step, such
    as a divisor `3 ^ 200000`, or of a denominator grown by products and
    powers
  * 2^18 bits
* * all readers
  * atoms and connectives in the formula after biconditionals are expanded
  * 20000
* * `psatz`
  * 3000 columns per linear program, a work count over the whole search, and
    at most eight splits of a non-strict hypothesis
  * fixed
* * virtual substitution
  * `maxSteps`: test points of one elimination; `maxNodes`, `maxTerms`:
    formula nodes and polynomial terms; options of `virtual_subst`
  * 100000; 1000000; 1000000
* * virtual substitution
  * `dense residual coefficients`: a residual handed to the univariate method
  * grows with the heartbeat limit (below)
* * `nra`, `cad`
  * `exportDegree`: the degree of the number field a sample is exported in
  * 64
* * `nra`, `cad`
  * `exportFuel`: refinements of a sample's isolating interval
  * 12
* * `nra`, `cad`
  * `dense coefficients`: the dense coefficient arrays of an input polynomial,
    checked before the search or the projection; the report of `rcf` keeps
    its remedy (below)
  * grows with the heartbeat limit (below)
* * `nra`, `cad`
  * `projection coefficients`: the dense coefficient arrays of a projection
    polynomial, checked before it is factored; the report of `rcf` keeps its
    remedy (below)
  * grows with the heartbeat limit (below)
:::

The three limits that grow with the heartbeat limit are 1000 times the
`maxHeartbeats` option in effect when the method computes them, where `0`
counts as 200000. When that option is `0` they are therefore 200000000, and
raising them from there needs a value above 200000. When `rcf` proves the
conjuncts of a goal separately under a finite budget, the option in effect for
each conjunct is at most what the declaration's budget has left.

Two examples of a method declining a step it could not interrupt:

```lean
/--
error: rcf: coefficient bits
  (uninterruptible-evaluation guard) exceeded:
  limit 262144, requested 262145
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.pi + Real.sqrt
    ((((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (64 : ℕ)) > 0 := by
  rcf (method := .rcf)
```

```lean
/--
error: rcf: reflected coefficient bits
  (uninterruptible-evaluation guard) exceeded:
  limit 16384
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ,
    (2 * x) ^ 20000 = (2 * x) ^ 20000 := by
  rcf (method := .rcf)
```

Outside the univariate method, the readers compute powers of numerals, such
as the `3 ^ 200000` in `x * 3 ^ 200000`, step by step like other products, so
they stop at `maxHeartbeats` rather than at a size limit.

# Performance
%%%
tag := "hex-real-tactic-performance"
%%%

A [study](https://github.com/kim-em/hex-dev/blob/main/reports/rcf-usefulness.md)
compared `rcf` with `nlinarith` without hints on goals from Mathlib, miniF2F,
compfiles and Lean Zulip. Each goal was printed as a standalone `example`,
keeping its real variables and real-arithmetic hypotheses. Each attempt ran
in its own process under `maxHeartbeats 0` and `Elab.async false`, with a
60 s wall-clock limit including the kernel check, at commit `99b871d30`:

:::table +header
* * Goals
  * `rcf`
  * `nlinarith`
* * miniF2F, polynomial
  * 51 of 55
  * 28
* * miniF2F, with division, `√`, `|·|` or `rpow`
  * 35 of 57
  * 3
* * Zulip questions where users were stuck
  * 38 of 45
  * 8
* * closed constants (`π`, `√2`, `√5`, …)
  * 31 of 33
  * 0
* * Mathlib's `nlinarith` call sites (55 checkable of 97 selected)
  * 55 of 55
  * 52
:::

`rcf` typically takes 0.2 to 3 s. On the goals both tactics prove, the
median ratio of their times is between 1.7 and 3.4 on most sources, 3.0 on
the Mathlib `nlinarith` call sites, and 5.3 on Mathlib goals with division,
roots or absolute values. Timeouts are its main failure: 35 of its 54
failures were 60 s timeouts, 30 of them on near-polynomial goals (with
division, `√`, `|·|` or `rpow`), most from competitions. The study's goals are
standalone renderings
of the originals, and its timings come from one shared host. The cost grows
quickly with the number of variables
and the degree. Cylindrical algebraic decomposition is doubly exponential in
the number of variables in the worst case.

# How `rcf` works
%%%
tag := "hex-real-tactic-internals"
%%%

The first-order theory of the real numbers with addition, multiplication and
order is decidable; this is Tarski's theorem, and the structures it applies to
are the real closed fields. `rcf` is a front-end over four decision procedures
for that theory, the univariate method, virtual substitution, `nra` and
`cad`, and over a search for Positivstellensatz certificates. Each method
searches by compiled code outside the kernel and produces a proof that the
kernel checks.

## Dispatch
%%%
tag := "hex-real-tactic-dispatch"
%%%

`rcf` scans the goal syntactically and skips the methods that cannot apply.
The automatic shape checks are:

* the univariate method, unless the goal has exactly one real quantifier, at
  its head, and either it mentions no variable of the context or some
  hypothesis `a = c` gives a variable a closed value `c` (the reader then
  needs such a hypothesis for each variable it meets). A goal with no quantifier at all is given to it under a dummy
  quantifier;
* `psatz`, unless the goal is one block of `∀` at its head;
* `nra`, when quantifiers alternate or are nested inside the formula, and for
  an existential goal that mentions parameters;
* the four polynomial methods, when the goal contains `Real.pi`,
  `Real.sqrt`, `Real.exp`, `Real.log`, a trigonometric function or a real
  power.

Other terms outside the language, such as `|x|` or `p / q`, reach the method
and are refused by its reader, with a message naming the term. The attempts
share the declaration's `maxHeartbeats`, which bounds the whole `rcf` call:
each runs with what the earlier ones left. If one fails, its partial work is
discarded and the next method runs on the original goal. The order follows
the measured cost of each method on goals it proves
([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#dispatch-order)).

When no method proves the goal and it divides by an expression in its
variables, `rcf` clears the denominators whose sign it knows and runs the
methods on the cleared goal. When no method proves that either and the goal
contains terms outside the language, `rcf` purifies it and runs `psatz`, virtual substitution, `nra` and `cad` again, as
far as `methods` allows. A goal with no quantified variable, such as
`√2 < 1.4143`, is given to the univariate method as `∀ _x : ℝ, …`.

A false verdict ends dispatch only when no method could have used more of
the context than the one that reached it: no hypotheses and no hints, by a
conservative check of the local context. Otherwise the methods may have read
different hypotheses, so `rcf` goes on, and the final error says that the
goal may be false.

## The Positivstellensatz method
%%%
tag := "hex-real-tactic-psatz"
%%%

`psatz` proves a universal polynomial goal by refuting its negation. It looks
for a combination that vanishes identically: a positive constant, or
positively weighted products of strict inequalities, or both, plus
nonnegatively weighted products of the other inequalities and of squares,
plus polynomial multiples of the equations. If all the facts held, the
combination would be positive, so they cannot all hold. For example,
from `a ^ 2 + b ^ 2 = 2` and the negated goal `a * b > 1`,

`(a - b) ^ 2 + 2 * (a * b - 1) - (a ^ 2 + b ^ 2 - 2) = 0`

identically. The first summand is nonnegative, the second positive and the
third zero, so the left side would be positive, a contradiction.

```lean
example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by
  rcf (method := .psatz)
```

The search enumerates products of up to `k` hypotheses of total degree at
most `D`, along an increasing ladder of `(k, D)`, first with the hypotheses
alone and then with squares of differences of the variables. A
floating-point simplex finds the weights, and polynomial multipliers for the
equations. The weights it selects are then solved exactly over `ℚ`, and the
certificate is accepted only if it checks exactly, so rounding can make the
search fail but never produce a wrong certificate. When the floating-point
solution does not reconstruct and the program is small, it is solved again in
exact arithmetic. When a certificate needs a
non-strict linear hypothesis `p ≥ 0` to be strict, the goal is split into the
cases `p > 0` and `p = 0`, and each case is searched separately, with at most
eight such splits. Disjunctions, and some disequalities `p ≠ 0` (as `p < 0`
or `p > 0`), are split into cases too, without counting against that limit.
The certificate is a tree of cases whose leaves are polynomial identities, or
constant contradictions such as `0 < 0`.

The method is incomplete: a true goal can have no certificate of the degrees
it tries. Its search budget (the columns of one linear program and a work count over
the whole search) is fixed, and when it runs out `rcf` goes on to
the complete methods.

## What the kernel checks
%%%
tag := "hex-real-tactic-trust"
%%%

`rcf` adds no trusted step. Each method's search runs outside the kernel and
produces a proof:

* the univariate method: sign tables and Sturm root counts, checked by
  evaluation against the method's soundness theorem;
* `psatz`: the tree of cases of the certificate, with a polynomial identity
  or a constant contradiction at each leaf, checked by evaluation;
* virtual substitution: by default the elimination itself, which the kernel
  runs again by evaluation, with the univariate certificate when the residual
  is handed on;
* `nra`: a covering of the space by cells, with sign and root-count facts at
  exact sample points, or an exact model;
* `cad`: the cells the quantifiers need, with sample points, projection
  identities and stack coverage;
* closed constants: algebraic coefficients through a certificate in a real
  number field; `π` through certified rational enclosures, from which the
  goal is proved by `norm_num` and `nlinarith` or by a cell certificate.

No `native_decide`, no `Lean.ofReduceBool` and no new axiom is involved. A
theorem proved by `rcf` depends only on the standard axioms and on whatever
the proofs of its hypotheses depend on:

```lean (name := realTacticAxioms)
theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf

#print axioms amGm
```
```leanOutput realTacticAxioms
'amGm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The kernel's check has its own limit: the kernel counts its steps against
`maxHeartbeats` × 1000, so the default allows 200 million steps. A check that
exceeds it stops with `(kernel) deterministic timeout`. With `Elab.async`,
the default on the command line and in the editor, the final check of an
`nra` or `cad` certificate runs in its own task and is not charged to the
elaborator's budget for the goal. Before its first counted step the kernel
prepares the term, and neither heartbeats nor cancellation stop that part; on
large `nra` and `cad` certificates it has taken several seconds
([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#kernel-replay-and-maxheartbeats)).

# Troubleshooting: running files that use `rcf`
%%%
tag := "hex-real-tactic-imports"
%%%

Run files that use `rcf` through `lake build`, `lake lean <file>` or the
editor. Plain `lean` and `lake env lean` do not load the native libraries
that implement Hex's compiled code. The compiled search then runs in Lean's
interpreter, which is many times slower, or fails because a native
implementation is missing. When `rcf` reaches the handler of a closed
coefficient, such as `√2`, `π` or an algebraic number, the Lean process can
abort with
`libc++abi: terminating due to uncaught exception of type lean::exception`
rather than reporting an error in the file.
