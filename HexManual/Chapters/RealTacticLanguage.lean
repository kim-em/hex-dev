/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealTactic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "Which real expressions can `rcf` handle?" =>
%%%
tag := "hex-real-tactic-language"
%%%

`rcf` decides formulas whose atoms compare polynomials. Many other real
expressions can still appear in a goal: `rcf` brings them into polynomial
form by *purification*, replacing each by a fresh variable with a constraint.
This chapter says what is read directly, what is purified, and what is
refused.

# Five examples
%%%
tag := "hex-real-tactic-language-examples"
%%%

The first two goals are *polynomial input*: the polynomial methods read them
as they are. They are run with `(method := .cad)`, which pins one of those
methods and so shows that no purification is involved.

Rational arithmetic is exact, including nested denominators:

```lean
example : ∀ x : ℝ, x / (1 / 2) = 2 * x := by
  rcf (method := .cad)
```

Bounded quantifiers are read as guarded ones. The goal below means
`∃ x, (1 < x ∧ x ≤ 2) ∧ x ^ 2 = 2`:

```lean
example : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = 2 := by
  rcf (method := .cad)
```

The next three are proved *after purification*. Division by a variable
follows Lean's convention `x / 0 = 0`, so `x / x = 1` fails at `x = 0`; the
constraint for `t = x / x` keeps that case:

```lean
example (x : ℝ) : x / x = 1 ∨ x = 0 := by
  rcf
```

`Real.sqrt` of a negative number is `0` in Mathlib:

```lean
example (x : ℝ) (h : x < 0) : Real.sqrt x = 0 := by
  rcf
```

An arbitrary function can occur. `f x` becomes an opaque variable, about
which only the hypotheses say anything:

```lean
example (f : ℝ → ℝ) (x : ℝ) (h : f x > 1) :
    f x ^ 2 > 1 := by
  rcf
```

# At a glance
%%%
tag := "hex-real-tactic-language-table"
%%%

:::table +header
* * Expression
  * Polynomial input
  * With `rcf`
* * `x / 3`, `1.5 * x`, `x ^ 7`
  * yes
  * yes
* * `x / y`, `y⁻¹`
  * no
  * exact constraint
* * `Real.sqrt x`, `|x|`, `max x y`, `min x y`
  * no
  * exact constraint
* * `x ^ (2 : ℝ)`
  * no
  * exact constraint
* * `x ^ y`, `y` real
  * no
  * opaque, with a sign fact
* * `Real.exp x`
  * no
  * opaque, `0 < t`
* * `(n : ℝ)` for `n : ℕ`
  * no
  * opaque, `0 ≤ t`
* * `f x`, `Real.log x`, `‖v‖`
  * no
  * opaque, no fact
* * `Real.pi`, `Real.sqrt 2`
  * no
  * closed coefficients in one-variable goals; otherwise purified
:::

Closed constants are described in {ref "hex-real-tactic-constants"}[the
`rcf` tutorial].

# Polynomial input
%%%
tag := "hex-real-tactic-language-terms"
%%%

A term is a polynomial with rational coefficients in the real variables:

* real variables: binders of the goal and real locals of the context;
* numerals, decimal literals such as `1.5`, and casts of numerals such as
  `((3 : ℕ) : ℝ)`;
* `a + b`, `a - b`, `-a`, `a * b`;
* `a / c` with `c` a nonzero rational constant, such as `x / 2`,
  `x / (-3)` or `x / (1 / 2)`;
* `a ^ k` with `k` a natural-number literal.

`let` definitions in the goal are unfolded. In each atom, the rational
coefficients are cleared by a positive common denominator, so the methods
see integer coefficients: `x / 2 < 3` becomes `x < 6`.

```lean
example : ∀ x : ℝ, 1.5 * x ^ 2 + 0.25 > 0 := by
  rcf (method := .cad)

example : ∀ x : ℝ, x / (-2) ≤ x ^ 2 + 1 := by
  rcf (method := .cad)

example : ∀ x : ℝ, ((3 : ℕ) : ℝ) * x ^ 2 ≥ 0 := by
  rcf (method := .cad)
```

## Formulas
%%%
tag := "hex-real-tactic-language-formulas"
%%%

An atom compares two terms with `=`, `≠`, `<`, `≤`, `>` or `≥`. Formulas are
built from atoms, `True` and `False` with `¬`, `∧`, `∨`, `→` and `↔`, and the
real quantifiers `∀ x : ℝ` and `∃ x : ℝ`. Bounded quantifiers are read as
guarded ones: `∀ x > 0, p x` as `∀ x, x > 0 → p x`, and
`∃ x ∈ Set.Ioc a b, p x` as `∃ x, (a < x ∧ x ≤ b) ∧ p x`, and similarly for
`Set.Icc`, `Set.Ioo`, `Set.Ioi` and the other intervals, provided the bounds
are terms. Unique existence is read by its definition: `∃! x, p x` as
`∃ x, p x ∧ ∀ y, p y → y = x`, in the goal but not in hypotheses.

```lean
example : ∀ x > (0 : ℝ), x ^ 3 > 0 := by
  rcf (method := .cad)

example : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ≤ x := by
  rcf (method := .cad)
```

A real variable of the context that occurs in the goal is a *parameter*: the
goal is proved for all of its values. Hypotheses that are quantifier-free
formulas of the language become antecedents of the formula a method decides;
which methods use which hypotheses is described in
{ref "hex-real-tactic-hypotheses"}[hypotheses and hints].

A top-level `P ↔ R` with `R` quantifier-free is, for `cad`, a quantifier
elimination statement (see {ref "hex-cad-iff"}[checking a stated answer]).

# Purification
%%%
tag := "hex-real-tactic-language-purify"
%%%

When no method proves a goal with terms outside the polynomial language,
`rcf` replaces each such term by a fresh variable `t` with a constraint, and
runs virtual substitution, `nra` and `cad` again. The constraint of an
*interpreted* term determines `t` exactly, with Lean's conventions
`a / 0 = 0`, `0⁻¹ = 0` and `Real.sqrt e = 0` for `e < 0`:

* `t = a / b`: `(b ≠ 0 ∧ t * b = a) ∨ (b = 0 ∧ t = 0)`; when `b ≠ 0` is
  proved, `b ≠ 0 ∧ t * b = a`. `b⁻¹` is treated as `1 / b`.
* `t = Real.sqrt e`: `0 ≤ t ∧ (t ^ 2 = e ∨ (e < 0 ∧ t = 0))`; when `0 ≤ e`
  is proved, `0 ≤ e ∧ 0 ≤ t ∧ t ^ 2 = e`.
* `t = |e|`: `(0 ≤ e ∧ t = e) ∨ (e < 0 ∧ t = -e)`.
* `t = max a b`: `(b ≤ a ∧ t = a) ∨ (a < b ∧ t = b)`, and
  `t = min a b`: `(a ≤ b ∧ t = a) ∨ (b < a ∧ t = b)`.
* `t = x ^ y` with `y` a natural-number literal `k`, including a real
  numeral such as `(2 : ℝ)`: `t = x ^ k`.

A guard such as `b ≠ 0` counts as proved when it is a hypothesis or a
conjunct of one, when `positivity` proves it, or when `norm_num` proves it
for a closed term. A proved guard removes one case of the constraint, which
can make the polynomial problem much easier.

An *opaque* term gets only a sign fact, or none:

* `x ^ y` with a real or non-literal exponent:
  `(x < 0 ∨ 0 ≤ t) ∧ (x ≤ 0 ∨ 0 < t)`.
* `↑n` for `n : ℕ`: `0 ≤ t`.
* `Real.exp x`: `0 < t`.
* `Real.pi`: `3.14 < t ∧ t < 3.15` when Mathlib's two-decimal bounds are
  imported, otherwise `3 < t ∧ t < 4` when `Real.pi_gt_three` and
  `Real.pi_lt_four` are, and otherwise `0 < t`.
* any other term, such as `f x`, `‖v‖` or `Real.log x`: no fact.

Purification replaces a term only when it does not depend on a variable
bound inside the goal. The variables of the leading `∀` block are
introduced first, so terms in them are replaced. A term that depends on a
variable bound by an `∃`, or by a quantifier nested inside the formula, is
left in place, and the methods refuse it. Terms are replaced in the goal and
in the hypotheses.

The goal with `t` and its constraint implies the original, by instantiating
`t` with the term, so a proof of the purified goal proves the original goal.
With only interpreted terms the two are equivalent. With an opaque term the
purified goal is stronger, and may be false when the original is true; a
method may also drop a hypothesis it cannot read. So a false verdict on the
purified goal is reported as undecided.

# What is refused
%%%
tag := "hex-real-tactic-language-refused"
%%%

The polynomial reader refuses, with a message naming the subterm:

* division by a non-constant term, `p / q`, and inverses `q⁻¹`, including
  inverses of numerals such as `2⁻¹` (write `1 / 2`);
* `Real.sqrt`, `|·|`, `max`, `min`, `Real.exp`, `Real.log`, trigonometric
  functions and other functions;
* powers with a real or variable exponent;
* casts of variables, such as `(n : ℝ)` for `n : ℕ`;
* quantifiers over types other than `ℝ`.

A pinned method reports the refusal:

```lean
/--
error: real-formula: division by a non-constant expression
  is unsupported
  1 / x
-/
#guard_msgs (whitespace := lax) in
example (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  rcf (method := .cad)
```

Without a pinned method, `rcf` multiplies through by `x`, positive by `hx`, and
proves the same goal:

```lean
example (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  rcf
```

`rcf` skips the polynomial methods outright when the goal contains
`Real.pi`, `Real.sqrt`, `NNReal.sqrt`, `Real.exp`, `Real.log`, `Real.sin`,
`Real.cos`, `Real.tan`, `Real.arctan`, `Real.rpow` or a power with a real
exponent, since none of them can read it. The univariate method may still
apply (see {ref "hex-real-tactic-constants"}[constants]).

# Technical reference
%%%
tag := "hex-real-tactic-language-internals"
%%%

`psatz`, `virtual_subst`, `nra` and `cad` read a goal with one shared reader,
`Hex.RealFormula.Reify.reify` of {ref "hex-real-formula"}[HexRealFormula]. It
translates the Lean proposition into a first-order formula over ordered
rings, with integer polynomial atoms, and proves that the formula means the
goal. Its limits:

* the expanded formula, after biconditionals are unfolded, has at most 20000
  atoms and connectives;
* a rational that the reader evaluates in one step, such as the divisor in
  `x / 3 ^ 200000`, has at most 2^18 bits;
* there is no bound on a literal exponent `k` itself; powers and products are
  computed step by step and stop at `maxHeartbeats`.

The univariate method has its own reader, described in
{ref "hex-rcf"}[HexRCF]. It accepts one quantified variable and closed real
constants as coefficients. With `import HexRealCoefficients`, closed
coefficients are evaluated by a separate procedure, which refuses a closed
divisor that is zero rather than applying `a / 0 = 0`.
