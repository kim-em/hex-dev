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

#doc (Manual) "The formula language of `rcf`" =>
%%%
tag := "hex-real-tactic-language"
%%%

`virtual_subst`, `nra` and `cad`, and through them `rcf`, read a goal with one
shared reifier, `Hex.RealFormula.Reify.reify` of
{ref "hex-real-formula"}[HexRealFormula]. It translates the Lean proposition
into a first-order formula over ordered rings, with integer polynomial atoms,
and proves that the formula means the goal. This chapter describes what the
reifier accepts. The univariate method has its own front-end, described in
{ref "hex-rcf"}[HexRCF], which also accepts closed real constants.

# Terms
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
* `a ^ k` with `k` a natural-number literal, at most 64 by default.

`let` definitions in the goal are unfolded. Rational coefficients are cleared by a
positive common denominator in each atom, so the atoms the methods see have
integer coefficients.

Each of these goals is read by the polynomial methods; here `cad` decides
them:

```lean
example : ∀ x : ℝ, 1.5 * x ^ 2 + 0.25 > 0 := by
  rcf (method := .cad)

example : ∀ x : ℝ, x / (-2) ≤ x ^ 2 + 1 := by
  rcf (method := .cad)

example : ∀ x : ℝ, x / (1 / 2) = 2 * x := by
  rcf (method := .cad)

example : ∀ x : ℝ, ((3 : ℕ) : ℝ) * x ^ 2 ≥ 0 := by
  rcf (method := .cad)
```

# Formulas
%%%
tag := "hex-real-tactic-language-formulas"
%%%

An atom compares two terms with `=`, `≠`, `<`, `≤`, `>` or `≥`. Formulas are
built from atoms, `True` and `False` with `¬`, `∧`, `∨`, `→` and `↔`, and the
real quantifiers `∀ x : ℝ` and `∃ x : ℝ`. Bounded quantifiers are read as
guarded ones: `∀ x > 0, p x` as `∀ x, x > 0 → p x`, and
`∃ x ∈ Set.Ioc a b, p x` as `∃ x, (a < x ∧ x ≤ b) ∧ p x`, and similarly for
the other intervals `Set.Icc`, `Set.Ioo`, `Set.Ioi` and so on, provided the
bounds are terms.

```lean
example : ∀ x > (0 : ℝ), x ^ 3 > 0 := by
  rcf (method := .cad)

example : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = 2 := by
  rcf (method := .cad)

example : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ≤ x := by
  rcf (method := .cad)
```

A top-level goal `P ↔ R` with `R` quantifier-free is, for `cad`, a
quantifier elimination statement: `R` is checked to be equivalent to `P` for
every value of the free variables that satisfies the hypotheses `cad` uses.

# Parameters and hypotheses
%%%
tag := "hex-real-tactic-language-context"
%%%

A real variable of the local context that occurs in the goal is a
*parameter*. The goal is proved for every value of the parameters, and a
false verdict means that some values of them satisfy the hypotheses the
method used and falsify the goal.

A hypothesis is used by the methods that use hypotheses (see
{ref "hex-real-tactic-hypotheses"}[hypotheses]) when it is a quantifier-free
formula of the language over the real variables of the context. It becomes
an antecedent of the formula the method decides. A hypothesis outside the
language is dropped, and the method reports which ones it dropped when that
matters for the verdict.

# What is refused
%%%
tag := "hex-real-tactic-language-refused"
%%%

The reifier refuses, with a message naming the offending subterm:

* division by a non-constant term, `p / q`, and inverses `q⁻¹`, even of a
  numeral (write `1 / 2` for `2⁻¹`);
* `Real.sqrt`, `|·|`, `max`, `min`, `Real.exp`, `Real.log`, trigonometric
  functions and other functions;
* powers with a real or variable exponent;
* casts of variables, such as `(n : ℝ)` for `n : ℕ`;
* literal exponents above the exponent budget (64 by default);
* quantifiers over types other than `ℝ`.

```lean
/--
error: real-formula: division by a non-constant expression
  is unsupported
  p / q
-/
#guard_msgs (whitespace := lax) in
example : ∀ p q : ℝ, p / q < 2 := by
  rcf (method := .cad)
```

The front-end skips the polynomial methods outright when the goal contains
`Real.pi`, `Real.sqrt`, `NNReal.sqrt`, `Real.exp`, `Real.log`, `Real.sin`,
`Real.cos`, `Real.tan`, `Real.arctan`, `Real.rpow` or a power with a real
exponent, since none of them can read it. The univariate method may still
apply; see {ref "hex-real-tactic-constants"}[constants].

# Bringing a goal into the language
%%%
tag := "hex-real-tactic-language-purify"
%%%

A goal with a term outside the language can often be decided after the term
is replaced by a fresh variable `t` together with a polynomial constraint
that determines `t`. With Lean's conventions `a / 0 = 0`, `0⁻¹ = 0` and
`Real.sqrt e = 0` for `e < 0`, the constraints that pin down each term
exactly are:

* `t = a / b`: `(b ≠ 0 ∧ t * b = a) ∨ (b = 0 ∧ t = 0)`; given `b ≠ 0`,
  just `t * b = a`.
* `t = Real.sqrt e`: `0 ≤ t ∧ (t ^ 2 = e ∨ (e < 0 ∧ t = 0))`; given `0 ≤ e`,
  just `0 ≤ t ∧ t ^ 2 = e`.
* `t = |e|`: `0 ≤ t ∧ (t = e ∨ t = -e)`.
* `t = max a b`: `a ≤ t ∧ b ≤ t ∧ (t = a ∨ t = b)`, and dually for `min`.

The goal with `t` and its constraint implies the original by instantiating
`t` with the term, and with an exact constraint it is equivalent to the
original, so a decision for it is a decision for the original. For a term
such as `Real.exp x` there is no polynomial constraint that determines it;
replacing it by a variable with facts such as `0 < t` gives a stronger goal,
which may be false even when the original is true.
{ref "hex-real-tactic-nonpolynomial"}[Non-polynomial terms] shows the
replacement with `generalize`.
