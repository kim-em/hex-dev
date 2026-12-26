# hex-real-tactic

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-tactic` provides `rcf`, a front-end that decides statements about
real numbers built from polynomial equations and inequalities. A goal may use
`∧`, `∨`, `¬`, `→`, `↔` and `∀`/`∃` over `ℝ` in any arrangement, together
with real variables and hypotheses from the local context. `rcf` proves the
goal, reports it false, or explains why it could not decide it. It reads the
shape of the goal and tries five methods in turn: the univariate method of
[`hex-rcf`](https://github.com/leanprover/hex-rcf), `psatz` and
`virtual_subst` from
[`hex-virtual-subst-theory`](https://github.com/kim-em/hex-dev/tree/main/HexVirtualSubstTheory),
`nra` from
[`hex-coverings-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCoveringsTheory)
and `cad` from
[`hex-cad-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCADTheory). It depends
on those four libraries and Mathlib. With `import HexRealTactic`,
coefficients are rational; the separate library
[`hex-real-coefficients`](https://github.com/kim-em/hex-dev/tree/main/HexRealCoefficients)
adds closed real coefficients such as `√2` and `π`, and
`import HexRealCoefficients` imports this library as well.

# Quickstart

`hex-real-tactic` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRealTactic`.

```lean
import HexRealTactic

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf

-- Cauchy–Schwarz in the plane; the real variables of the context are parameters.
example (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by rcf

-- Hypotheses of the local context are used.
example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by rcf

-- Quantifiers may alternate.
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf

-- A false goal gets a verified false verdict, not a proof.
/-- error: rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the root cell isolated in (-2, 2]
Counterexample (checked by norm_num): x = 0 -/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 > 0 := by rcf
```

# Functionality

- `rcf` dispatches in the order univariate, `psatz`, `virtual_subst`, `nra`, `cad`,
  measured on a fixed set of goals: each method runs on the original goal
  from a saved state, and a failure moves to the next method, until the
  budget is spent. The attempts share the declaration's `maxHeartbeats`,
  which bounds the whole call.
- The methods:
  - univariate (`hex-rcf`): one quantified real variable and no parameters;
  - `psatz` proves a universal polynomial goal by a Positivstellensatz
    certificate: the negated goal and the hypotheses are refuted by a
    nonnegative combination of their products and squares, plus polynomial
    multiples of the equalities, that is a negative constant (or zero, when
    one of the products is strictly positive), found by linear programming
    and checked by the kernel;
  - `virtual_subst` decides real formulas of low degree in their quantified
    variables, with any quantifier structure (Weispfenning's virtual
    substitution);
  - `nra` decides whether a system of polynomial constraints in several real
    variables has a solution (cylindrical algebraic coverings): a universal
    goal by refuting its negation with a covering of `ℝⁿ` by cells, an
    existential goal by an exact algebraic model;
  - `cad` decides first-order formulas over `ℝ` built from polynomial
    equations and inequalities, with any alternation of quantifiers, and
    checks quantifier-elimination statements `P ↔ R`.
- A shape pass skips a method only when the goal is outside the inputs it
  accepts: for example a non-polynomial term such as `Real.sqrt x` rules out
  every method but the univariate one, and nested or mixed quantifiers rule
  out `nra`.
- Outcomes are "proved", a false verdict, reported as "the goal is false"
  only when the negation of the goal is kernel-checked from a counterexample
  and otherwise as unverified, or "undecided", with one line per method saying why it did not
  apply or how it failed. A false verdict ends dispatch only when no
  hypothesis could change the answer; a method that dropped a hypothesis
  reports the goal undecided and names the hypothesis.
- Options: `(method := .m)` is a pinned method (`.rcf`, `.psatz`,
  `.virtualSubst`, `.nra`, `.cad`) reported with its own error; `(methods := [...])`
  restricts dispatch;
  `rcf [h₁, …]` hands hypotheses to `psatz` and `virtual_subst`.
  `set_option trace.rcf.dispatch true` logs each attempt and its wall time.
- Importing `HexRealTactic` makes every `rcf` in the file the front-end. A
  file that does not import it keeps the univariate `rcf` of `hex-rcf`, and
  the method tactics `virtual_subst`, `nra` and `cad` remain available on
  their own.

# Verification

The front-end adds no trusted step. Each method closes a goal only through
its own certificate, which the kernel checks, and its own soundness theorem;
the theorems are in the method libraries
([`hex-rcf`](https://github.com/leanprover/hex-rcf),
[`hex-virtual-subst-theory`](https://github.com/kim-em/hex-dev/tree/main/HexVirtualSubstTheory),
[`hex-coverings-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCoveringsTheory),
[`hex-cad-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCADTheory)). Every
theorem `rcf` proves depends only on `propext`, `Classical.choice` and
`Quot.sound`; the tests check this with `#print axioms`.

Dispatch itself (the shape pass, the method order and the reporting of
verdicts) is tactic code and carries no proof: a mistake there can make
`rcf` fail on a goal a method would prove, but cannot make it prove a false
statement. A false verdict is not a proof of the negation.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
