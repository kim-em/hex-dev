# hex-real-tactic

One tactic for real arithmetic. `HexRealTactic` makes `rcf` the single
front-end for the decision procedures over `ℝ`. It reads the shape of the
goal, keeps the methods that can apply, and tries them in order of measured
cost until one closes the goal:

| Method | Tactic | Library | Goals |
| --- | --- | --- | --- |
| univariate | `rcf` | [hex-rcf](../../HexRCF/SPEC/hex-rcf.md) | one quantified real variable, ℤ/ℚ, algebraic and registered-constant coefficients |
| virtual substitution | `virtual_subst` | [hex-virtual-subst](hex-virtual-subst.md) | any quantifier structure, low degree in the quantified variables |
| coverings | `nra` | [hex-coverings](hex-coverings.md) | one block of `∀` or of `∃` over a quantifier-free polynomial body |
| CAD | `cad` | [hex-cad](hex-cad.md) | any polynomial first-order goal, including quantifier elimination `P ↔ R` |

The front-end adds no trusted step. Each method closes the goal only through
its own kernel-checked certificate and soundness theorem, so every theorem
`rcf` proves depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Placement and naming

`HexRealTactic` is a Mathlib library that imports `HexRCF`,
`HexVirtualSubstTheory`, `HexCoveringsTheory` and `HexCADTheory`. It is not
released. Released `hex-rcf` does not import it, and its dependency surface
does not change.

Closed real coefficients reach the univariate method through the
`@[rcf_handler]` handlers in the environment. The handlers for `Real.sqrt`,
roots and registered constants such as `Real.pi` live in the development
adapter `HexRCF.RealCoefficients`. Library source may not import adapters
(`scripts/check_dag.py`), so a file that wants them imports both
`HexRealTactic` and `HexRCF.RealCoefficients`.

`HexRCF` declares the univariate `rcf`. `HexRealTactic` declares a second
`rcf` syntax, `rcf optConfig (" [" term,* "]")?`, at higher parser priority.
A file that does not import `HexRealTactic` gets the univariate tactic, as
released. A file that imports it gets the front-end for every `rcf`. The
front-end reaches the univariate method as `(method := .rcf)`, through
`Hex.RCF.proveGoal`. The method tactics `virtual_subst`, `nra` and `cad`
remain available as the entry points of their methods.

## Options

- `(method := .m)` runs the method `m` (`.rcf`, `.virtualSubst`, `.nra`,
  `.cad`) and nothing else, even where the shape pass would skip it. Its own
  error is reported verbatim. The default `.auto` dispatches.
- `(methods := [.m₁, …])` restricts the methods dispatch may try. The order
  stays the dispatch order.
- `(cells := n)` is the cells budget of the coverings search of `nra`. The
  default 2,000 is the coverings default. A different value reaches `nra`
  through its entry-point parameter once `nra` takes one. Until then a value
  other than the default is refused when `nra` runs.
- `[h₁, …]` are the hypotheses handed to `virtual_subst`, which uses only
  the hypotheses it is given. Without them it receives the hypotheses that
  `nra` and `cad` use on their own: those of the local context that reify
  quantifier-free over its real variables. The univariate method uses no
  hypotheses.

`set_option trace.rcf.dispatch true` logs the shape, each method that was
skipped and why, and the outcome and wall time of each attempt.

## Shape pass

The front-end reads off the goal, syntactically, without reifying it:

- the leading block of real quantifiers, `∀ x : ℝ` and `∃ x : ℝ`, through
  propositional antecedents such as `x > 0 →` or `x ∈ Set.Ioc a b →`;
- whether a real quantifier occurs anywhere else (nested);
- the number of real quantifiers;
- the real variables of the local context that occur in the goal;
- a non-polynomial real term: `Real.pi`, `Real.sqrt`, `NNReal.sqrt`,
  `Real.exp`, `Real.log`, `Real.sin`, `Real.cos`, `Real.tan`,
  `Real.arctan`, `Real.rpow`, or a power with a real exponent.

A method is skipped only when the goal is outside the inputs it accepts:

- univariate: unless the goal has exactly one real quantifier, at its head,
  and no real variable of the local context;
- `virtual_subst`, `nra`, `cad`: when the goal has a non-polynomial term. The
  shared reifier refuses every non-variable atom.
- `nra`: when a quantifier is nested, or when the block mixes `∀` and `∃`, or
  when an existential goal mentions real variables of the local context.

The pass never skips a method that could prove the goal. A goal it lets
through may still be refused by the method, which then fails at the method's
own reifier.

## Dispatch

Dispatch tries the applicable allowed methods in the order below. Each
attempt runs on a saved state with a fresh heartbeat budget. A failure,
including a runtime exception such as heartbeat exhaustion, restores the
state and moves to the next method. Interrupts propagate.

A checked false verdict ends dispatch, provided the method used every
propositional hypothesis of the local context. A method decides the goal
under the hypotheses it used, so no later method can prove that goal. A
false verdict reached without some hypothesis falls through. Examples are
the univariate method, which uses no hypotheses, and a goal whose
hypothesis does not reify. The front-end recognizes the verdicts by their
messages (`falseVerdicts`). A verdict whose wording changes is treated as an
ordinary failure, so the only cost is the remaining attempts.

When every method fails or is skipped, the error has one line per method in
dispatch order:

```
rcf: no method proved the goal.
rcf: not applicable: it needs exactly one quantified real variable, and the goal has 2
virtual_subst: failed: <the method's error>
nra: not allowed by `methods`
cad: failed: <the method's error>
```

## Dispatch order

The order is univariate, `virtual_subst`, `nra`, `cad`. It was chosen by
measuring the elaboration time of every method on every goal of
`scripts/bench/real_tactic_dispatch.py`. The measurement covers search,
certificate construction and the kernel replay of auxiliary theorems, both
for successes and for failures.

MEASUREMENTS

## Tests

`HexRealTactic/Tests.lean` (library `HexRealTacticTests`) holds the tests.
The closed-coefficient goals, `Real.sqrt 2` and `π` through a registered
enclosure, are in `conformance/HexRealTactic/Coefficients.lean`, because
they import the adapter. The tests cover:

- representative goals of each method;
- hypothesis hints;
- one test per `method :=` value whose error is that method's own false
  verdict;
- `methods :=` restrictions;
- the all-methods-failed and false-verdict errors;
- the method tactics on their own;
- the axioms of proved theorems.
