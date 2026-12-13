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
released. A file that imports it gets the front-end for every `rcf` it
parses. Syntax quoted as `(tactic| rcf)` in a module that does not import
`HexRealTactic` keeps the univariate tactic. The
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
  the hypotheses it is given. Without them it first receives the hypotheses
  that `nra` and `cad` use on their own: those of the local context that
  reify quantifier-free over its real variables. If it fails with these, it
  runs again with none, since a hypothesis the goal does not need can raise
  its degree. The error reported is that of the first run. The univariate
  method uses no hypotheses.

`set_option trace.rcf.dispatch true` logs the shape, each method that was
skipped and why, and the outcome and wall time of each attempt.

## Shape pass

The front-end reads off the goal without reifying it, after unfolding
local definitions as the methods do. A binder is real when its type is closed
and definitionally `ℝ`. The pass reads:

- the leading block of real quantifiers, `∀ x : ℝ` and `∃ x : ℝ`, through
  antecedents such as `x > 0 →` or `x ∈ Set.Ioc a b →`, that is, arrows
  whose body does not use the proof;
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

A checked false verdict ends dispatch when there are no hints and the local
context has no propositional hypothesis, local definitions included. A method decides the goal under the hypotheses it
used, and the methods use different ones. The univariate method uses none.
Existential `nra` uses none. `nra`, `cad` and `virtual_subst` drop
hypotheses that do not reify. With no hypotheses in the context every method
decides the same sentence, so no later method can prove a goal one of them
found false. With hypotheses, a false verdict falls through like any other
failure. The front-end recognizes a verdict by the start of its message
(`falseVerdicts`). A verdict whose wording changes is treated as an ordinary
failure, so the only cost is the remaining attempts.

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

The order is univariate, `virtual_subst`, `nra`, `cad`.

Every goal of `scripts/bench/real_tactic_dispatch.py` is elaborated with
each method that the shape pass lets through, as `rcf (methods := [.m])`, which
is exactly the attempt dispatch would make. The `rcf.dispatch` trace times
each attempt in wall-clock time. That covers search, certificate construction
and the kernel replay of auxiliary theorems, for successes and for failures.
A method the shape pass rules out costs nothing and is marked skipped.

The table gives the median of four runs: one AB/BA pair, where arm A runs
the methods of each goal in the order univariate, `virtual_subst`, `nra`,
`cad` and arm B in reverse. Each run is one `lake lean` process pinned with
`taskset` to a CPU chosen by `scripts/bench/idle_core.py`, on the shared
development host with load average 96 to 453 (context, not a filter). The
runs are in `reports/data/hex-real-tactic-dispatch.json` (tree `332ebac8a`).
The file also holds one later arm A at the final front-end. It records the
skipped calls explicitly. It attempts and skips the same calls as the paired
runs, and its times are 0.69 to 1.43 times their medians.
The order effect is small next to the gaps between methods: the median ratio
of arm A to arm B times is 1.03 to 1.29 per method, and the largest
max/min spread of a cell over the four runs is 1.74. No rerun was needed.

| Goal | Statement | univariate | `virtual_subst` | `nra` | `cad` |
| --- | --- | --- | --- | --- | --- |
| u1 | `∀ x : ℝ, x ^ 2 + 1 > 0` | proved 7 ms | proved 183 ms | proved 253 ms | proved 365 ms |
| u2 | `∃ x : ℝ, x ^ 3 = 2` | proved 6 ms | proved 150 ms | proved 224 ms | proved 884 ms |
| u3 | `∀ x : ℝ, x ^ 6 - 3 * x ^ 2 + 3 > 0` | proved 5 ms | proved 214 ms | proved 807 ms | failed 108 ms |
| u4 | `∃ x : ℝ, x ^ 5 - x - 1 = 0` | proved 6 ms | proved 206 ms | failed 95.5 s | failed 110 ms |
| u5 | `∀ x : ℝ, x ^ 2 > 0` | failed 4 ms | failed 98 ms | failed 122 ms | failed 97 ms |
| q1 | `∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y` | skipped | proved 203 ms | proved 1.4 s | proved 1.4 s |
| q2 | `∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b` | skipped | proved 338 ms | skipped | proved 4.3 s |
| q3 | `∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0` | skipped | proved 219 ms | skipped | proved 2.0 s |
| q4 | `(x : ℝ) (hx : x > 0) : x * x * x > 0` | skipped | proved 150 ms | proved 468 ms | proved 511 ms |
| n1 | `∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0` | skipped | proved 353 ms | proved 433 ms | proved 2.9 s |
| n2 | `∀ x y : ℝ, x * x + y * y = 1 → x < 2` | skipped | proved 258 ms | proved 1.4 s | proved 2.9 s |
| n3 | `∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x` | skipped | proved 408 ms | proved 8.8 s | proved 8.2 s |
| n4 | `∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y` | skipped | failed 147 ms | failed 71.8 s | failed 189 ms |
| n5 | `∃ x y : ℝ, x ^ 3 - y ^ 2 = 1 ∧ x + y > 3` | skipped | proved 610 ms | proved 404 ms | proved 7.1 s |
| n6 | `∀ x y : ℝ, x ^ 3 * y ^ 3 + 1 > 0 ∨ x * y < 0` | skipped | failed 158 ms | proved 2.3 s | proved 3.9 s |
| c1 | `∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0` | skipped | proved 210 ms | skipped | proved 859 ms |
| c2 | `∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2` | skipped | proved 180 ms | skipped | proved 555 ms |
| c3 | `(a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0` | skipped | proved 484 ms | skipped | proved 4.2 s |
| c4 | `∀ x : ℝ, ∃ y : ℝ, y ^ 3 + x * y + 1 = 0` | skipped | failed 139 ms | skipped | proved 6.9 s |
| c5 | `∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0` | skipped | failed 142 ms | skipped | failed 130 ms |

How the measurements set the order:

- **Univariate first.** On one-variable goals it takes 4 to 7 ms, more than
  15 times less than any other method. Its failure is just as cheap.
- **`virtual_subst` second.** It proves 15 of the 20 goals, including every
  quadratic, block and alternating goal that any method proves except `n6`
  and `c4`. Each proof takes 150 to 610 ms, below `nra` and `cad` on every
  goal but `n5`. It declines in 100 to 160 ms, so falling through it is
  cheap.
- **`nra` before `cad`.** `nra` and `cad` are reached only when the methods
  before them fail. Where both prove the goal, `nra` is faster on `u1`,
  `u2`, `q4`, `n1`, `n2`, `n5` and `n6`, by factors from 1.1 to 18. On `n6`,
  the one block goal only these two prove, it takes 2.3 s against 3.9 s. It
  is at most 8% slower on `q1` and `n3`.

A failed `nra` attempt can be expensive. On `n4` and `u4` it runs out of
heartbeats after 72 s and 95 s, where `cad` refuses in 0.2 s on its degree
budget. Moving `cad` ahead of `nra` would not remove that cost on `n4`: when
`cad` refuses, `nra` runs next either way. It would add 1.6 s to `n6`. The
shape pass reads nothing that separates `n4` from the block goals `nra`
proves, so `nra` is not skipped on shape. The cost of a failing `nra` grows
with its cells budget and with `maxHeartbeats`, since each attempt gets a
fresh heartbeat budget.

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
- shapes and hypotheses: an antecedent inside a block, a false verdict that
  ignored a hypothesis falling through, and the `virtual_subst` rerun
  without hypotheses;
- the all-methods-failed and false-verdict errors;
- the method tactics on their own;
- the axioms of proved theorems.
