# hex-real-tactic

One tactic for real arithmetic. `HexRealTactic` makes `rcf` the single
front-end for the decision procedures over `ℝ`. It reads the shape of the
goal, keeps the methods that can apply, and tries them in order of measured
cost until one closes the goal:

| Method | Tactic | Library | Goals |
| --- | --- | --- | --- |
| Positivstellensatz | `rcf (method := .psatz)` | [hex-virtual-subst](hex-virtual-subst.md) | universal polynomial goals refuted by products of the hypotheses, the negated goal and squares |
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

- `(method := .m)` runs the method `m` (`.psatz`, `.rcf`, `.virtualSubst`,
  `.nra`, `.cad`) and nothing else, even where the shape pass would skip it. Its own
  error is reported verbatim. The default `.auto` dispatches.
- `(methods := [.m₁, …])` restricts the methods dispatch may try. The order
  stays the dispatch order.
- `(cells := n)` is the cells budget of the coverings search of `nra`,
  passed to the entry point `Hex.Coverings.Tactic.nra goal budget`. The
  default 2,000 is the coverings default.
- `[h₁, …]` are the hypotheses handed to `virtual_subst`, which uses only
  the hypotheses it is given. Without them it first receives the hypotheses
  that `nra` and `cad` use on their own: those of the local context that
  reify quantifier-free over its real variables. If it fails with these, it
  runs again with none, since a hypothesis the goal does not need can raise
  its degree. The error reported is that of the first run. The hints are
  also the hypotheses of `psatz`, which otherwise uses those that `nra` and
  `cad` use, once. The univariate method uses no hypotheses.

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
- `psatz`, `virtual_subst`, `nra`, `cad`: when the goal has a non-polynomial
  term. The shared reifier refuses every non-variable atom.
- `psatz`: when a real quantifier is nested or the block has an `∃`; it
  refutes the negated matrix of a universal sentence.
- `nra`: when a quantifier is nested, or when the block mixes `∀` and `∃`, or
  when an existential goal mentions real variables of the local context.

The pass never skips a method that could prove the goal, with one exception:
`psatz` prenexes its goal, so run alone it also proves some nested goals that
prenex to one block of `∀`, which dispatch leaves to the complete methods. A goal it lets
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
failure.

A method that dropped a hypothesis never reports the goal false. Its false
verdict decides only the weaker goal without that hypothesis, so it reports
the goal undecided (`<method>: could not decide the goal: without the
hypotheses it did not use, …`) and names each dropped hypothesis with why it
was not used, such as the reifier's refusal of `(x - 9) / (x + 1)`. The
front-end wraps a false verdict of the univariate method the same way when
the local context has a propositional hypothesis; it recognizes that method's
false verdicts by their start (`univariateFalse`), so a new false verdict of
the univariate method must be added there. An undecided verdict is not in
`falseVerdicts`. The front-end recognizes a verdict by the start of its message
(`falseVerdicts`). A verdict whose wording changes is treated as an ordinary
failure, so the only cost is the remaining attempts.

When every method fails or is skipped, the error has one line per method in
dispatch order:

```
rcf: no method proved the goal.
rcf: not applicable: it needs exactly one quantified real variable, and the goal has 2
psatz: failed: <the method's error>
virtual_subst: failed: <the method's error>
nra: not allowed by `methods`
cad: failed: <the method's error>
```

## Dispatch order

The order is univariate, `psatz`, `virtual_subst`, `nra`, `cad`.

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
development host with load average 51 to 212 (context, not a filter). The
runs are in `reports/data/hex-real-tactic-dispatch.json`, together with an
earlier pair and audit arm taken before dispatch bounded `nra` (§ Bounding
`nra`). The two sets agree on every outcome. The largest change is `nra` on
`n4`, which failed after 72 s then and fails after 180 ms now. The order effect is
small next to the gaps between methods. The median ratio of arm A to arm B
times is 1.00 to 1.02 per method, and the largest max/min spread of a cell
over the four runs is 1.76. No rerun was needed.

| Goal | Statement | univariate | `virtual_subst` | `nra` | `cad` |
| --- | --- | --- | --- | --- | --- |
| u1 | `∀ x : ℝ, x ^ 2 + 1 > 0` | proved 6 ms | proved 123 ms | proved 214 ms | proved 304 ms |
| u2 | `∃ x : ℝ, x ^ 3 = 2` | proved 6 ms | proved 138 ms | proved 204 ms | proved 764 ms |
| u3 | `∀ x : ℝ, x ^ 6 - 3 * x ^ 2 + 3 > 0` | proved 4 ms | proved 152 ms | proved 752 ms | failed 101 ms |
| u4 | `∃ x : ℝ, x ^ 5 - x - 1 = 0` | proved 6 ms | proved 170 ms | failed 90.8 s | failed 99 ms |
| u5 | `∀ x : ℝ, x ^ 2 > 0` | failed 4 ms | failed 83 ms | failed 99 ms | failed 80 ms |
| q1 | `∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y` | skipped | proved 162 ms | proved 1.2 s | proved 1.1 s |
| q2 | `∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b` | skipped | proved 270 ms | skipped | proved 3.4 s |
| q3 | `∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0` | skipped | proved 189 ms | skipped | proved 1.8 s |
| q4 | `(x : ℝ) (hx : x > 0) : x * x * x > 0` | skipped | proved 217 ms | proved 396 ms | proved 413 ms |
| n1 | `∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0` | skipped | proved 255 ms | proved 372 ms | proved 2.2 s |
| n2 | `∀ x y : ℝ, x * x + y * y = 1 → x < 2` | skipped | proved 211 ms | proved 1.1 s | proved 2.2 s |
| n3 | `∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x` | skipped | proved 334 ms | proved 7.8 s | proved 6.6 s |
| n4 | `∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y` | skipped | failed 129 ms | failed 180 ms | failed 173 ms |
| n5 | `∃ x y : ℝ, x ^ 3 - y ^ 2 = 1 ∧ x + y > 3` | skipped | proved 504 ms | proved 369 ms | proved 6.6 s |
| n6 | `∀ x y : ℝ, x ^ 3 * y ^ 3 + 1 > 0 ∨ x * y < 0` | skipped | failed 137 ms | proved 2.0 s | proved 3.3 s |
| c1 | `∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0` | skipped | proved 191 ms | skipped | proved 733 ms |
| c2 | `∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2` | skipped | proved 158 ms | skipped | proved 472 ms |
| c3 | `(a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0` | skipped | proved 412 ms | skipped | proved 3.7 s |
| c4 | `∀ x : ℝ, ∃ y : ℝ, y ^ 3 + x * y + 1 = 0` | skipped | failed 126 ms | skipped | proved 6.3 s |
| c5 | `∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0` | skipped | failed 125 ms | skipped | failed 111 ms |

How the measurements set the order:

- **Univariate first.** On one-variable goals it takes 4 to 6 ms, more than
  15 times less than any other method. Its failure is just as cheap.
- **`virtual_subst` second.** It proves 15 of the 20 goals, including every
  quadratic, block and alternating goal that any method proves except `n6`
  and `c4`. Each proof takes 120 to 510 ms, less than `nra` and `cad` on
  every goal but `n5`. It declines in 80 to 140 ms, so falling through it is
  cheap.
- **`nra` before `cad`.** `nra` and `cad` are reached only when the methods
  before them fail. Where both prove the goal, `nra` is faster on `u1`,
  `u2`, `q4`, `n1`, `n2`, `n5` and `n6`, by factors from 1.04 to 18. On
  `n6`, the one block goal only these two prove, it takes 2.0 s against
  3.3 s. It is slower on `q1` (9%) and `n3` (19%).

`psatz` was placed second from `reports/data/hex-real-tactic-dispatch-psatz.json`:
the same harness and goals with `psatz` added, four runs in an AB/BA pair
with arm A in the order univariate, `psatz`, `virtual_subst`, `nra`, `cad`,
load average 108 to 266. Its median times:

| Goal | `psatz` | Goal | `psatz` |
| --- | --- | --- | --- |
| u1 | failed 96 ms | q4 | proved 167 ms |
| u3 | failed 86 ms | n2 | failed 100 ms |
| u5 | failed 77 ms | n3 | proved 272 ms |
| q1 | proved 138 ms | n4 | failed 113 ms |
| n6 | failed 112 ms | others | skipped (existential) |

- **After the univariate method.** A `psatz` attempt costs 77 to 113 ms
  even when it fails at once: reifying the goal and evaluating its kernel
  form, which `virtual_subst` also pays. In first place it would add that to
  every univariate win of 4 to 14 ms. Second, it costs a univariate goal
  nothing, since the univariate method proves it first or ends dispatch with
  a checked false verdict.
- **Before `virtual_subst`.** It proves `q1`, `q4` and `n3` 13 to 40% faster
  than `virtual_subst`, and fails in about the time `virtual_subst` takes to
  decline. On the goals only later methods prove, a failed `psatz` adds 100
  to 113 ms (`n2`, `n6`). Its value is the polynomial goals no other method
  proves in reasonable time: of ten goals on which `rcf` timed out at 60 s
  (competition inequalities and Mathlib `nlinarith` goals), it proves all ten
  in 0.5 to 3 s, where `virtual_subst` first spent up to 4 minutes in kernel
  replay or failed. One of them, a product bounded on a box, needs the
  degeneracy case splits of the second search.
- **On the larger benchmarks.** On the 53 instances of
  `reports/data/hex-real-tactic-sweep-instances.txt`
  (`scripts/bench/real_tactic_sweep.py`, its `psatz` arm, and `rcf` without
  `psatz` as `rcf (methods := [.rcf, .virtualSubst, .nra, .cad])`), `rcf`
  decides 27 instances with and without `psatz`, and `psatz` alone decides
  2. On the 486 goals of the `rcf` usefulness corpus, `rcf` with `psatz`
  proves 10 goals it did not prove within 60 s, of which `psatz` alone proves
  all ten. The one goal it proved before and not after took 46 s before and
  times out at 60 s in both arms when rerun. A failed `psatz` there takes
  218 ms at the median and 1.2 s at the 95th percentile. With the degeneracy
  splits, `rcf` proves one more goal (the box) and loses none; `psatz` alone
  also proves one goal `rcf` already proved. On the 311 goals `psatz` still
  fails on, its failure takes 200 ms at the median (216 ms without the
  splits), 1.0 s at the 95th percentile (1.2 s), and at most 3.9 s (3.0 s).

Every method runs on the original goal: a failed attempt restores the saved
state, so when `virtual_subst` eliminates some quantifiers and then declines,
the residual formula is not handed to `nra` or `cad`. A hand-off was tried on
the SMT-LIB instances of the coverings sweep that `virtual_subst` does not
decide; `nra` and `cad` decided the residual on only one of them.

On larger SMT-LIB goals, the time `virtual_subst` takes before `nra` runs
matters. `reports/data/hex-real-tactic-sweep.json` has the `rcf.dispatch`
trace times on two trees:

- The tree with DAG-aware coverings reflection (#11302) ran all twelve cases
  of the four `hycomp/simple_ballistics_reach.01` instances that plain `nra`
  proves. The
  cases are the goals the SMT-LIB translation produces by splitting Boolean
  variables, three per instance. Dispatch proves every one through `nra`,
  under the dispatch determinant size 6 of § Bounding `nra`; the `nra`
  attempt takes 2.8 to 44 s. Before it, `virtual_subst` declines in 1.7 to
  40 s on nine cases, but on the three cases of `seq_lazy_lemmas_global_0`
  it runs 25 to 29 minutes first.
- The tree that adds ranked `virtual_subst` elimination with early size
  checks (#11306) ran the three `seq_lazy_lemmas_global_0` cases and
  `kissing_2_4`.
  `virtual_subst` proves the three cases in about 18 s each. On
  `kissing_2_4` it declines after 10 s and `nra` refutes the goal in 12.6 s;
  without #11306, the front-end timed out at 900 s on this goal in the
  end-to-end run of the `virtual_subst` coverage sweep, still inside
  `virtual_subst`.

Dispatch keeps its fixed method order for these goals. The slow declines are
a cost of `virtual_subst` that #11306 removes, and running `nra` first on
large goals was not measured.

## Bounding `nra`

At the coverings default budget, a failed `nra` attempt can cost more than
a minute. On `n4` it runs 72 s before it fails, and on `u4` 95 s, while
`cad` refuses them in 0.19 s and 0.11 s. On `n4`, where the univariate method does not
apply, `cad` would only get its turn after that wait. The probes are in
`reports/data/hex-real-tactic-nra-budget.json`:

- The cells budget does not bound the time. With 50 to 1,000 cells, `n4`
  still fails after 65 to 70 s and `u4` after 90 to 96 s.
- A heartbeat cap does not bound it either. With `maxHeartbeats 30000` and
  50 cells, `n4` fails after 118 s. The time is spent in compiled search code, which does
  not count heartbeats; the heartbeat error comes only after it returns.
- The determinant budget does bound it. `n4` projects a boundary of
  main-variable degree 4, determinant size 8, the coverings default
  `detSize`. With `detSize` 4 to 7, `n4` refuses in under a second
  ("projection determinant budget exhausted"), and the degree budget 8 does
  the same. This is a measurement on `n4`, not a wall-clock bound: the
  determinant check runs inside the recursive search.

When dispatch tries `nra`, it therefore passes `detSize := 6`
(`dispatchDetSize`), so the projected boundaries have main-variable degree at
most 3. Every goal of the measurement set that `nra` proves at the default
budget is still proved: `u1`–`u3`, `q1`, `q4`, `n1`–`n3`, `n5` and `n6`,
in 0.2 to 4.0 s with `detSize` 6, and also with 4, 5 and 7. With this
budget, `nra` on `n4` fails in 180 ms (table above) and `cad` runs next.
Through the front-end, dispatch reaches `nra` on `n4` and `n6` only: it
refuses `n4` in 180 ms and proves `n6` in 2.0 s. A pinned `(method := .nra)`
uses the default determinant size, with the given `cells`. The error of a
dispatched `nra` that runs out of determinant budget says so.

None of the budget settings probed bounds `u4`. Its time goes to model
search and export. It runs 90 to 96 s with 50 to 1,000 cells, and 100 to
114 s with `exportDegree` 4, `exportFuel` 2 or both. With `detSize` 4 to 7 it
still ends in a heartbeat timeout. It is a
univariate goal, so dispatch reaches `nra` on it only when the univariate
method and `virtual_subst` have failed. Bounding that case is coverings work.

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
