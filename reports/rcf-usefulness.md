# `rcf` on the goals Lean users write

This report asks whether the `rcf` front-end of `HexRealTactic` is useful on
real-arithmetic goals taken from Mathlib, competition problem sets and Lean
Zulip. It compares `rcf` with `nlinarith` (no hints), with a routine
workflow, and with the original proof where one exists.

The data is in [`data/rcf-usefulness/`](data/rcf-usefulness):

- `corpus.jsonl` has the goals;
- `attempts.jsonl` has every attempt;
- `summary.json` has the per-goal outcomes and the tables;
- `scope.json` has the scope counts.

The harness is in
[`scripts/bench/rcf_usefulness/`](../scripts/bench/rcf_usefulness).

## Summary

- **miniF2F and Zulip goals: `rcf` is much stronger than `nlinarith`.**
  - miniF2F: `rcf` proves 86 of the 112 statements; `nlinarith` proves 31.
    `rcf` proves 51 of the 55 polynomial statements and 35 of the 57 that use
    division, `√`, `|·|` or `rpow`.
  - Zulip: `rcf` proves 38 of the 45 goals that users reported as hard;
    `nlinarith` proves 8.
  - Typical cost is 0.2 to 3 s, 1.7 to 3 times `nlinarith`'s time on the
    goals both prove.
- **Closed constants.** `rcf` proves 31 of the 33 goals with `π`, `√2`, `√5`
  and the golden ratio, including closed comparisons such as
  `√2 + √3 < √10` and `3.14159265358979323846 < π`. `π` needs no
  registration of the user's own.
- **Sampled Mathlib call sites: little gain.**
  - Both tactics prove nearly every verifiable `nlinarith` site, 55 vs 52 of
    55. `rcf` is about 3 times slower.
  - On the near-polynomial sample `rcf` proves 12 goals that `nlinarith`
    misses, but `std` proves all but 2 of them, and `rcf` is 5.3 times
    slower on the goals both prove.
  - On `linear_combination` sites it proves 5 of 5, against 3 for
    `nlinarith`.
- **No wrong "false" verdicts.** On no counted goal does `rcf` report a true
  goal false. When it cannot read a hypothesis, it says that the goal was
  not decided without it, and names the hypothesis.
- **Timeouts are the main failure.** 35 of the 54 `rcf` failures on counted
  goals are 60 s timeouts. `nlinarith` never times out, and proves 1 of
  those 35 goals. 30 of the 35 are near-polynomial goals.
- **Verdict.** It is useful to announce for polynomial and near-polynomial
  goals of the miniF2F and Zulip kind, and for closed constants. It does not
  replace `nlinarith` on the sampled Mathlib goals. On hard goals, such as
  most of the compfiles and Archive statements, it can take a minute to
  fail.

## Corpus

| Source | Selected | How |
| --- | --- | --- |
| `mathlib-nlinarith` | 97 | `nlinarith` call sites in Mathlib and Archive whose goal is polynomial over `ℝ` |
| `mathlib-linear_combination` | 20 | the same for `linear_combination` (polyrith's output; polyrith is no longer in Mathlib) |
| `mathlib-routine` | 100 | seeded sample of polynomial `linarith` and `positivity` goals from the same files |
| `mathlib-near` | 60 | seeded sample of call sites with `|·|`, `max`/`min`, division, `√`, `π` or `rpow` |
| `minif2f` | 112 | miniF2F test and valid statements that are real arithmetic after `intros` (55 polynomial) |
| `compfiles` | 16 | compfiles problems without a `determine` answer, same filter (4 polynomial) |
| `archive` | 3 | Mathlib Archive IMO theorems, same filter |
| `zulip` | 45 | goals from Lean Zulip threads where users were stuck (22 polynomial) |
| `constants` | 33 | goals with `π`, `√2`, `√5` and other constants, from Mathlib's bounds and identities |

Mathlib (`a7bad5ae4`) was re-elaborated with an extra elaborator for each
tactic. The elaborator records the goal and then declines, so Mathlib's own
elaborator runs unchanged.

Each goal is printed as a standalone `example` over `ℝ`:

- It keeps the real variables and the hypotheses that are real arithmetic, and
  drops the others.
- `nlinarith` treats real-valued subterms such as `f x`, `‖v‖`, `↑n` and
  `Real.log x` as atoms. They are replaced by fresh variables, and a `Nat.cast`
  atom keeps `0 ≤ t`.
- Of the 1,619 call-site goals recorded, 576 are outside scope. Most are over
  ℕ, ℤ, ℂ or a general field, or have a goal outside real arithmetic
  (`scope.json`).

Competition statements come from miniF2F-lean4 `5746b7d6c` and compfiles
`b5dd7bc53`, and are tested verbatim. Two counted goals are false as stated:
`√2 + √3 < π` (the left side is about 3.146) and Zulip `z07`, a strict form of
the Motzkin inequality, which is zero at `x = y = 1`.

## Method

Each goal was tried with up to five arms:

- `rcf`.
- `nlinarith`, with no hints.
- `std`: `first | positivity | (norm_num; done) | nlinarith`.
- `orig`: the original Mathlib call, or the Zulip resolution where it is a
  short tactic.
- `rcf+pi`: `rcf` with an explicit `import HexRealCoefficients.Pi`, on goals
  that mention `π`. The `HexRealCoefficients` umbrella already imports that
  registration, so this arm now matches `rcf` on every goal.

The measurements use `99b871d30`.

Each attempt is a separate `lake lean` process:

- It imports Mathlib, `HexRealTactic` and `HexRealCoefficients`, with
  `maxHeartbeats 0` and `Elab.async false`.
- It times `theorem … := by <tactic>`, including the kernel check.
- An attempt counts as proved only if there are no errors and `sorryAx` is not
  among the axioms. Every `rcf` proof uses only `propext`, `Classical.choice`
  and `Quot.sound`.
- The timeout is 60 s of wall time from the start of the declaration,
  enforced by killing the attempt's process group.
- The run used a 192-CPU build host with 32 CPUs reserved for it. 32
  attempts ran concurrently, each pinned with `taskset` to its own reserved
  CPU, recorded per attempt. Attempt order was shuffled, and each attempt ran
  once.

**Category.** Each goal is classified by `rcf` against `nlinarith`: `rcf`
only, both, `nlinarith` only, or neither.

**Unverified goals.** The `orig` arm checks the standalone rendering. If
`orig` fails and no other arm proves the rendered goal, the rendering may have
lost a needed hypothesis, or the call cannot run outside its file. Such goals
are reported as unverified and not counted. Excluding them removes only
"neither" goals. Most of the unverified Mathlib goals are generalized ones
whose hints refer to the original atoms.

**Review.** A Codex review of the method before the first full run changed
four things:

- added the `std` arm and the routine Mathlib sample;
- added the `orig` control;
- classified competition statements after `intros` while testing them
  verbatim;
- reported solve counts at 1, 10 and 60 s.

## Reproducing

From the repository root:

```sh
python3 scripts/bench/rcf_usefulness/rerun.py --fresh    # without --fresh, resumes a run at this revision
```

The command:

- writes the harness's Mathlib-dependent Lean helpers
  (`lean/RcfUse/*.lean.in`) into `.lake/rcf-usefulness/`, a generated Lake
  project that requires the monorepo by path, builds it, and elaborates the
  attempts' imports once so that no timed attempt builds a dependency;
- runs every arm on every goal of `corpus.jsonl`, and the closed-constant
  probe;
- rewrites `summary.json` and prints the results table.

Without reserved CPUs (`HEXR_CPUS`), each attempt is pinned to a CPU chosen
by `scripts/bench/idle_core.py`, away from the other running attempts. No
Hex or bench target imports the helpers. To rebuild the corpus, run
`capture_mathlib.py`, `extract_statements.py`, `classify.py` and
`build_corpus.py` (see their docstrings). The sources are miniF2F-lean4 and
compfiles at the revisions above, plus the `zulip` and `constants` rows of the
current corpus.

## Release metric

The release metric reads the same corpus through two more scripts.

- `tag_corpus.py corpus.jsonl` adds, to every goal:
  - `key`, a name-independent hash used to find duplicates;
  - `family`: `qe`, `positivity`, `eq` or `nra`;
  - `tier`: `realistic`, `large` or `perf`, from its size;
  - `heldout`.

  Held-out membership is drawn from the key once, when a goal first enters the
  corpus, and is kept after that. A later edit of a goal (a capture fix, say)
  therefore never moves it between the metric set and the held-out set. Every
  other field follows the current statement.
- `report.py corpus.jsonl results.jsonl --reference ref.jsonl` reports, per arm
  and family, the proved count, times and decline classes, over the metric
  goals and separately over the held-out goals. It also reports the value
  added over Mathlib's `nlinarith` and `positivity`, and the goals that ran
  out of budget. Three bug classes come first, and any count above zero blocks
  a release:
  - kernel-rejected;
  - proved a goal expected false;
  - refuted a true goal.

A goal with an expected outcome (`expect`, with the reason in `expect_why`) is
kept out of the counts and listed row by row, in one of three classes:

- false as captured: a corpus artefact, such as a hypothesis dropped or a link
  between terms lost at capture;
- false as stated;
- an expected decline outside the fragment.

`run_corpus.py --heartbeats default --tier realistic` gives the metric run.
Its docstring describes the shared result cache. Use `--no-cache` for a timing
comparison, which needs adjacent paired rounds.

## Results

Medians are over each tactic's proved goals. "rcf ÷ nlinarith" is the median
ratio on goals both prove. "std" and "orig" count proved goals.

| Source | Goals | Unverified | rcf only | both | nlinarith only | neither | rcf median | nlinarith median | rcf ÷ nlinarith (both) | std | orig |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| mathlib-nlinarith | 55 | 42 | 3 | 52 | 0 | 0 | 263 ms | 78 ms | 3.0× | 52 | 51/55 |
| mathlib-linear_combination | 5 | 15 | 2 | 3 | 0 | 0 | 343 ms | 80 ms | 3.4× | 3 | 5/5 |
| mathlib-routine | 62 | 38 | 5 | 57 | 0 | 0 | 237 ms | 75 ms | 3.1× | 62 | 61/62 |
| mathlib-near | 40 | 20 | 12 | 27 | 1 | 0 | 621 ms | 124 ms | 5.3× | 38 | 38/40 |
| minif2f | 112 | 0 | 55 | 31 | 0 | 26 | 319 ms | 107 ms | 1.7× | 31 | – |
| compfiles | 16 | 0 | 1 | 0 | 0 | 15 | 497 ms | – | – | 0 | – |
| archive | 3 | 0 | 0 | 0 | 0 | 3 | – | – | – | 0 | – |
| zulip | 45 | 0 | 30 | 8 | 0 | 7 | 346 ms | 100 ms | 2.7× | 12 | 11/11 |
| constants | 33 | 0 | 31 | 0 | 0 | 2 | 809 ms | – | – | 3 | 10/10 |

The same goals split by fragment:

| Source, fragment | Goals | rcf proves | nlinarith proves | std proves |
| --- | --- | --- | --- | --- |
| minif2f, polynomial | 55 | 51 | 28 | 28 |
| minif2f, division / `√` / `|·|` / `rpow` | 57 | 35 | 3 | 3 |
| zulip, polynomial | 22 | 21 | 6 | 8 |
| zulip, other | 23 | 17 | 2 | 4 |
| compfiles, polynomial | 4 | 1 | 0 | 0 |
| compfiles, other | 12 | 0 | 0 | 0 |

**By deadline.** On miniF2F, `rcf` proves 67 goals within 1 s, 82 within
10 s and 86 within 60 s; `nlinarith` proves 31 within 1 s and no more after.
On the Mathlib `nlinarith` sites, `rcf` proves 54 within 1 s and 55 within
10 s; `nlinarith` proves 52 within 1 s.

**Against the routine workflow.**
- On Zulip goals, `rcf` proves 26 that `std` misses, and `std` proves none
  that `rcf` misses.
- On miniF2F, the counts are 55 and 0.
- On the constants, they are 29 and 1 (`Real.cos (π / 3) = 1 / 2`).
- On the Mathlib near-polynomial sample, they are 2 and 1.

## Goals `rcf` closes and `nlinarith` does not

Neither `nlinarith` without hints nor `std` closes any of these. Times are
`rcf`'s wall time, including the kernel check.

| Source | Statement | rcf |
| --- | --- | --- |
| Zulip (Motzkin polynomial, not a sum of squares) | `(x y : ℝ) : 0 ≤ 1 - 3 * x ^ 2 * y ^ 2 + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2` | 10.4 s |
| Zulip (Cauchy–Schwarz, user needed a `positivity` hint) | `(a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)` | 1.0 s |
| Zulip (AM–GM with a square root) | `(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2` | 3.6 s |
| miniF2F `imo_1962_p2` | `(x : ℝ) (h₀ : 0 ≤ 3 - x) (h₁ : 0 ≤ x + 1) (h₂ : 1 / 2 < Real.sqrt (3 - x) - Real.sqrt (x + 1)) : -1 ≤ x ∧ x < 1 - Real.sqrt 31 / 8` | 12.3 s |
| miniF2F `algebra_bleqa_apbon2msqrtableqambsqon8b` | `(a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : b ≤ a) : (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b)^2 / (8 * b)` | 32.4 s |
| miniF2F `amc12a_2011_p18` | `(x y : ℝ) (h₀ : abs (x + y) + abs (x - y) = 2) : x ^ 2 - 6 * x + y ^ 2 ≤ 8` | 8.5 s |
| miniF2F `amc12_2000_p20` | `(x y z : ℝ) (h₀ : 0 < x ∧ 0 < y ∧ 0 < z) (h₁ : x + 1/y = 4) (h₂ : y + 1/z = 1) (h₃ : z + 1/x = 7/3) : x*y*z = 1` | 2.9 s |
| miniF2F `algebra_apbpceq2_abpbcpcaeq1_aleq1on3anbleq1ancleq4on3` | `(a b c : ℝ) (h₀ : a ≤ b ∧ b ≤ c) (h₁ : a + b + c = 2) (h₂ : a * b + b * c + c * a = 1) : 0 ≤ a ∧ a ≤ 1 / 3 ∧ 1 / 3 ≤ b ∧ b ≤ 1 ∧ 1 ≤ c ∧ c ≤ 4 / 3` | 0.47 s |
| Mathlib Archive `Imo2008Q4`, a `linear_combination` site with a degree-6 coefficient | `(w x y z : ℝ) (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hprod : w * x = y * z) : (x ^ 2 + w ^ 2) * y ^ 2 * z ^ 2 * (y ^ 2 + z ^ 2) = w ^ 2 * x ^ 2 * (z ^ 2 + y ^ 2) * (w ^ 2 + x ^ 2)` | 3.5 s |
| constants | `√2 + √3 < √10` | 2.3 s |

Other goals in this category:

- `(x : ℝ) (xpos : x > 0) : x + 1 / x ≥ 2`;
- `(a b c : ℝ) : min a b + c = min (a + c) (b + c)`;
- `(a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) : a * b + |a - b| ≤ 1`;
- `∀ x : ℝ, x ^ 2 - π * x + 3 > 0` and `∃ x : ℝ, x ^ 3 - √2 * x - 1 = 0`;
- the `π` bounds from `3 < π` to `3.14159265358979323846 < π`, and
  `√2 * √3 = √6`;
- `(2^2014 + 2^2012) / (2^2014 - 2^2012) = 5 / 3`, in 49 ms;
- many linear and rational systems with a conjunction goal, which `linarith`
  cannot split.

## Failure modes of `rcf`

There are 54 `rcf` failures on counted goals.

### Timeouts

35 failures are 60 s timeouts. `nlinarith` has no timeouts, and proves 1 of
the 35 goals (`Hurwitz.lean:314`, with `|·|` and `√5`).

- **Near-polynomial goals (30).** These contain division, `√`, `|·|` or
  `rpow`. 27 are competition statements: 14 from miniF2F, 11 from compfiles
  and 2 from the Archive. Examples are `imo_2006_p3`, with `9 * √2 / 32` as
  a coefficient in three variables; `amc12a_2002_p13`; and the compfiles
  inequalities `imo1995_p2`, `imo2000_p2` and `imo2005_p3`, with division by
  variables. The other 3 are 2 Zulip goals and 1 Mathlib site.
- **Polynomial goals of degree 3 to 15 (4).** These are `aime_1990_p15`,
  `usa1977_p3`, `usa2001_p3` and `usa2004_p5`.
- **A goal with a `ℕ` cast (1):** Zulip `z20`, which also has division and
  `√`.

### Unsupported terms

9 failures:

- **Real or variable exponents (6)**, such as `2 ^ t`, `b ^ a` and
  `a ^ r * (a - b)`. The message names the term:
  `the goal is not polynomial: it contains p ^ (2 * n)`.
- **Square roots (2).** In Archive `imo2006_q3`, `√2` is a coefficient beside
  three quantified variables (`it contains √2`). In `aime_1990_p2`, a closed
  root under a real power, `(52 + 6 * √43) ^ (3 / 2)`, is reported as a
  `symbolic or non-rational coefficient`.
- **Trigonometric values (1):** `Real.cos (π / 3) = 1 / 2`.

### Dropped hypotheses

7 failures: hypotheses that `rcf` cannot read. In each case the message says
that the goal could not be decided without those hypotheses, and names them:

```
virtual_subst: failed: virtual_subst: could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
h₁ : ∀ (x : ℝ), x ^ 2 + a * x + b = (x - a) * (x - b)
  it is not quantifier-free
```

That message came from `amc12b_2002_p6`.

- **Quantified hypotheses (3):** `amc12b_2002_p6` and `mathd_algebra_140`,
  with a polynomial identity `∀ x, …` as a hypothesis, and `imo_1973_p3`,
  with `∃ x, …`.
- **Real exponents in a hypothesis (2):** `amc12a_2016_p2` and
  `mathd_algebra_59` (`4 ^ b + 2 ^ 3 = 12`).
- **A rational identity under `∀ x` (1):** `mathd_algebra_13`.
- **Hypotheses over ℕ (1):** Zulip `z17` has `(N n : ℕ)` with `1 / ε < N`
  and `N ≤ n`.

### False goals

`rcf` reports both false counted goals as false. For `√2 + √3 < π` the message
is `the closed comparison is false: it proves π < √2 + √3`.

### Other

- **A goal over ℕ with contradictory real hypotheses (1).** Zulip `z43` is
  `(a : ℝ) (h : a ^ 2025 < 1) (g : a > 2) : 0 = 1`, with `0 = 1` in ℕ. `rcf`
  reports `comparison operand is not real` and does not try to refute the
  hypotheses.

## Closed constants under a dummy quantifier

`closed-wrap.jsonl` asks six closed goals again under `∀ _x : ℝ`, with its
attempts in `closed-wrap-attempts.jsonl`. `rcf` proves the five true ones in
0.2 to 2.5 s. On the false `√2 + √3 < π` it fails after 24 s with
`supplied bounds did not establish the goal`, where the closed goal itself
gets a false verdict.

## Method order

`method-attempts.jsonl` runs each method alone on every goal, stage by stage
(`run_corpus.py --arms m:rcf,m:psatz,m:virtual_subst,m:nra,m:cad,rcf`), and
`dispatch_order.py` replays the front end from those runs under other method
orders (`dispatch-order.txt`). The replay of the default orders and the
measured `rcf` arm agree on whether the goal is proved on 485 of 486 goals; on
`compfiles:imo1961_p2b`, near the timeout, `rcf` proves it in 48 s and the
replay times out. On this corpus `cad` proves no goal first under the default
order, and no goal that another method does not also prove on its own, so it
adds no proofs here. What it contributes is coverage of goals outside this
corpus, which this run does not measure.

## Verdict

**Useful today.**
- On miniF2F and the Zulip goals, `rcf` is a strong tool: it proves
  polynomial inequalities and systems, quantified and `↔` statements, and
  goals with division, `√`, `|·|`, `max` and `min`.
- It proves many goals that `nlinarith` cannot without hand-written hints.
  The score on the goals users report on Zulip as hard is 30 to 0, and on
  miniF2F it is 55 to 0.
- It decides closed comparisons with `π` and square roots.
- The proofs are kernel-checked, typically in under 3 s.
- It reports no counted true goal false.

**Not useful today.**
- On the sampled, verifiable Mathlib call sites it adds little: it is about
  3 times slower on the `nlinarith` sites, and `std` also proves most of its
  near-polynomial wins.
- On the harder compfiles and Archive statements it proves 1 of 19.
- On hard goals it does not stop within 60 s: 35 counted goals time out.

**The largest observed cost among counted failures** is time spent searching
on hard near-polynomial goals. Hard near-polynomial goals are 30 of the 35
timeouts, which are 35 of the 54 counted failures. Of the 35 goals on which
`rcf` timed out, `nlinarith` fails 34 in under 0.3 s. These runs set
`maxHeartbeats 0` and a 60 s wall-clock timeout. Under the default limit the
cost is the time to `maxHeartbeats`, and each method and each purified
target has its own budget, so the data do not show how long `rcf` would run
before stopping. **By deadline** gives proof counts at 1, 10 and 60 s for
each source.
