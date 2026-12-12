# HexGroebner signature F4 restart, `divisible` handover, F2 pivots and batch limit

The handover and route measurements use source `6af0877b9` (`hexgroebner_compute`,
binary sha256 `7b641cce1d65…`), with every ceiling at `2^50` and one thread.
Later commits change only tests and the `binaryPivots` default, which does not
apply to the odd-prime inputs measured here; the F2 and batch measurements pass
the corresponding options explicitly. The raw samples, inputs, traces and
scripts are in
[`raw/hexgroebner-signature-restart-6af0877b9.tar.xz`](raw/hexgroebner-signature-restart-6af0877b9.tar.xz)
(sha256 `cd224ec995c502ce98ca4fdf0f5dd3c679afdd89f0e2f31bab49cce731849529`).

## Method

The method is the same as in [the handover report](hexgroebner-signature-handover.md):
- Arms ran adjacently on one leased CPU (`scripts/bench/cpu_lease.py`,
  `taskset`).
- Trial order alternated (AB/BA).
- Default msolve (`-v 2 -g 2 -t 1`, 037477e3) ran after each development
  trial.
- Hex time is `candidateNanos`.
- Intervals are 95% t-intervals of the mean log ratio over trials.

Every completed sample of every arm returned the same basis. The corpus is
`f4-fixed-corpus-v2`. Every completed sample is retained, including the
rejected variants.

## Development cases

There were six trials. reimer7 and KLYZ22 ran only `f4,auto`.

| case | plain s | auto s | signature s | msolve s | handover (round) | auto / plain [95% CI] | auto / signature [95% CI] | auto / msolve [95% CI] |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| kat11 | 1.401 | 0.851 | 0.853 | 0.170 | none | 0.608 [0.604, 0.612] | 0.997 [0.983, 1.010] | 5.0 [4.8, 5.1] |
| kat12 | 8.623 | 4.733 | 4.727 | 0.960 | none | 0.547 [0.540, 0.554] | 1.000 [0.995, 1.005] | 4.9 [4.9, 5.0] |
| dense-quadratic10 | 0.846 | 0.521 | 0.519 | 0.130 | none | 0.617 [0.609, 0.625] | 1.006 [0.990, 1.021] | 4.0 [4.0, 4.1] |
| cyclic7 | 0.132 | 0.145 | 0.735 | 0.050 | divisible (11) | 1.100 [1.094, 1.107] | 0.197 [0.196, 0.198] | 2.9 [2.9, 2.9] |
| eco11 | 0.469 | 0.470 | 1.485 | 0.200 | early (2) | 1.000 [0.995, 1.006] | 0.315 [0.311, 0.320] | 2.3 [2.3, 2.4] |
| reimer7 | 0.785 | 0.811 | – | 0.560 | early (11) | 1.030 [1.024, 1.036] | – | 1.4 [1.4, 1.5] |
| KLYZ22 | 1.070 | 1.075 | – | 0.480 | gap (2) | 1.004 [0.999, 1.009] | – | 2.2 [2.2, 2.2] |

On cyclic7, `auto` was 1.52× plain before this change. It now hands over at
round 11 instead of 15.

## Restart variants

These were four-trial AB/BA runs of `auto`, in seconds, with plain F4 as the
first arm.

| case | plain | before | echelon restart | carried labelled basis |
|---|---:|---:|---:|---:|
| cyclic7 | 0.132 | 0.200 | 0.202 | 0.216 |
| eco11 | 0.471 | 0.472 | 0.471 | 0.444 |
| reimer7 | 0.790 | 0.812 | 0.809 | 0.819 |
| KLYZ22 | 1.077 | 1.075 | 1.064 | 1.067 |

"Before" is the restart from the raw input.

The echelon restart skips one input elimination. Carrying the labelled basis
and the abandoned round's elements into plain F4 is sound, because they are
ideal members. On cyclic7, though, it forms more pairs (127k against 110k) and
is slower, so it was dropped.

## `divisible` handover

`trace.jsonl` holds per-degree-class gate counters of `auto` for every corpus
input. Each input ran to completion or for 60 s.

A degree class of at least 50 new elements, with zero reductions under 25% of
them and at least 30% divisible, occurs only in two families:
- cyclic7 and cyclic9: divisible shares of 30% and 31%.
- reimer8: 35%, one degree class before msolve's `early` test fires.

The closest misses where msolve stays in signature mode:
- kat14 and kat15: 22% and 24%, at 98 and 122 new elements.
- noon and minrank: under 10% for classes of at least 50.

### Held-out Katsura

kat16, kat17 and kat18 are outside the corpus and were not used to choose the
test. They were generated in the corpus convention at p = 32003 and 2^31 − 1
and traced under `auto` with the same binary. The traces and msolve logs are in
[`raw/hexgroebner-signature-katsura-6af0877b9.tar.xz`](raw/hexgroebner-signature-katsura-6af0877b9.tar.xz)
(sha256 `bbbfb0a427c23605a1219dc08fbf599c9bbf9e79d3b4f9f4a1c5a88e749bbd2a`).
Both primes gave the same counters for the first large degree class:

| input | new elements | zero reductions | divisible share | Hex handover | msolve handover |
|---|---:|---:|---:|---|---|
| kat16 | 141 | 4 | 24.8% | `work`, degree 6 | `work`, degree 5 |
| kat17 | 170 | 8 | 25.9% | `work`, degree 5 | `work`, degree 5 |
| kat18 | 192 | 5 | 26.6% | `work`, degree 5 | `work`, degree 5 |

The share grows by about one point per variable. At that rate it would reach
30% at about kat21 or kat22. No input fires `divisible`. Hex hands over for msolve's reason, `work`:
- On kat17 and kat18, Hex stops during the degree 5 elimination, which msolve
  also stops.
- On kat16, Hex completes degree 5 and stops in degree 6.

`scripts/ci/check_groebner_handover.py` checks the handover reason on kat16
and kat17 at both primes. It runs nine rounds, about 16 s in total.

## Corpus

| family | inputs | plain total s | auto total s | signature total s | worst auto / min(plain, signature) | auto handovers |
|---|---:|---:|---:|---:|---|---|
| KLYZ | 6 | 100.1 | 100.4 | 6 timeouts | 1.02 (KLYZ13-15) | gap 6 |
| cyclic | 6 | 172.2 (+2 timeouts) | 164.7 (+2 timeouts) | 1.6 (+4 timeouts) | 1.06 (cyclic7-31) | divisible 4, timeout 2 |
| dense-quadratic | 12 | 72.0 | 32.0 | 31.6 | 1.06 | none 12 |
| eco | 6 | 1.0 (+4 timeouts) | 1.0 (+4 timeouts) | 3.2 (+4 timeouts) | 1.02 | early 2, timeout 4 |
| kat | 6 | 0.03 (+4 timeouts) | 0.03 (+4 timeouts) | (+4 timeouts) | 1.02 | none 2, timeout 4 |
| minrank | 6 | 0.2 | 0.3 | 0.3 | 1.63 | none 6 |
| noon | 6 | 0.6 | 1.9 | 1.9 | 3.11 (noon7-31) | none 6 |
| positive-dimensional | 12 | 0.006 | 0.011 | 0.01 | 1.99 | none 6, outgrown 6 |
| reimer | 6 | 57.6 | 57.4 | 5.9 (+4 timeouts) | 1.09 (reimer6-31) | divisible 2, early 4 |
| sparse-structured | 6 | 0.001 | 0.002 | 0.002 | 1.59 | none 6 |
| triangular | 6 | 0.009 | 0.012 | 0.012 | 1.49 | early 4, none 2 |

No input returned different bases between completed arms. The sweep has a
120 s timeout and one sample per arm.

On cyclic9 the `divisible` test now hands over before the work stop, and
`auto` is faster than plain F4 in total. The noon and minrank losses are in the
signature phase itself (slice 3), not in handover decisions.

## eco14

With `--route auto`, eco14 hands over at round 2 (`early`) over both odd
primes, as msolve does. The signature-only route never hands over by
definition.

Plain F4 times, which `auto` follows, against default msolve (two-trial AB/BA
medians):

| input | plain, batch 1024 | plain, whole degree | whole / 1024 [95% CI] | msolve |
|---|---:|---:|---:|---:|
| eco14-31 | 573.5 s (43 rounds) | 604.2 s (25 rounds) | 1.05 [0.37, 2.99] | 67.5 s |
| eco14-15 | 555.7 s | 520.5 s | 0.94 [0.44, 2.00] | 42.0 s |
| eco14-2 (binary pivots off / on) | 196.3 s / 96.7 s | | | |

msolve's plain F4 also runs 25 rounds and spends 91% of its time in linear
algebra. With whole-degree batches, Hex does less work and builds fewer rows
and entries, yet is no faster. The gap to msolve is therefore elimination
cost, not batching.

## Batch limit

Plain F4 ran on every corpus input (primary, held-out and lex, all three
primes) with three batch limits: 1024 (the default), 4096, and the whole degree
(`--batch-size 2^40`). This was two trials, AB then BA, with a 120 s timeout.
The two orders ran at the same time on distinct leased CPUs, so absolute times
are higher than in the development table.

Inputs with an interval excluding 1, or a timeout in one arm only:

| input | 1024 s | 4096 / 1024 [95% CI] | whole / 1024 [95% CI] |
|---|---:|---:|---:|
| KLYZ12-15 | 29.2 | 2.93 [2.40, 3.58] | 3.20 [2.00, 5.12] |
| KLYZ12-31 | 30.2 | 3.00 [1.81, 4.99] | 3.11 [3.08, 3.15] |
| KLYZ13-15 | 23.3 | 2.55 [1.57, 4.13] | 2.45 [0.52, 11.6] |
| KLYZ13-31 | 21.7 | 2.97 [0.93, 9.47] | 3.05 [2.24, 4.15] |
| cyclic9-15 | 79.5 | timeout | timeout |
| cyclic9-2 | 86.4 | 1.39 (one timeout) | 1.42 (one timeout) |
| dense-quadratic12-15-heldout | 40.0 | timeout | timeout |
| dense-quadratic12-31-heldout | 36.3 | timeout | timeout |

All other completed inputs lie within 0.9 to 1.1 of the 1024 arm, with
intervals spanning 1. No input is meaningfully faster with a larger limit.

A six-input AB/BA comparison of smaller limits (`small-batch.jsonl`, 300 s
timeout) shows that 1024 is also better than 512 and 256:

| input | 1024 s | 512 / 1024 | 256 / 1024 |
|---|---:|---:|---:|
| KLYZ12-31 | 29.9 | 1.39 [1.17, 1.65] | 2.33 |
| cyclic9-31 | 80.2 | 1.21 [0.85, 1.71] | 1.74 [1.30, 2.33] |
| kat12-31 | 9.57 | 1.04 [0.88, 1.23] | 1.25 [1.14, 1.37] |

dense-quadratic10, eco11 and reimer7 lie within 3% in both comparisons.

The limit stays at 1024. Rounds split by the limit install their new elements
before the rest of the degree is selected, so later pairs of the same degree
meet a larger basis. On KLYZ12-31, the whole-degree arm compared with 1024:
- selects 7% more targets (31481 against 29300);
- makes 24% more zero reductions (17101 against 13792);
- charges 46% more work.

Its time is 3.1× as long, so time grows faster than work on these larger
matrices. This outweighs the repeated symbolic preprocessing of split rounds. On eco14 the
whole-degree arm is inconclusive (above).

## Binary pivots

Two-trial AB/BA, plain F4, every characteristic-two corpus input, 300 s
timeout. These are the inputs above a millisecond.

| input | off s | on s | on / off [95% CI] |
|---|---:|---:|---:|
| cyclic7-2 | 0.124 | 0.094 | 0.760 [0.696, 0.830] |
| cyclic9-2 | 89.9 | 34.4 | 0.383 [0.299, 0.491] |
| dense-quadratic8-2 | 0.050 | 0.031 | 0.615 [0.556, 0.681] |
| dense-quadratic10-2 | 1.513 | 0.495 | 0.328 [0.261, 0.411] |
| dense-quadratic8-2-heldout | 0.047 | 0.030 | 0.633 [0.512, 0.783] |
| dense-quadratic10-2-heldout | 1.260 | 0.429 | 0.340 [0.234, 0.494] |
| dense-quadratic12-2-heldout | 202.0 | 82.4 | 0.408 [0.190, 0.878] |
| eco11-2 | 0.120 | 0.094 | 0.779 [0.701, 0.866] |
| eco14-2 | 196.3 | 96.7 | 0.497 [0.183, 1.350] |
| eco15-2 | 177.8 | 92.0 | 0.517 [0.375, 0.711] |
| minrank q=6 | 0.017 | 0.014 | 0.795 [0.681, 0.927] |
| minrank q=7 | 0.155 | 0.076 | 0.490 [0.423, 0.568] |

Bases agree on every input. No input above a millisecond is slower. The
sub-millisecond ratios range from 0.68 to 1.24 with intervals spanning 1. So
`binaryPivots` now defaults to `true`.

cyclic10-2 did not finish within 1800 s with either setting.
