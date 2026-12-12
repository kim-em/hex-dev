# HexGroebner signature-based F4, native frames

Slice 1 (`3b7b63805`, driver sha256 `d9c10f4f3b68…`) against this branch
(driver sha256 `bfec84978135…`) and default msolve 0.11.0 (`-v 2 -g 2 -t 1`, binary
sha256 `b7805574861c…`). All Hex ceilings at `2^50`, prime `2^31 - 1`, degree
reverse lexicographic order, route `signature` in both Hex arms. Raw samples,
the measurement scripts and the corpus check are in
[`raw/hexgroebner-signature-native.tar.xz`](raw/hexgroebner-signature-native.tar.xz)
(sha256 `02761f5960821f0570fc843533ce3891d3fdab5a5b0b2b29ef4fca172a61bf78`).
Inputs are those of the
[first-slice measurements](hexgroebner-signature.md) (same sha256).

## Method

Slice 1 (A), this branch (B) and msolve (M) ran as adjacent arms on one leased
CPU (`scripts/bench/cpu_lease.py`, `taskset`), ten trials alternating the
orders `ABM` and `MBA`, so B is adjacent to both and each pair alternates its
order. Every sample is retained. Hex time is the driver's `candidateNanos`;
msolve time is its `overall(elapsed)`, printed to 0.01 s. Intervals are 95%
t-intervals of the mean log ratio over trials. Every Hex sample of a case
returned the same basis (sha256 compared per sample). The host was shared,
load average 66–68 during the run.

A first run with the same schedule did not capture msolve's log, which it
writes to stderr, so it has no msolve times; it is retained as `ab-run1.jsonl`.
Its B/A ratios agree with the second run: 0.573 [0.565, 0.582] on kat11,
0.533 [0.522, 0.543] on kat12, 0.629 [0.618, 0.640] on dense-quadratic10.

The measured driver predates the follow-up review fixes, which change only
argument validation: boxed budgets and ranks on 32-bit targets, the order of
identifier checks and a saturated member count. The final driver (sha256
`004da5a42fa4…`) against the measured one, six trials `AB`/`BA` on one leased
CPU: B/A 0.985 [0.955, 1.016] on kat11, 0.999 [0.983, 1.015] on
dense-quadratic10 and 0.999 [0.978, 1.020] on kat12 (`ab-final-check.jsonl`).

## Results

| case | slice 1 s (median) | this branch s (median) | msolve s (median) | this / slice 1 [95% CI] | this / msolve [95% CI] | slice 1 / msolve [95% CI] |
|---|---:|---:|---:|---:|---:|---:|
| kat11 | 0.917 | 0.538 | 0.19 | 0.591 [0.580, 0.603] | 2.90 [2.84, 2.96] | 4.90 [4.79, 5.02] |
| kat12 | 5.460 | 2.831 | 1.12 | 0.519 [0.509, 0.530] | 2.58 [2.51, 2.64] | 4.96 [4.85, 5.07] |
| dense-quadratic10 | 0.550 | 0.358 | 0.13 | 0.644 [0.637, 0.651] | 2.67 [2.62, 2.73] | 4.15 [4.06, 4.25] |

The signature counters (pairs, signatures, syzygies, rewritten and 1-singular
signatures, rows, zero reductions, elements) and the rounds, peak rows and
matrix entries are identical in both Hex arms. Matrix reductions and zero rows
fall where duplicate rows whose leading column already has a pivot are now
skipped instead of reduced:

| case | matrix reductions, slice 1 / this | matrix zero rows, slice 1 / this |
|---|---:|---:|
| kat11 | 518906 / 515016 | 248 / 228 |
| kat12 | 2028044 / 2019243 | 513 / 476 |
| dense-quadratic10 | 416586 / 416586 | 308 / 308 |

## Remaining cost

An `eu-stack` sample of kat12 on this branch (484 samples, three runs)
attributes 50% to ordered elimination. Within it, the band kernel's column
scan and the AVX-512 tail updates take about 17% each, and validating and
copying rows into the frame takes 7%. Pair installation and the syzygy
criterion fell from about 20% in slice 1 to 3%, and symbolic preprocessing
outside the row products takes 6%. Most of the rest is shared with plain F4
and outside this change: reducer row products (`ReducerCache.multiply`, 10%),
decoding the pivots (10%), the final interreduction (4%) and the driver's
JSON output (13%).

A candidate that skipped the modular reduction of zero band entries made no
difference, B/A 1.011 [0.985, 1.037] on kat11, 0.998 [0.989, 1.008] on
dense-quadratic10 and 0.998 [0.980, 1.016] on kat12 (six trials, retained as
`ab-skipzero.jsonl`), and was not kept.

## Corpus

`scripts/bench/groebner_signature_check.py` compared complete bases of both
routes on the 126 inputs of `f4-fixed-corpus-v2` plus the five inputs of the
first slice (131 runs), with a 600 s timeout per run and 32 parallel jobs
(correctness only, not timing):

- 106 inputs passed: equal bases, Singular agreeing where it ran, and the
  expected `ComputeError.route` rejection for characteristic 2 and lex.
- 5 inputs had equal bases but Singular timed out after 120 s
  (kat12-31, dense-quadratic12-15/31, eco14-15/31).
- 20 inputs were incomplete through timeouts and gave no mismatch:
  - 6 time out in both routes: eco15, kat15 and cyclic10 at both primes.
  - 2 time out only in plain F4: kat14 at both primes.
  - 12 time out only in the signature route: reimer7/8, KLYZ12/13/22 and
    cyclic9, the handover inputs of the first slice.

No input produced a mismatch. The incomplete inputs are those of the first
slice, except eco14, which timed out in both routes there and completes in both
here; the host's load differed between the runs, so this is not a timing
comparison.
