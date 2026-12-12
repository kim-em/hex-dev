# HexGroebner signature-based F4, elimination and shared costs

The final slice 3 driver (sha256 `004da5a42fa4…`) against this branch (driver
sha256 `965636e4c73e…`) and default msolve 0.11.0 (`-v 2 -g 2 -t 1`, binary
sha256 `b7805574861c…`). All Hex ceilings at `2^50`, prime `2^31 - 1`, degree
reverse lexicographic order, route `signature` in both Hex arms. Raw samples,
the measurement scripts, profiles and the corpus check are in
[`raw/hexgroebner-signature-elimination.tar.xz`](raw/hexgroebner-signature-elimination.tar.xz)
(sha256 `16ecd95ecd678da349ffa2b5ef3eeacf45dc1f3bd28b1eeb426c6ff3191aefec`).
Inputs are those of the [first-slice measurements](hexgroebner-signature.md).

## Method

Slice 3 (A), this branch (B) and msolve (M) ran as adjacent arms on one leased
CPU (`scripts/bench/cpu_lease.py`, `taskset`), ten trials alternating the
orders `ABM` and `MBA`. Every sample is retained. Intervals are 95%
t-intervals of the mean log ratio over trials. Every Hex sample of a case
returned the same basis (sha256 compared per sample). The host was shared,
load average 15–22 during the run.

Hex time is the driver's `candidateNanos`. It covers `resumeBasis`, which ends
at the internal reduced basis, and then `decodeCandidate`, the conversion to
interchange polynomials; JSON parsing and output lie outside it. With
`--basis-nanos` the driver also reports `basisNanos`, the first part alone.
msolve time is its `overall(elapsed)`, printed to 0.01 s. It also excludes
msolve's output, which it reports separately (0.10 s on kat12).

A first run with the same schedule used msolve's `.libs` binary, which could
not load its shared library, so it has no msolve times; it is retained as
`abm-run1.jsonl`. Its B/A ratios agree with the final run: 0.682 [0.677, 0.686]
on kat11, 0.610 [0.606, 0.615] on kat12, 0.626 [0.621, 0.631] on
dense-quadratic10.

## Results

| case | slice 3 s | this branch s | this branch, basis s | msolve s | this / slice 3 | this / msolve | this / msolve, basis | slice 3 / msolve |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| kat11 | 0.494 | 0.340 | 0.328 | 0.17 | 0.692 [0.686, 0.698] | 1.96 [1.92, 1.99] | 1.89 [1.86, 1.92] | 2.83 [2.78, 2.88] |
| kat12 | 2.543 | 1.558 | 1.516 | 0.97 | 0.612 [0.602, 0.621] | 1.61 [1.59, 1.63] | 1.56 [1.54, 1.58] | 2.63 [2.59, 2.67] |
| dense-quadratic10 | 0.324 | 0.205 | 0.194 | 0.13 | 0.631 [0.627, 0.635] | 1.57 [1.56, 1.58] | 1.48 [1.47, 1.49] | 2.49 [2.47, 2.51] |

Medians in seconds. The goal of at most 1× msolve is not reached.

## Changes

Each change was measured against the one before it, six trials `AB`/`BA` on
one leased CPU. The table gives B/A of the basis time and its 95% interval;
memoized decoding is given in candidate time, since it lies outside the basis
time.

| change | kat11 | dense-quadratic10 | kat12 |
|---|---:|---:|---:|
| per-call budget `2^27` → `2^29` | 0.989 [0.965, 1.014] | 0.996 [0.982, 1.011] | 0.945 [0.920, 0.971] |
| width-specialized canonical-row check | 0.970 [0.962, 0.977] | 0.944 [0.883, 1.009] | 0.968 [0.938, 0.998] |
| little-endian 32-bit rows read in place | 0.930 [0.909, 0.952] | 0.902 [0.896, 0.908] | 0.926 [0.916, 0.936] |
| contiguous dense row for one-row bands | 0.964 [0.947, 0.981] | 0.980 [0.974, 0.987] | 0.924 [0.909, 0.939] |
| band accumulator aligned to cache lines | 0.982 [0.970, 0.993] | 1.004 [0.998, 1.010] | 0.974 [0.956, 0.993] |
| installed rows returned as their input | 0.957 [0.948, 0.966] | 0.953 [0.950, 0.956] | 0.949 [0.937, 0.960] |
| relations folded with one division | 0.993 [0.979, 1.007] | 0.988 [0.982, 0.993] | 0.993 [0.965, 1.021] |
| interreduced tails appended as bytes (rerun) | 0.948 [0.919, 0.978] | 0.944 [0.924, 0.965] | 0.976 [0.952, 1.000] |
| decoded exponent arrays shared per monomial, candidate time | 0.798 [0.767, 0.827] | 0.753 [0.738, 0.765] | 0.812 [0.804, 0.820] |

All arms of every run returned the same basis per case. The first run of the
interreduction change was inconclusive on kat12, 1.001 [0.974, 1.029]
(`ab-reasm.jsonl`); the table gives its one unchanged rerun. Bypassing
`ReducerCache` in the signature route was slower, 1.080, 1.064 and 1.106
(`ab-nocache.jsonl`), and was not kept: validating a cached product costs
less than recomputing it.

The width-4 rows are read through a `may_alias` word type. An installed row's
output reuses its input column bytes, and its input value bytes when it is
monic. A one-row band is reduced in a contiguous `u64` row, as msolve's
single-row path is. Its results and counters are those of the interleaved band
of one row; the C self-test compares the two.

## Elimination against msolve

The matrices are those of msolve: on kat12 both have 476 zero reductions and a
largest matrix of 11161 rows. A copy of msolve built to print its per-round
multiply-add count `nsubs` gives 1.74·10⁹ on kat12, 2.28·10⁸ on kat11 and
2.73·10⁸ on dense-quadratic10. On kat12 this branch applies 1.63·10⁹: 1.51·10⁸
in single-row updates, and 2.98·10⁸ pivot rows applied to 4.95 band rows on
average.

An `eu-stack` sample of msolve on kat12 (560 samples) attributes 35% to its
band updates (`sg_band_sub`), 20% to the rest of its round, mostly the column
scans, 28% to products in symbolic preprocessing and 9% to output. Its
elimination thus takes about 0.58 s. Temporary timers in this branch's step
gave 0.63 s for the band and single-row kernels (0.47 s and 0.155 s), plus
0.10 s for returning pivots. That was before installed rows were returned as
their input. The kernels are within about 10% of msolve's.

## Remaining cost

An `eu-stack` sample of kat12 within `resumeBasis` (409 samples, five runs,
before the last three changes) attributes 38% to the native step and its
AVX-512 updates. It attributes 10% to monomial products in symbolic
preprocessing and 6% to validating cached reducer products. The rest is spread
over the Lean side of the round in parts of 1–3% each: row translation,
syzygy and reducer lookups, signature comparisons, interning, final
interreduction. Together these cost about as much as msolve's whole run.
The base-divisor criteria, a native rewriter and native row sorting were not
added. The rewriter and the row sort each take under 3% of this profile.

## Corpus

`scripts/bench/groebner_signature_check.py` compared complete bases of both
routes on the 126 inputs of `f4-fixed-corpus-v2` plus the five inputs of the
first slice (131 runs). It used a 300 s timeout per run and 6 parallel jobs
(correctness only, not timing):

- 106 inputs passed: equal bases, Singular agreeing where it ran, and the
  expected `ComputeError.route` rejection for characteristic 2 and lex.
- 3 inputs had equal bases but Singular timed out after 120 s
  (kat12-31, dense-quadratic12-15/31).
- 22 inputs were incomplete through timeouts and gave no mismatch:
  - 8 time out in both routes: eco14, eco15, kat15 and cyclic10 at both primes.
  - 2 time out only in plain F4: kat14 at both primes.
  - 12 time out only in the signature route: reimer7/8, KLYZ12/13/22 and
    cyclic9, the handover inputs of the first slice.

No input produced a mismatch. Unlike the slice 3 check, eco14 timed out in
both routes. That check used a 600 s timeout, so this is not a regression
signal.
