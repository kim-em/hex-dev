# HexGroebner signature F4 handover and `Route.auto`

Source `7114d911b622` (`hexgroebner_compute`, binary sha256 `06d6e61829f6…`),
all ceilings at `2^50`, one thread. Raw samples, inputs, scripts and the
superseded runs are in
[`raw/hexgroebner-signature-handover-7114d911b622.tar.xz`](raw/hexgroebner-signature-handover-7114d911b622.tar.xz)
(sha256 `2c2beeb0c431f8b6bcbed5e19bdcaa2bb3a18663acf0b2f9d1c63e183f1019c0`).

## Method

Development cases: plain F4 (`f4`), `auto` and signature-only (`signature`)
ran from one binary as adjacent arms on one leased CPU
(`scripts/bench/cpu_lease.py`, `taskset`). There were six trials, alternating
`f4,auto,signature` and `signature,auto,f4`; reimer7 and KLYZ22 ran only
`f4,auto`, since signature-only does not finish. Default msolve
(`-v 2 -g 2 -t 1`, 037477e3) ran after each trial on the same CPU. Hex time is
`candidateNanos`; msolve time is its `overall(elapsed)` (0.01 s resolution).
Intervals are 95% t-intervals of the mean log ratio over trials. Every sample
of every Hex arm returned the same basis (sha256 per sample).

Corpus: every degree reverse lexicographic input of `f4-fixed-corpus-v2` over
odd primes ran serially on a second leased CPU. Each input ran once per arm,
with the arm order rotating per input, a 120 s timeout, and the basis compared
across completed arms. Both measurements ran at the same time on distinct
leased CPUs.

All superseded samples are retained:
- the pre-rebase binary;
- the first gate, which compared work with the largest earlier class;
- a binary later changed in round accounting.

## Development cases

| case | plain s | auto s | signature s | msolve s | handover (round) | auto / plain [95% CI] | auto / signature [95% CI] | auto / msolve [95% CI] |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| kat11 | 1.400 | 0.852 | 0.853 | 0.170 | none | 0.608 [0.607, 0.609] | 0.998 [0.990, 1.007] | 5.0 [5.0, 5.0] |
| kat12 | 8.597 | 4.700 | 4.706 | 0.950 | none | 0.547 [0.542, 0.551] | 0.998 [0.989, 1.007] | 4.9 [4.9, 5.0] |
| dense-quadratic10 | 0.849 | 0.518 | 0.521 | 0.130 | none | 0.610 [0.607, 0.613] | 0.992 [0.980, 1.004] | 4.0 [4.0, 4.0] |
| cyclic7 | 0.132 | 0.201 | 0.737 | 0.050 | early (15) | 1.522 [1.516, 1.527] | 0.273 [0.272, 0.274] | 4.0 [4.0, 4.0] |
| eco11 | 0.472 | 0.472 | 1.477 | 0.200 | early (2) | 0.999 [0.995, 1.004] | 0.319 [0.318, 0.321] | 2.4 [2.3, 2.4] |
| reimer7 | 0.793 | 0.819 | – | 0.560 | early (11) | 1.031 [1.025, 1.037] | – | 1.5 [1.4, 1.5] |
| KLYZ22 | 1.075 | 1.071 | – | 0.480 | gap (2) | 0.996 [0.991, 1.001] | – | 2.2 [2.2, 2.2] |

msolve makes the same decision on every case:
- it stays in signature mode on kat11, kat12 and dense-quadratic10;
- it hands over in an early round on cyclic7, eco11 and reimer7;
- it hands over in a gap round on KLYZ22;
- it hands over on work on cyclic9 (corpus).

Plain F4 on this base already includes grouped known-pivot reduction (#11087),
so the slice-1 ratios against plain F4 no longer apply.

## Corpus

No input returned different bases between completed arms.

| family | inputs | plain total s | auto total s | signature total s | worst auto / min(plain, signature) | auto handovers |
|---|---:|---:|---:|---:|---|---|
| KLYZ | 6 | 100.2 | 100.6 | 6 timeouts | 1.02 (KLYZ12-31) | gap 6 |
| cyclic | 6 | 149.9 (+2 timeouts) | 155.7 (+2 timeouts) | 1.5 (+4 timeouts) | 1.52 (cyclic7-31) | early 2, work 2, timeout 2 |
| dense-quadratic | 12 | 68.7 | 29.6 | 29.1 | 1.05 | none 12 |
| eco | 6 | 0.93 (+4 timeouts) | 0.94 (+4 timeouts) | 2.9 (+4 timeouts) | 1.01 | early 2, timeout 4 |
| kat | 6 | 0.034 (+4 timeouts) | 0.030 (+4 timeouts) | (+4 timeouts) | 1.01 | none 2, timeout 4 |
| minrank | 6 | 0.208 | 0.273 | 0.27 | 1.66 | none 6 |
| noon | 6 | 0.649 | 1.897 | 1.9 | 3.07 (noon7-15) | none 6 |
| positive-dimensional | 12 | 0.006 | 0.011 | 0.01 | 2.04 | none 6, outgrown 6 |
| reimer | 6 | 50.4 | 50.3 | 6.0 (+4 timeouts) | 1.09 | early 6 |
| sparse-structured | 6 | 0.001 | 0.002 | 0.002 | 1.61 | none 6 |
| triangular | 6 | 0.009 | 0.012 | 0.012 | 1.48 | early 4, none 2 |

Families where `auto` is now within a few percent of the faster route:
- **Signature-only timeouts cleared.** These were reimer7/8, KLYZ12/13/22 and
  cyclic9; `auto` now tracks plain F4 on all of them. The signature-only route
  still times out on them.
- **Signature wins kept.** `auto` keeps the signature route's advantage on kat
  and dense-quadratic.

Families where `auto` is still slower:
- **cyclic7.** `auto` hands over at round 15, the round msolve also hands over
  in (its degree 11). The cost is the 70 ms of signature work before handover.
- **cyclic9.** Hands over on work at round 17 and loses about 3 s of 76 s.
- **noon and minrank.** msolve stays in signature mode and is faster than plain
  Hex. Hex's signature phase is slower there than plain F4: on noon7 it does
  7× fewer reductions than plain F4 but takes 2.9× longer. The time is spent
  outside elimination, in pair installation and lookups.
- **positive-dimensional, sparse-structured and triangular.** These differ by
  milliseconds.

The remaining gaps are the constant factor of the signature phase, not handover
decisions.
