# HexGroebner `Route.auto`: plain F4 before the first signature round

Source `3e22cb8b1` (`hexgroebner_compute`, binary sha256 `22612ded6afd…`)
against its base `6543ff280` (binary sha256 `c831b1be9a54…`). The raw samples,
the msolve dispatch survey, the generator of the out-of-corpus inputs and the
carried-basis experiment are in
[`raw/hexgroebner-signature-direct-3e22cb8b1.tar.xz`](raw/hexgroebner-signature-direct-3e22cb8b1.tar.xz)
(sha256 `b2d53e78bff388adb939f314313d8c35d92b6c334b38e0a55316febe25990a2b`).

## Method

`scripts/bench/groebner_ab.py`: adjacent AB/BA pairs on one automatically
leased CPU of the shared host, 8 pairs per input, every completed sample kept,
host 1-minute load 25 to 48. Ratios are geometric means of per-pair
`candidateNanos` ratios, family rows geometric means within a family, and the
last row weights families equally. Every pair returned identical bases.
Inputs below 1 ms whose pair range spanned more than a factor of 1.9 were rerun
once, unchanged; both runs are reported.

## `.auto` / plain F4

| family | before | after | handover after |
|---|---:|---:|---|
| minrank q6 | 1.070 | 1.066 | none |
| minrank q7 | 0.966 | 0.959 | none |
| noon | 0.690 | 0.679 | none |
| minrank q4 | 1.455 | 1.476 | none |
| dense-quadratic | 0.673 | 0.663 | none |
| kat | 0.647 | 0.643 | none |
| positive-dimensional (6, 8, 10) | 1.357 | 1.003 | `binomial`, round 0 |
| triangular (6, 8, 10) | 1.266 | 1.037; triangular6 rerun 0.997, family 1.005 | `binomial`, round 0 |
| cyclic7 | 1.072 | 1.071 | `divisible`, round 11 |
| reimer (6, 7) | 1.045 | 1.045 | `early` |
| eco11 | 1.004 | 1.007 | `early`, round 2 |
| KLYZ22 | 0.996 | 0.997 | `gap`, round 2 |
| **equal-family mean, primary** | **0.988** | **0.945** (0.943 with the rerun) | |
| dense-quadratic 8, 10 (held out) | 0.450 | 0.451 | none |
| positive-dimensional 7, 9, 11 (held out) | 1.494 | 0.998 | `binomial`, round 0 |
| sparse-structured 6, 8, 10 (held out) | 1.326 | 1.099; sparse-structured10 rerun 1.020, family 1.033 | `coprime`, round 0 |
| **equal-family mean, held out** | **0.961** | **0.791** (0.775 with the rerun) | |
| triangular8 lex | 0.992 | 0.994 | `context` |

`.auto` after / before, same session: primary equal-family mean 0.963
(positive-dimensional 0.770, triangular 0.819, every other family within
0.977 to 1.007); held out 0.815 (positive-dimensional 0.586 to 0.848,
sparse-structured 0.788 to 0.870, dense-quadratic within 2%).

## Hex `.auto` / default msolve

msolve 037477e3, `-g 2 -t 1 -l 2`, adjacent AB/BA process wall time, 6 pairs;
msolve's reduced basis equals Hex's on every sample. Primary equal-family mean
1.035 (base: 1.044). On millisecond inputs process time is dominated by startup,
about 8 ms for Hex and 20 ms for msolve.

| input | Hex/msolve |
|---|---:|
| minrank q6-15 / -31 | 0.880 / 0.955 |
| minrank q7-15 / -31 | 1.917 / 1.704 |
| noon5, 6, 7 (-15 / -31) | 0.534 / 0.657, 1.319 / 1.406, 2.998 / 3.040 |
| dense-quadratic8 | 1.143 |
| kat8 | 0.765 |
| cyclic7 | 1.944 |
| reimer6 | 1.365 |
| eco11 | 2.125 |
| KLYZ22 | 2.129 |
| minrank q4, positive-dimensional8, triangular8 | 0.430, 0.374, 0.404 |
| positive-dimensional9, sparse-structured8 (held out) | 0.369, 0.367 |

## msolve's dispatch

msolve runs signature F4 first on every input of this corpus over odd primes
and has no test before its first round. Its handovers (`-v 2`):
- `early round`: cyclic7, reimer 6 to 8, eco 11 and 14, triangular 8 and 10;
- `gap round`: KLYZ;
- `work`: cyclic9;
- `outgrown`: positive-dimensional 9 to 11;
- none: dense-quadratic, kat, minrank, noon, positive-dimensional 6 to 8,
  triangular6 and sparse-structured (the last with no round).

The `binomial` rule therefore agrees with msolve's outcome (plain F4 does the
work) on triangular 8 and 10 and positive-dimensional 9 to 11, and differs on
triangular6 and positive-dimensional 6 to 8, where msolve finishes in two or
three signature rounds. The `coprime` rule differs on sparse-structured, where
msolve's signature run has no round.

## Rules considered and rejected

- **Generator degree spread.** cyclic and reimer, the remaining primary losers
  besides minrank, are the only corpus families whose generators have
  different degrees. Out of the corpus, dense random systems with degrees
  2 to 6 in 5 variables and 2, 2, 3, 3, 4, 4 in 6 variables, dense or 15% dense,
  have `.auto`/plain 0.60 to 0.69 in single runs. A degree-spread rule would
  lose these, so the cyclic and reimer losses are not a feature of mixed
  degrees.
- **Overdetermined systems.** Dense cubics with 7 generators in 4 variables and
  9 in 5 lose under `.auto` (1.39 and 1.07, single runs), like minrank q4 and
  q6, but minrank q7 (21 generators in 6 variables) wins, and msolve keeps
  minrank in signature mode. No feature of the input separates q6 from q7
  other than size.
- **Earlier gate tests on cyclic and reimer.** Their per-degree-class counters
  (zero reductions and divisible new elements, per class and cumulative) match
  noon's in the first five classes. cyclic7 first differs at the class that
  fires `divisible`. Hex hands over cyclic7 two signature rounds before msolve
  and reimer in the same degree as msolve. The residual 4 to 7% is the
  signature phase itself: on cyclic7 it costs 10 ms, and plain F4 from the
  reduced input then takes the 118 ms it takes alone.
- **Carrying the labelled elements into plain F4.** See
  `HexGroebner/README.md`: plain F4 still runs all of its rounds, because its
  pair coverage does not use signatures.

## Correctness

`groebner_signature_check.py --route-under-test auto` with the measured binary
gives plain F4's complete reduced basis on every corpus input (primary, held
out, lex, all three primes) and the eight generated inputs that finish within
120 s: 123 of 134. The other 11 (cyclic10, eco14, eco15, kat14, kat15) time out
on both routes. `scripts/ci/check_groebner_handover.py` still finds `work` on
kat16 and kat17 at both primes.
