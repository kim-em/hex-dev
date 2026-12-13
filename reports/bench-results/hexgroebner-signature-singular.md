# HexGroebner signature F4: 1-singular signatures consumed before preprocessing

Source `32158637b` (`hexgroebner_compute`, binary sha256 `697db25d3fb0…`)
against main `8b843214b` (`0373e55e9fa7…`). Comparator: msolve `037477e3`
(`-g 2 -t 1 -v 2`, default signature F4). The raw samples, sweeps, traces,
msolve logs and scripts are in
[`raw/hexgroebner-signature-singular-32158637b.tar.xz`](raw/hexgroebner-signature-singular-32158637b.tar.xz)
(sha256 `c88d95db88b462144a2195eff612e5e7ba4c52ffc6546c2405fd2be3aebe17d8`).

## What msolve does

`sg_round` (`src/neogb/sigf4.c`) builds the rows of the selected signatures in
increasing signature order. For each one it takes the rewriter `g` and the
leading monomial `L` of the multiple, then looks up the first element in
reducer order, which is the divisor of `L` of least ratio, among the elements
at the start of the round. When that divisor's ratio is at least `g`'s
(`sg_cmp_ratio`, index breaking ties), the signature is consumed: no row, and
the `nearly` counter is incremented. This applies to every selected signature,
not only to those above the last retained row, and nothing is deferred. The
bound on reducer signatures is the largest retained row. A round with no rows
returns before elimination and before its multiply-adds replace `psubs`.

Hex now does exactly this (`Signature.prepare`). The test is the one the cover
argument of SPEC step 3 justifies, so the SPEC text needs no change.

## Rows per round

Signature route, p = 2^31 − 1. Columns are rows, then new elements / zero
reductions. Rounds without a matrix are omitted, as msolve prints none.

noon7: main 23548 rows, this change 19099, msolve 19099.

| # | deg | msolve | main | this change |
|---:|---:|---:|---:|---:|
| 1 | 4 | 37, 16/0 | 37, 16/0 | 37, 16/0 |
| 2 | 5 | 94, 17/0 | 94, 17/0 | 94, 17/0 |
| 3 | 6 | 129, 18/0 | 206, 18/0 | 129, 18/0 |
| 4 | 7 | 440, 35/21 | 496, 35/21 | 440, 35/21 |
| 5 | 8 | 756, 59/20 | 824, 59/20 | 756, 59/20 |
| 6 | 9 | 1186, 94/26 | 1187, 94/26 | 1186, 94/26 |
| 7 | 10 | 1448, 108/30 | 1463, 108/30 | 1448, 108/30 |
| 8 | 11 | 1917, 88/24 | 1918, 88/24 | 1917, 88/24 |
| 9 | 12 | 2279, 53/4 | 2291, 53/4 | 2279, 53/4 |
| 10 | 13 | 4020, 26/4 | 4021, 26/4 | 4020, 26/4 |
| 11 | 14 | 5543, 11/5 | 5554, 11/5 | 5543, 11/5 |
| 12 | 15 | 1250, 1/0 | 5457, 1/0 | 1250, 1/0 |

kat12: main 50788 rows, this change 50877, msolve 50877. msolve has two
degree-3 rounds, 194 rows (17/0) and 103 rows (4/0). Main kept 1-singular rows
in the first one, which gave 204 rows and 21 new elements. Its later rounds
are then shifted by one degree class against msolve's. With this change all
12 rounds equal msolve's.

kat14: with the default batch cap of 1024 distinct signatures, degrees 7 and
above take several rounds in both arms. Without a cap, this change builds
msolve's 14 matrices exactly (343997 rows). Main builds 343894 rows in 13
matrices, again merging the two degree-3 rounds.

minrank q4: main 149 rows, this change 147, msolve 147. minrank q6 has no
1-singular rows. All three build the same 915 rows in 5 matrices.

`rows-*.md` in the archive has every table.

## Handover

The handover reason and round are unchanged on every odd-prime corpus input
(`handover-table.md`). Hex numbers every round, including rounds without a
matrix. msolve's round is the count of its printed matrices.

| input | main and this change | msolve |
|---|---|---|
| KLYZ12/13/22 | `gap` @ 2 | `gap` @ 2 |
| cyclic7 | `divisible` @ 11 | `early` @ 10 |
| cyclic9 | `divisible` @ 15 | `work` @ 12 |
| cyclic10 | timeout | `work` @ 12 |
| eco11, eco14, eco15 | `early` @ 2 | `early` @ 2 |
| kat8, kat14 | none | none |
| kat15 | none in 40 rounds | timeout |
| dense-quadratic, minrank, noon, sparse-structured, positive-dimensional 6/7/8 | none | none |
| positive-dimensional 9/10/11 | `outgrown` @ 2 | `outgrown` @ 2 |
| reimer6 | `early` @ 9 | `early` @ 6 |
| reimer7 | `early` @ 11 | `early` @ 7 |
| reimer8 | `divisible` @ 11 | `early` @ 8 |
| triangular8, triangular10 | `early` @ 1 | `early` @ 1 |
| triangular6 | none | none |

Each row holds at both odd primes. `scripts/ci/check_groebner_handover.py`
passes: kat16 and kat17 at both primes hand over on `work` at round 6, and
msolve hands over on `work` at its fifth matrix, in degree 5.

## Equivalence

`scripts/bench/groebner_signature_check.py`, 126 inputs, 300 s per route:
- `auto`: 117 identical bases, 0 mismatches. 9 inputs are incomplete, all
  because plain F4 timed out: cyclic10 (three primes), eco15, kat15 (two
  primes each), and kat14 (two primes), whose `auto` run completed.
- `signature`: 110 ok, including the lexicographic and characteristic-two
  rejections, and 0 mismatches. 16 inputs are incomplete, all timeouts.

## Timing

Adjacent AB/BA pairs on one automatically leased CPU, `auto` route,
`candidateNanos`, every completed sample kept. The host was shared
throughout. Intervals are 95% t-intervals of the mean log ratio. Every pair
returned identical bases.

| input | pairs | main s | this change s | change / main [95% CI] |
|---|---:|---:|---:|---|
| noon5-31 | 6 | 0.0066 | 0.0061 | 0.912 [0.878, 0.948] |
| noon6-31 | 6 | 0.0282 | 0.0251 | 0.891 [0.883, 0.899] |
| noon7-31 | 6 | 0.1400 | 0.1225 | 0.877 [0.869, 0.885] |
| kat8-31 | 6 | 0.0083 | 0.0084 | 1.005 [0.988, 1.021] |
| kat12-31 | 6 | 1.5496 | 1.5270 | 0.987 [0.982, 0.992] |
| kat14-31 | 2 | 61.47 | 61.08 | 0.994 [0.877, 1.126] |
| minrank q4-31 | 6 | 0.0012 | 0.0011 | 0.976 [0.950, 1.003] |
| minrank q6-31 | 6 | 0.0118 | 0.0116 | 0.984 [0.973, 0.995] |
| minrank q7-31 | 6 | 0.0605 | 0.0595 | 0.984 [0.980, 0.988] |
| cyclic7-31 | 6 | 0.1366 | 0.1356 | 0.993 [0.990, 0.996] |
| cyclic9-31 | 2 | 67.04 | 66.52 | 0.992 [0.923, 1.067] |

`auto` against plain F4, the same arrangement:

| input | main auto / plain | this change auto / plain |
|---|---|---|
| noon5-31 | 0.734 [0.698, 0.773] | 0.695 [0.672, 0.719] |
| noon6-31 | 0.644 [0.640, 0.648] | 0.580 [0.575, 0.586] |
| noon7-31 | 0.615 [0.581, 0.651] | 0.533 [0.531, 0.534] |
| minrank q6-31 | | 0.952 [0.942, 0.961] |
| minrank q7-31 | | 0.800 [0.791, 0.808] |

kat14-31 completes under `auto` in about 61 s on main and with this change.
Both stay in signature mode, as msolve does.
