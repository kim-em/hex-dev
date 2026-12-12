# HexGroebner grouped elimination with 32 Montgomery lanes

The #11210 driver (sha256 `8fb5ca4e7833…`) against this branch's driver
(sha256 `aa2df8adcb1d…`, built before the last commit, which changes only a
comment) and default msolve (`-v 2 -g 2 -t 1`, binary sha256 `b3dad681dbb0…`,
`libneogb` sha256 `5c369bbbd498…`, upstream commit `037477e3`, GCC 15.3,
`-march=znver4`). Plain F4, all Hex ceilings at `2^50`, degree reverse
lexicographic order, one thread. Raw samples, frame traces, the msolve counter
patch, the tracing patch, the measurement scripts and the microbenchmark are in
[`raw/hexgroebner-montgomery-lanes.tar.xz`](raw/hexgroebner-montgomery-lanes.tar.xz)
(sha256 `cc1b0f1e7ad9f6a6132724137b651f5c4a6e5687eaeab0c4a5c1f574a2a50faa`).

## Round-by-round comparison on eco14

Both engines were instrumented to count, per matrix, the known-pivot
applications of the grouped (interleaved multi-row) phase and the entries they
update, and the single-row reductions. Hex's frames come from a tracing build
of the same sources; msolve's from its `-v 2` rounds plus counters in
`neogb/la_ff_common.c`. The largest rounds over GF(32003):

| msolve round | rows × cols | targets | new / zero | grouped entries (32 lanes) | single-row entries | LA s |
|---|---|---:|---|---:|---:|---:|
| deg 8 | 67995 × 64952 | 7622 | 472 / 7150 | 1760M | 10909M | 11.9 |
| deg 9 | 120234 × 119076 | 5643 | 266 / 5377 | 3753M | 0 | 9.2 |
| deg 9 (7 more rounds) | 107330–108952 × 111414–112552 | 2319 | 249 / 2070 | 1663M | 281M | 4.6 |
| deg 10 | 187391 × 189738 | 1749 | 0 / 1749 | 1490M | 0 | 3.6 |

Hex selects at most 1024 pairs per round, so the same degrees arrive as
several frames of about the same shape: degree 8 as eight frames of
49000–64000 columns, degree 9 as eight frames of 111000–121000 columns
(0.23–0.26% dense) and degree 10 as two frames of 192825 and 201532 columns.
Each frame rebuilds roughly the full reducer set, as msolve's rounds within
a degree also do.

| whole run | matrices | zero reductions | grouped lane-entries | grouped vector entries | single-row entries | elimination s |
|---|---:|---:|---:|---:|---:|---:|
| msolve GF(32003) | 26 | 29101 | — | 9394M × 32 lanes | 16354M | 34.4 |
| Hex GF(32003), before | 70 | 28976 | 300571M | 20985M × 16 lanes | 1842M | 72.3 |
| Hex GF(32003), after | 70 | 28976 | 300571M | 10849M × 32 lanes | 1842M | 37.4 |
| msolve GF(2^31−1) | 26 | 29101 | — | 18022M × 16 lanes | 16355M | 61.0 |
| Hex GF(2^31−1), before | 70 | 28976 | 300547M | 20985M × 16 lanes | 1834M | 74.4 |
| Hex GF(2^31−1), after | 70 | 28976 | 300547M | 20985M × 16 lanes | 1834M | 67.4 |

The matrices are the same. The shapes, densities and zero reductions agree
(28976 against 29101), and Hex's grouped work in lane units is within 16% of
msolve's. msolve also spends work in single-row reductions of its sparse
degree-8 targets. The difference was the grouped kernel:

- Over GF(32003), msolve runs 32 UInt16 lanes per 512-bit vector with
  Montgomery arithmetic (`LA_ACC_MONT`). Hex ran 16 UInt32 Shoup lanes, so it
  needed twice the vector operations.
- Each Hex vector entry cost about 3.1–3.4 ns, against msolve's 2.4–2.7 ns.
  The pivot descriptor and job pointers were reloaded after every byte store
  to the touched map, because a `uint8_t` store may alias them. In a standalone
  benchmark of the same access pattern (`micro/group.c`, 117000 columns),
  hoisting them into `restrict` locals took 4.2 ns to 3.55 ns per entry.
  Prefetching the accumulator lines did not help, and the tracked touched-map
  store costs nothing once the loads are hoisted.

A larger batch is not the fix. With `--batch-size 4096`, Hex builds
msolve's round shapes (27 rounds), but its degree-9 frame of 4096 targets
exceeds the `2^36` charged-work cap after 19.7 s. It then finishes in the
reference continuation, so the run takes 273 s.

## Change

For primes below `2^16`, a grouped job now has 32 targets sharing UInt16
lanes. Montgomery's method with `R = 2^16` does the arithmetic:
`pi = p^-1 mod R` by Newton iteration, each lane's multiplier is
`a·R mod p` (the Montgomery product of `a` and `R^2 mod p`), and borrows
are corrected modulo `2^16`. There are AVX-512BW, AVX2 and scalar kernels. Other
primes keep 16 UInt32 Shoup lanes. Every kernel takes its pivot columns,
coefficients and size, and the accumulator and touched map, as `restrict` locals.
A column's lanes still fill 64 bytes, so the payload reservation is unchanged.
The lane count changes only how targets are batched, not any result, decline
or counter. This is exercised by the existing grouped-against-sequential
selftest, now with whole empty 32-target jobs. No Lean code changes.

## Results

Adjacent arms `A` (#11210), `B` (this branch) and `M` (msolve) on one
leased CPU, trials alternating `ABM` and `MBA`, every sample retained. Times
are `basisNanos` and msolve's `overall(elapsed)`. Intervals are 95%
t-intervals of the mean log ratio. Every Hex sample of a case returned the same
basis, and both arms returned the same counters.

| case | n | #11210 s | this s | msolve s | this / #11210 | this / msolve | #11210 / msolve |
|---|---:|---:|---:|---:|---:|---:|---:|
| eco14 GF(32003) | 4 | 98.22 | 66.56 | 37.22 | 0.666 [0.608, 0.729] | 1.64 [1.32, 2.04] | 2.47 |
| eco14 GF(2^31−1) | 4 | 96.57 | 91.96 | 62.25 | 1.013 [0.820, 1.252] | 1.39 [1.13, 1.71] | 1.37 |
| eco14 GF(2^31−1), rerun | 4 | 98.71 | 92.74 | 63.73 | 0.946 [0.924, 0.969] | 1.46 [1.44, 1.48] | 1.54 |

Host load disturbed one trial of the first eco14 run in all three arms (msolve
took 64.2 s and 119.1 s instead of about 37 s and 62 s), so that run was
inconclusive over GF(2^31−1). The one unchanged rerun is shown.

Family-balanced subset: ten families, each over GF(32003) and GF(2^31−1),
ten trials.

| case | #11210 s | this s | msolve s | this / #11210 |
|---|---:|---:|---:|---:|
| KLYZ13-15 | 20.141 | 15.744 | 11.53 | 0.830 [0.754, 0.914] |
| KLYZ13-31 | 19.923 | 19.142 | 18.11 | 0.954 [0.878, 1.037] |
| cyclic7-15 | 0.126 | 0.121 | 0.05 | 0.917 [0.848, 0.991] |
| cyclic7-31 | 0.126 | 0.127 | 0.05 | 1.018 [0.984, 1.053] |
| dense-quadratic10-15 | 0.811 | 0.604 | 0.12 | 0.769 [0.715, 0.827] |
| dense-quadratic10-31 | 0.766 | 0.735 | 0.13 | 0.985 [0.859, 1.130] |
| eco11-15 | 0.438 | 0.401 | 0.16 | 1.009 [0.828, 1.230] |
| eco11-31 | 0.439 | 0.437 | 0.20 | 1.070 [0.921, 1.243] |
| kat11-15 | 1.305 | 1.054 | 0.16 | 0.774 [0.726, 0.824] |
| kat11-31 | 1.304 | 1.273 | 0.17 | 0.983 [0.962, 1.006] |
| kat12-15 | 8.200 | 5.943 | 0.88 | 0.705 [0.669, 0.743] |
| kat12-31 | 8.215 | 7.951 | 0.96 | 1.012 [0.914, 1.121] |
| minrank q7-15 | 0.076 | 0.066 | 0.03 | 0.921 [0.789, 1.074] |
| minrank q7-31 | 0.072 | 0.071 | 0.03 | 0.920 [0.787, 1.074] |
| noon7-15 | 0.250 | 0.250 | 0.03 | 1.005 [0.998, 1.012] |
| noon7-31 | 0.248 | 0.247 | 0.03 | 1.095 [0.907, 1.322] |
| reimer7-15 | 0.777 | 0.719 | 0.51 | 0.884 [0.787, 0.992] |
| reimer7-31 | 0.762 | 0.752 | 0.56 | 0.983 [0.957, 1.010] |
| positive-dimensional10-15 | 0.0008 | 0.0008 | <0.01 | 0.870 [0.838, 0.902] |
| positive-dimensional10-31 | 0.0008 | 0.0010 | <0.01 | 0.906 [0.850, 0.965] |
| triangular10-15 | 0.0025 | 0.0025 | <0.01 | 0.963 [0.955, 0.972] |
| triangular10-31 | 0.0025 | 0.0026 | <0.01 | 1.086 [0.802, 1.471] |

The family-balanced geometric mean of this / #11210 is 0.886 over GF(32003),
0.999 over GF(2^31−1) and 0.941 overall. No interval lies above 1. The kat11
and kat12 GF(32003) inputs lift the GF(2^31−1) copies' coefficients.

## Remaining gap on eco14

Over GF(32003), Hex's elimination now takes 37.4 s, against msolve's 34.4 s
of linear algebra. Over GF(2^31−1), it takes 67.4 s against 61.0 s, with the
same kernel and 16% more grouped entries. Most of the remaining gap is now
outside elimination: about 28 s of Hex's basis time, against about 6 s of
msolve's select, symbolic preprocessing and update. In the profile before
this change, the largest Hex item outside elimination is `products_hits`
(multiplied-row monomial products, 11.7% of cycles).
