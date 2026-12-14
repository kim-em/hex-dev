# Cancelling real-algebraic sum

`r` is the real root of `X^5 - X - 1`. `cancel` computes
`(-1 + -r) + r^5`, whose exact value is `0`; `plain` computes `r^5 + -r = 1`.
The before source is `d4aeb8684`. The after source adds the `rootFree`
exclusion guard to `AlgebraicRoot.exactFactor?`.

Phase timings on the before source (one run each): the addition eliminant has
degree 25 and its square-free core degree 21. Eliminant construction,
square-free reduction, the operation ball, direct selected-root certification
and factorization each took under 1 ms. The core factors as
`[degree 20, X]` for `cancel` and `[X - 1, degree 20]` for `plain`.
`exact?` tried the factors in that order, and each attempt isolated every
complex root of its factor. For `cancel`, complete isolation of the degree-20
factor at separation depth 366 took about 46 s before `X` was reached. With
the guard, a T₀ test rejects the degree-20 factor without isolating it.

[results.json](results.json) holds every completed arm: four adjacent pairs
per case, alternating `AB`/`BA` (`A` = before), on one leased CPU pinned with
`taskset`. Preparation is excluded. The `cancel` and `plain` arms each time
one addition in a standalone driver, because the before arm exceeds the
benchmark's 60-second cap. The three benchmark cases record their four fixed
repeats. The host was shared, and 1-minute load averages of 80–210 are recorded
for each arm.

| Case | Before (ms, per pair) | After (ms, per pair) | Median ratio |
| --- | --- | --- | --- |
| `cancel` | 47342 / 47040 / 49679 / 47585 | 2.46 / 2.46 / 2.53 / 2.65 | about 19,000× |
| `plain` | 4.47 / 4.50 / 5.29 / 5.22 | 5.26 / 5.24 / 5.22 / 5.27 | inconclusive |
| `plain` (one unchanged rerun) | 4.93 / 5.60 / 5.60 / 5.94 | 5.54 / 4.90 / 4.74 / 5.73 | no difference |
| `runAdd8` (median of 4) | 249.7 / 251.6 / 252.4 / 252.6 | 254.8 / 247.9 / 246.5 / 246.9 | 1.02× |
| `runReducible8` (median of 4) | 302.8 / 354.9 / 367.3 / 335.4 | 289.2 / 300.4 / 334.8 / 323.4 | 1.07× |
| `runHardAdd` (median of 4) | 3525 / 3534 / 3539 / 3491 | 3476 / 3548 / 3467 / 3459 | 1.01× |

All result guards and hashes match. The `plain` timings take two values,
about 4.5–4.9 ms and 5.2–5.9 ms, in both arms. `runReducible8` enumerates the
roots of `(X²−2)(X²−3)(X²−5)(X²−7)`, so it also skips wrong-factor isolations;
the after arm was faster in all four pairs. The first `runHardAdd` collection
printed seconds-formatted repeats that the driver did not parse, so it was
rerun unchanged once with JSON export.
