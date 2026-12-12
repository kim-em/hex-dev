# HexMvHensel and HexMvFactor Performance Report

Observed at commit `52b4c6525` (the bench sources; the `-dirty` marker in the
records comes from uncommitted conformance files only) on the shared host, an
AMD EPYC 9R14, with every run pinned by `taskset` to the CPU that
`scripts/bench/idle_core.py` selected (CPU 4; load average 46–73 during the
run, recorded in `host.txt`). Records are in
`reports/bench-results/hex-mv-factor-52b4c6525/`:

```
H=.lake/build/bin/hexmvhensel_bench; F=.lake/build/bin/hexmvfactor_bench
export HEX_FLINT_BENCH_PYTHON=<venv with python-flint 0.9.0>
taskset -c $CPU $H run <every target> --export-file hensel.json
taskset -c $CPU $F run <every target> --export-file factor.json
taskset -c $CPU $F compare Hex.MvFactorBench.runDense<rung> \
  Hex.MvFactorBench.runFlintDense<rung> --export-file compare-dense<rung>.json
```

Times are medians per call. Every completed run matched its expected hash.

## hex-mv-hensel

Inputs are built at the prime 101 with images coprime mod 101. Each timed call
runs `lift` to the coefficient bound and hashes the lifted factors.

**Parametric registrations.**

| target | model | schedule | medians | verdict |
|---|---|---|---|---|
| `runMainDegree` | `d₁²` (derived: a fixed number of univariate solves of degree `d₁`, word-sized coefficients) | `d₁` = 5, 10, 20, 40, 80 at `v = 3` | 0.44, 1.14, 3.28, 11.8, 45.3 ms | inconclusive, β = −0.22 |
| `runCoefficientSize` | `(l+1)²` (cited upper bound from the SPEC) | `k` = 7 … 255 | 2.40, 3.26, 4.50, 6.65, 10.5, 18.3 ms | inconclusive, β = −1.35 |

The main-degree ratio falls from 17 700 to 7 085 and flattens: the local
exponent between 40 and 80 is 1.94. That fits lower-order per-cell costs that
fade as `d₁` grows into the declared `d₁²` term. Coefficient size grows much
more slowly than `l²` (0.8 power over the last doubling), so it satisfies the
SPEC's "grow with `l²` and not faster" bound.

**Representative observations** (fixed registrations; no model claimed):

| family | rungs | medians |
|---|---|---|
| factor count | `r` = 2, 4, 6, 8 | 0.119, 0.686, 2.61, 7.55 ms |
| variable count | `v` = 2 … 6 | 0.062, 0.198, 0.719, 2.75, 11.3 ms |
| nonconstant leading coefficient | `e` = 2, 6 | 0.882, 13.6 ms |
| sparse target | `k` = 4, 8 | 1.71, 12.1 ms |

Each extra variable costs about 3.2–4.1×, which is consistent with the
`∏(d_j + 1)` recursion at degree about 2 in each variable.

## hex-mv-factor

**Dense EEZ against FLINT** (`fmpz_mpoly_factor` through the persistent
python-flint driver; the protocol overhead is 18.7 µs per call). Rungs are
written as variables, factors and per-factor degree. The table is measured at
commit `3c2306ee2` together with #11126, on the shared host (`dev-desktop`),
pinned to CPU 13 (load average 31–53 during the run). Records are in
`reports/bench-results/hex-mv-factor-eez-3c2306ee2/` (`run.sh` is the exact
schedule). The ratios come from the adjacent `compare` runs. The previous
ratio is the one measured at `a7f72a9e1`
(`reports/bench-results/hex-mv-factor-sqf-a7f72a9e1/`).

| rung | Hex | FLINT | ratio | previous ratio |
|---|---:|---:|---:|---:|
| 2, 2, 2 | 3.73 ms | 0.222 ms | 17× | 19× |
| 2, 2, 4 | 13.5 ms | 0.429 ms | 32× | 39× |
| 2, 2, 6 | 30.3 ms | 0.800 ms | 38× | 55× |
| 2, 3, 4 | 30.6 ms | 0.801 ms | 38× | 55× |
| 3, 2, 2 | 16.6 ms | 0.621 ms | 27× | 33× |
| 3, 2, 3 | 49.4 ms | 1.50 ms | 33× | 50× |
| 3, 2, 4 | 135 ms | 2.49 ms | 54× | 115× |
| 4, 2, 2 | 106 ms | 1.89 ms | 56× | 87× |
| 4, 2, 3 | 655 ms | 7.26 ms | 90× | 256× |

Every rung finishes and agrees with FLINT by hash. The SPEC's performance
target is still **not met**: the ratio still grows with arity and degree.

**Squarefree decomposition (#11066).** On a squarefree input, `sqfDecomp`
does one expensive gcd, `gcd(f, ∂f)`, and the pair is coprime. Route 1
certifies coprimality with a `split` certificate. Up to `52b4c6525`, that
certificate's two coefficient-content folds used the PRS certificate one
arity down. On dense coefficients that subresultant chain was the whole
cost:

- On 3, 2, 2, the two folds took 105 of the route's 150 ms.
- At four variables, a single fold step took 83 s.

The content steps now reuse the image test at the same prime, and PRS is a
last resort (see the hex-mv-gcd SPEC, route 1).

Before and after were measured as adjacent arms, in the order A B B A: A at
`a4d959939`, B at `a7f72a9e1`, five repeats per arm, with a 60 s cap per call.
The table lists the four medians in run order. Every run is retained.

| rung | A | B | B | A |
|---|---:|---:|---:|---:|
| 2, 2, 2 | 4.77 ms | 4.26 ms | 4.25 ms | 4.72 ms |
| 2, 2, 4 | 18.1 ms | 16.5 ms | 16.6 ms | 18.3 ms |
| 2, 2, 6 | 47.6 ms | 43.4 ms | 43.5 ms | 47.8 ms |
| 2, 3, 4 | 48.3 ms | 44.0 ms | 44.1 ms | 48.5 ms |
| 3, 2, 2 | 186 ms | 20.7 ms | 20.7 ms | 188 ms |
| 3, 2, 3 | 2.26 s | 75.4 ms | 75.4 ms | 2.26 s |
| 3, 2, 4 | 13.9 s | 281 ms | 279 ms | 13.8 s |
| 4, 2, 2 | killed at cap, 5 of 5 | 164 ms | 163 ms | killed at cap, 5 of 5 |
| 4, 2, 3 | killed at cap, 5 of 5 | 1.85 s | 1.86 s | killed at cap, 5 of 5 |

Phase attribution after the change (B):

| rung | `sqfDecomp` | `splitAt` (point search, lc assignment, lift, recombination) | `factor?` |
|---|---:|---:|---:|
| 3, 2, 2 | 10.3 ms | 4.53 ms | 20.6 ms |
| 4, 2, 2 | about 76 ms (unregistered probe) | 70.5 ms | 164 ms |
| 4, 2, 3 | about 0.38 s (unregistered probe) | about 1.78 s (unregistered probe) | 1.86 s |

After that change the squarefree decomposition no longer dominated. At 4, 2, 3,
`splitAt` accounted for most of the remaining gap. Inside `sqfDecomp`, the
largest remaining pieces are the one-step-remainder prepass on `(f, ∂f)`
(about a quarter of the gcd at 4, 2, 3), the certificate replays, and
`contentIn`.

**EEZ split.** A phase-timing harness, run outside the registered targets,
split the 4, 2, 3 lift as follows:

- `liftShifted?` took 1.35 of the 1.38 s in `splitAt`.
- Within the lift, 0.94 of 1.44 s went to `truncate`, mostly on the last
  stage's error terms (about 1 500 terms per call).

The cause is that `liftShifted?` passes the degree box as a closure,
`d j = degreeOf (remainingVar i j) shiftedTarget`. `truncate` evaluated
`d j` for every term and every variable, so each truncation rescanned the
whole shifted target per term. That is `O(n · t · t_target)` instead of the
`O(n · t)` in the hex-mv-hensel complexity table.

There were three fixes:

- `truncateImpl` tabulates the box once per call.
- The stage loop no longer runs to the full box degree. Once the box error is
  zero and the zero equation is solved by zeros, the remaining steps are the
  identity. Here the factors have half the target's degree in every variable,
  so this skips half of every stage.
- Each level of the diophantine recursion stops on the same test. FLINT's
  `fmpz_mpoly_hlift` and `fmpz_mpoly_pfrac` both stop on a zero error.

All three are `@[csimp]` implementations, each proved equal to the reference
definition, so no statement changes. #11126 also removes the second
`contentIn` that `factorSquarefree` computed through `primPartIn`.

With these fixes, the harness puts the 4, 2, 3 lift at 0.16 s and `splitAt` at
0.24 s. The rest of `splitAt` is the certificate replay `check` (36 ms), point
scouting (15 ms) and input construction (17 ms). `sqfDecomp`, at about
0.33 s, is now the largest phase of `factor?` on that rung.

Before and after were measured as adjacent arms, in the order A B B A, with
five repeats per arm and a 60 s cap per call. A is `787d6c027` (main). B is
`3c2306ee2` with #11126 applied. Every run is retained, and every completed
run matched its expected hash.

| rung | A | B | B | A |
|---|---:|---:|---:|---:|
| 2, 2, 2 | 4.21 ms | 3.72 ms | 3.72 ms | 4.22 ms |
| 2, 2, 4 | 16.5 ms | 13.5 ms | 13.7 ms | 16.6 ms |
| 2, 2, 6 | 43.3 ms | 30.5 ms | 30.3 ms | 43.5 ms |
| 2, 3, 4 | 44.0 ms | 30.5 ms | 30.6 ms | 44.1 ms |
| 3, 2, 2 | 20.4 ms | 16.6 ms | 16.6 ms | 20.6 ms |
| 3, 2, 3 | 75.3 ms | 49.5 ms | 49.4 ms | 75.2 ms |
| 3, 2, 4 | 279 ms | 135 ms | 136 ms | 284 ms |
| 4, 2, 2 | 162 ms | 106 ms | 105 ms | 162 ms |
| 4, 2, 3 | 1.84 s | 655 ms | 657 ms | 1.83 s |
| `splitAt` 3, 2, 2 | 4.55 ms | 2.99 ms | 3.00 ms | 4.47 ms |
| `splitAt` 4, 2, 2 | 68.1 ms | 23.7 ms | 23.6 ms | 68.0 ms |
| `sqfDecomp` 3, 2, 2 | 10.2 ms | 10.2 ms | 10.2 ms | 10.2 ms |

The other registered rungs ran in the same A B B A order
(`others-*.txt`). None got slower. The rungs that lift got 2–18% faster, and
the irreducible-input rungs, which do not lift, are unchanged.

**Other families** (orientation only; FLINT arms are listed where registered).
Hex is measured at B above (`others-B-1.txt`); the FLINT column is from
`52b4c6525`:

| family | rungs | Hex | FLINT |
|---|---|---|---|
| nonconstant leading coefficient | 2 / 3 variables | 6.35, 21.1 ms | 0.847 ms (3 variables) |
| factor count | `r` = 2, 4, 6, 8 | 1.23, 4.07, 8.74, 15.9 ms | 0.505 ms (r = 8) |
| recombination stress | 1, 2, 3 spurious-split factors | 0.578, 39.6, 140 ms | 0.441 ms (3) |
| point difficulty | non-squarefree small images | 12.8 ms | 0.281 ms |
| coefficient size | 16, 64, 256 bits | 11.4, 15.8, 28.4 ms | — |
| sparse target | `k` = 4, 8 | 3.60, 6.04 ms | 0.105 ms (k = 8) |

There is no FLINT coefficient-size arm, because python-flint 0.9.0's
`fmpz_mpoly.factor` raises `OverflowError` in its factor-sort key for
coefficients wider than a C `long`.

**Main-variable choice.** Two rungs force the main variable through
`factorQueue`, one at each candidate. At B, the larger-degree `x` takes
1.58 ms and the smaller-degree `y` takes 0.884 ms. The rule (constant leading
coefficient, then fewer leading-coefficient terms, then larger degree) picks
`x`, the slower of the two. The full `factor?` call takes 4.42 ms.

**Irreducible inputs.** When an irreducible image exists, the image route
costs 0.546 ms with `kronecker` off and 0.550 ms with it on. For
`x² − y(y²−1)(y²−4)x − 1`, every scouted image splits:

- With `kronecker` off, the producer returns no certificate after 0.053 ms.
- With `kronecker` on, it certifies by substitution after 0.685 ms.

The gap between the two routes is therefore 13× on this input.

**Point difficulty.** The input's leading coefficient factors into small
linear factors, and that design fails at every point with |a| ≤ 8. Wang's
distinct-prime-divisor condition rules each such point out, and the search
reports a point failure after 17 attempts. The registered rung therefore uses
non-squarefree small images instead.

## MvPoly multiplication

With the lift and `sqfDecomp` fixes in, `MvPoly` multiplication cost about
1 µs per term product and dominated the lift's certificate check and the
final `checkDecomp`. Most of that was the term map's `Mono.lex` comparisons,
which converted both exponent arrays to lists. hex-mv-poly now compiles the
comparators as in-place array scans and multiplies through a dense array over
the product's exponent box when that box has fewer cells than there are term
products (see `reports/hex-mv-poly-performance.md`). On the dense 4, 2, 3
factors, one product of two 256-term factors went from 74.8 ms to 1.37 ms.

Measured as adjacent arms in the order A B B A, pinned to one leased CPU, with
5 repeats and a 60 s cap. A is `54b75978a` (main) and B is `87d7c13a9`.
Records are in `reports/bench-results/hex-mv-poly-mul-87d7c13a9/round2/`; an
earlier round, on `93a678a89`, is in `round1/`. A and B are each the mean of
their two arms, and FLINT is the `compare` run on B.

| rung | A | B | Hex/FLINT before → after |
|---|---:|---:|---:|
| 2, 2, 2 | 3.75 ms | 3.67 ms | 16× → 16× |
| 2, 2, 4 | 14.3 ms | 12.8 ms | 30× → 26× |
| 2, 2, 6 | 35.2 ms | 27.5 ms | 40× → 31× |
| 2, 3, 4 | 40.9 ms | 32.8 ms | 47× → 37× |
| 3, 2, 2 | 20.8 ms | 18.3 ms | 32× → 28× |
| 3, 2, 3 | 54.6 ms | 51.2 ms | 34× → 32× |
| 3, 2, 4 | 153 ms | 89.8 ms | 59× → 35× |
| 4, 2, 2 | 112 ms | 78.4 ms | 58× → 41× |
| 4, 2, 3 | 718 ms | 373 ms | 94× → 49× |
| `splitAt` 4, 2, 2 | 25.2 ms | 14.6 ms | — |
| `sqfDecomp` 3, 2, 2 | 11.0 ms | 9.56 ms | — |

The first B arm of 3, 2, 3 took 63.0 ms against 39.5 ms for the second; in
round 1 the rung was 0.745 of A. Every rung agrees with FLINT by hash. The
other hex-mv-factor rungs, every fixed hex-mv-hensel rung and the fixed
hex-mv-gcd rungs ran in the same order. None got slower: rows whose first
round was inconclusive were rerun once (`rerun*.sh`), and their B arms lie
between or below the A arms. The `Matrix.runSparseCoprime8` gcd rung hits
its cap in both arms. The mvpoly, mvgcd, mvhensel, mvfactor and Groebner
emitted fixtures are byte-identical to A's.

**Next bottleneck.** On 4, 2, 3 at B, `factor?` takes 365 ms, of which
`sqfDecomp` takes 239 ms and `splitAt` 85 ms. The `sqfDecomp` cost is the
coprime gcd that #11181 addresses.

## Kernel replay

`bench/HexMvHensel/Kernel.lean` and `bench/HexMvFactor/Kernel.lean` check the
SPEC's replay cases with `decide +kernel` (`lake build HexMvFactorKernelProbe`).
The Hensel certificates and every corrupted copy replay by kernel reduction
alone.

The valid factorization replays reduce directly: each is a single
`decide +kernel` on the checker. `polyNormalize`, which `checkDecomp` and
`checkIrred` call, reads `MvPoly.leadingTerm`, and hex-mv-poly defines that
query by the increasing term list so the kernel unfolds it; compiled code
keeps the tree map's maximum-key query through `@[csimp]`. Kernel type
checking of the whole probe file takes about 0.9 s on the shared host.
