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
commit `a7f72a9e1` on the same host, pinned to CPU 1 (load average 35–85
during the run). Records are in
`reports/bench-results/hex-mv-factor-sqf-a7f72a9e1/` (`run.sh` is the exact
schedule). The ratios come from the adjacent `compare` runs.

| rung | Hex | FLINT | ratio |
|---|---:|---:|---:|
| 2, 2, 2 | 4.27 ms | 0.223 ms | 19× |
| 2, 2, 4 | 16.6 ms | 0.429 ms | 39× |
| 2, 2, 6 | 43.6 ms | 0.798 ms | 55× |
| 2, 3, 4 | 44.3 ms | 0.805 ms | 55× |
| 3, 2, 2 | 20.6 ms | 0.622 ms | 33× |
| 3, 2, 3 | 74.8 ms | 1.49 ms | 50× |
| 3, 2, 4 | 283 ms | 2.47 ms | 115× |
| 4, 2, 2 | 164 ms | 1.89 ms | 87× |
| 4, 2, 3 | 1.86 s | 7.26 ms | 256× |

Every rung now finishes and agrees with FLINT by hash. The SPEC's performance
target is still **not met**: the ratio grows with arity and degree.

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

The squarefree decomposition no longer dominates. At 4, 2, 3, `splitAt`
accounts for most of the remaining gap. Inside `sqfDecomp`, the largest
remaining pieces are the one-step-remainder prepass on `(f, ∂f)` (about a
quarter of the gcd at 4, 2, 3), the certificate replays, and `contentIn`.
`factorSquarefree` in `HexMvFactor/Eez.lean` still computes `contentIn` twice:
once directly and once inside `primPartIn`.

**Other families** (orientation only; FLINT arms are listed where registered):

| family | rungs | Hex | FLINT |
|---|---|---|---|
| nonconstant leading coefficient | 2 / 3 variables | 7.63, 192 ms | 0.847 ms (3 variables) |
| factor count | `r` = 2, 4, 6, 8 | 1.57, 5.20, 11.4, 20.7 ms | 0.505 ms (r = 8) |
| recombination stress | 1, 2, 3 spurious-split factors | 0.599, 41.1, 151 ms | 0.441 ms (3) |
| point difficulty | non-squarefree small images | 18.5 ms | 0.281 ms |
| coefficient size | 16, 64, 256 bits | 14.5, 19.2, 31.9 ms | — |
| sparse target | `k` = 4, 8 | 5.06, 8.24 ms | 0.105 ms (k = 8) |

There is no FLINT coefficient-size arm, because python-flint 0.9.0's
`fmpz_mpoly.factor` raises `OverflowError` in its factor-sort key for
coefficients wider than a C `long`.

**Main-variable choice.** Two rungs force the main variable through
`factorQueue`, one at each candidate. The larger-degree `x` takes 1.65 ms and
the smaller-degree `y` takes 0.956 ms. The rule (constant leading
coefficient, then fewer leading-coefficient terms, then larger degree) picks
`x`, the slower of the two. The full `factor?` call takes 5.43 ms.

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

## Kernel replay

`bench/HexMvHensel/Kernel.lean` and `bench/HexMvFactor/Kernel.lean` check the
SPEC's replay cases with `decide +kernel` (`lake build HexMvFactorKernelProbe`).
The Hensel certificates and every corrupted copy replay by kernel reduction
alone.

The valid factorization replays do not reduce in the kernel as written. They
stall at `MvPoly.leadingTerm` (the maximum-key query of the term map), which
`polyNormalize` calls inside `checkDecomp` and `checkIrred`. The probes
rewrite each `leadingTerm` with a lemma proved from
`leadingTerm_eq_some_iff`, the device `bench/HexMvGcd/Kernel.lean` already
uses. Every other step is kernel reduction. A fully reflexive replay needs a
kernel-reducible leading-term query in hex-mv-poly.
