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

The current records are from commit `986822afd` on `hex-build`, one leased
CPU, load average 417 to 513, in
[`hex-mv-hensel-986822afd/phase4`](bench-results/hex-mv-hensel-986822afd/phase4/):
`hensel-parametric.json` runs the two parametric targets with three outer
trials, and `hensel-all.json` reruns every registration unchanged; both come
from [`hex-mv-gcd-986822afd/phase4/run.sh`](bench-results/hex-mv-gcd-986822afd/phase4/run.sh). Every fixed
row matched its expected hash, and every parametric rung has a stable result
hash. The previous run, at `1cb1d88f8`, is retained and superseded in
[`hex-mv-hensel-1cb1d88f8/phase4`](bench-results/hex-mv-hensel-1cb1d88f8/phase4/).

**Parametric registrations.**

| target | model | schedule | medians (run / rerun) | verdict |
|---|---|---|---|---|
| `runMainDegree` | `d₁²` (derived upper bound: a fixed number of univariate solves of degree `d₁`, word-sized coefficients) | `d₁` = 5, 10, 20, 40, 80 at `v = 3` | 0.225, 0.421, 0.834, 1.85, 4.69 / 0.224, 0.425, 0.824, 1.86, 4.72 ms | inconclusive, β = -0.84 / -0.84 |
| `runCoefficientSize` | `(l+1)²` (cited upper bound from the SPEC) | `k` = 7 … 255 | 1.12, 1.64, 2.57, 5.25, 9.74, 15.4 / 1.16, 1.63, 2.6, 4.38, 9.73, 19.3 ms | inconclusive, β = -1.14 / -1.07 |

Both registrations declare upper bounds, and both verdicts are inconclusive
because time grows more slowly than the bound, not faster: the residual slopes
are negative in both runs. For main degree the bound is derived from the
source, not read from timings. With the non-main box fixed, the lift performs
a fixed number of univariate solves, each `r` products and remainders of
degree `d₁` (`solveUni`), and a fixed number of stage products of factors with
`O(d₁)` terms per box cell, so every phase is `O(d₁²)`. Several phases are
only `O(d₁)`: each stage step also shifts, slices, truncates and reduces every
factor and the error term term by term, and each call has a constant setup.
Linear and constant terms make the measured growth slower than `d₁²`, which
is the direction observed: the local exponents over successive doublings are
0.91, 0.99, 1.15 and 1.34, rising towards 2.

Flat leaf profiles at `d₁` = 5 and 80, recorded at `1cb1d88f8` in
[`hex-mv-hensel-1cb1d88f8/phase4`](bench-results/hex-mv-hensel-1cb1d88f8/phase4/profile.sh)
(`profile-main5.txt`, `profile-main80.txt`, summed by `categorize.py`), are consistent with this
direction but do not resolve phase shares. Samples in the univariate
arithmetic (`DensePoly` products, `zMul`, `zSub`, `remUnitAux`, `reduceUni`,
`symMod`) are 1.4% at `d₁ = 5` and 12.1% at `d₁ = 80`, and those in
multivariate term handling fall from 10.4% to 5.2%, but 72–74% of samples are
allocation and runtime symbols that every phase shares. Inclusive phase times
are not available because call-graph unwinding is unusable on this host:
frame-pointer chains stop at the first frame and DWARF unwinding recovers few
callers. Coefficient size grows much more slowly than `l²`, so it satisfies
the SPEC's "grow with `l²` and not faster" bound.

**Representative observations** (fixed registrations, `hensel-all.json`, and `grouped.json` for the
fixed-target factor count; no
model claimed). Every family has at least two sizes. The source operation
bound multiplies the SPEC's probe counts by the cost of each probe: `lift`
takes `Σ_t d_t` stage steps, and each step is one product update of the `r`
factors truncated to a box of `B` monomials, at most `O(r · B²)` coefficient
operations, plus univariate solves, `O(∏_j (d_j + 1))` over the lift, each `r`
divisions at main degree `d₁`, `O(r · d₁²)`. The two terms grow at different
rates, so the table gives each one's ratio between the end sizes. Both are
probe-count proxies: the lift also shifts, slices, truncates and reduces its
factors, recurses through the multivariate solve, and replays its
certificate, and neither term counts that work.

| family | sizes | medians | peak RSS | time ratio | solve-term ratio | product-term ratio |
|---|---|---|---:|---:|---:|---:|
| factor count, fixed target | `r` = 2, 4, 6, 8 | 0.886, 0.941, 1.21, 0.856 ms | 66.6–67.2 MB | 0.97× (at most 1.37×) | 4× | 4× |
| factor count, growing target | `r` = 2, 4, 6, 8 | 0.0708, 0.211, 0.452, 0.822 ms | 66.8–67.1 MB | 12× | 218× | 2,100× |
| variable count | `v` = 2 … 6 | 0.0437, 0.124, 0.343, 1.01, 2.81 ms | 66.8–67.1 MB | 2.8–2.9× per variable | 3× per variable | ≥ 9× per variable |
| nonconstant leading coefficient | `e` = 2, 6 | 0.283, 1.01 ms | 66.7–66.8 MB | 3.6× | 6.8× | 140× |
| sparse target | `k` = 4, 8 | 0.424, 1.49 ms | 66.8–66.9 MB | 3.5× | 3.6× | 25.5× |

The operand inventories follow from the constructors in
`bench/HexMvHensel/Families.lean`. The fixed-target factor-count family is
the one the SPEC names: the product of the eight quadratics
`x² + (j+1)·x·y + y² + (j+1)`, grouped into `r` consecutive blocks (`4+4`,
`2+2+2+2`, `2+2+1+1+1+1`, singletons), with one exponent for all four. The
target is the same, `d₁ = d_y = 16`, at most 16 corrections in the one side
variable over a box of `17²`, so the SPEC's per-factor count gives `r`'s
ratio, 4×, in both terms. The individual factors' degrees change with the
grouping, and each factor has its own product and remainder, so this is a
coarse proxy. Its rows are the record
[`hex-mv-hensel-9165349a6/grouped`](bench-results/hex-mv-hensel-9165349a6/grouped/run.sh)
(`grouped.json`, SHA-256
`487ec9d676cdddf22ff222c1847d9ff9782430635a64eebca6a8ba9c6584f574`, one leased
CPU, load average 441), a bench-only change from `986822afd`; all four
matched their expected hashes, and `r = 8` reproduces `runFactorCount8`'s
hash. The growing-target factor-count family holds every
factor at degree 2 in each variable, so its product has `d₁ = d_y = 2r`,
`2r` steps and a box of `(2r + 1)²` monomials. The variable-count target has
`d₁ = 2` and degree 2 in each of the `v - 1` side variables, so `2(v - 1)`
steps over a box of `3^v` monomials. The leading-coefficient target has
`d₁ = 4` and side degrees `2e`: `4e` steps over a box of `5 (2e + 1)²`. The
sparse target has `d₁ = 2` and side degrees `2k` after the shift: `4k` steps
over a box of `3 (2k + 1)²`. Every observed ratio is below both term ratios. Variable count and the
sparse target come closest to the solve-term ratio, about 3× per variable
and 3.6×. Peak RSS stays at the runner's process
baseline. The limits: the product term uses schoolbook multiplication, which
is loose for the heap products the lift performs, and, as the SPEC states, the
cost of arithmetic modulo `q = p^l` depends on the modulus schedule and is not
covered.

**Regression check.** No benchmark baseline has been tagged, so the Hensel
registrations are checked against the most recent committed baseline, the
paired run whose B arm measured `420e084ba`: the `ABBA` run in
[`hex-mv-gcd-hensel-regression-420e084ba`](bench-results/hex-mv-gcd-hensel-regression-420e084ba/run.sh)
compares `420e084ba` with `86f2c4c87` on every `hexmvhensel_bench`
registration, and every result hash agrees. All are within 2% except
`runCoefficientSize` at 1.057×. Its rungs take one of two levels per run in
both arms alike: at `k = 31` the four runs give 2.570 (A), 2.613 (B), 3.001 (B)
and 3.007 (A) ms, at `k = 127` 7.842 (A), 9.767 (B), 9.800 (B) and 7.833 (A)
ms, at `k = 255` 19.28 (A), 19.30 (B), 15.41 (B) and 15.31 (A) ms. Unchanged
trials of one binary in the Phase 4 records show the same split (`k = 31`: 2.986
and 2.590 ms), so the ratio reflects which level each run landed on, not a
change in the code.

## hex-mv-factor

**Performance target.** The SPEC requires every dense-EEZ and
repeated-factor rung that FLINT's `fmpz_mpoly_factor` solves under the 60 s
cap to finish in at most 25 times FLINT's time. **The target is met.** The
largest ratio is 24.1–24.3× on dense 4, 2, 3, and every repeated-factor rung
is within 15×.

**Watch item.** Dense 4, 2, 3 is 2.6–3.5% under the target. A small
regression in `MvPoly` arithmetic or in the EEZ path would put it back
above 25×; the remaining `MvPoly` steps of hex-mv-poly's "Flat term arrays"
(packed exponents, `Int64` accumulators) are the identified headroom.

An earlier version of this section, from #11283 at `180977736`, reported the
target as met, with a largest ratio of 19.5×. That comparison was wrong. The
FLINT arm timed more than `fmpz_mpoly_factor`: every call also encoded the
input as JSON, built the python-flint polynomial, and encoded and decoded
every factor. Those conversions grow with the input and the answer, so the
18.7 µs overhead measured on an empty request did not cover them. On the
dense rungs they made FLINT look 2–4 times slower than its factor call.

The FLINT arm now prepares the polynomial in the driver during each
benchmark child's warmup call (op `factor_prepare`, which also returns the
answer that `compare` checks). Each timed call is then one constant-size
request that factors the stored polynomial again and replies with the
number of factors (op `factor_cached`). What remains outside
`fmpz_mpoly_factor` is the request framing, about 21 µs per call
(`Hex.MvFactorBench.Flint.runFlintOverhead`). The ratio column divides the
Hex median by the FLINT median less that overhead. The raw column divides by
the FLINT median as measured.

Measured at `56fddeba3` on the shared host (`dev-desktop`), an AMD EPYC
9R14, with every run pinned by `taskset` to one leased CPU (CPU 97) under a
32 GB memory cap. The load average was 47–101 during the run. Each rung is a
`compare` of the Hex and FLINT arms in both orders, with five repeats per arm
and a 60 s cap per call (three repeats and a 30 s cap on the two Hex smoke
rungs, dense 2, 2, 2 and `2e2m21`). Every arm matched its expected hash, and the two arms
agreed on every rung. Records are in
`reports/bench-results/hex-mv-factor-56fddeba3/phase4/`, and `run.sh` there is
the exact schedule; the ratio column gives the two orders. A second record,
`reports/bench-results/hex-mv-factor-9f49d1363/flint-abba/` (CPU 184, from a
clean tree at `9f49d1363`, which adds only bench rungs to `56fddeba3`), runs
each arm alone in four alternating A B B A rounds with JSON exports. Its
median ratios agree within 0.5× on every rung; the largest is 23.8× on
4, 2, 3 (rounds 22.8–24.5×). An earlier run of the same schedule, without JSON
exports and from a tree with untracked scratch files, is retained as
`reports/bench-results/hex-mv-factor-56fddeba3/flint-abba-superseded/`. The last column is the ratio at
`ae32ab75a` (`reports/bench-results/hex-mv-factor-image-ae32ab75a/flint/`).

| rung | Hex | FLINT | ratio | raw ratio | ratio at `ae32ab75a` |
|---|---:|---:|---:|---:|---:|
| dense 2, 2, 2 | 1.05 ms | 136 µs | 9.0–9.1× | 7.7× | 7.5× |
| dense 2, 2, 4 | 3.17 ms | 215 µs | 16.2–16.3× | 14.8× | 13.9× |
| dense 2, 2, 6 | 6.14 ms | 353 µs | 18.3–18.5× | 17.4× | 16.1× |
| dense 2, 3, 4 | 6.73 ms | 387 µs | 18.2–18.4× | 17.4× | 18.8× |
| dense 3, 2, 2 | 2.55 ms | 325 µs | 8.3–8.4× | 7.8× | 8.1× |
| dense 3, 2, 3 | 7.04 ms | 728 µs | 9.9–10.0× | 9.7× | 11.1× |
| dense 3, 2, 4 | 15.2 ms | 833 µs | 18.7–18.8× | 18.3× | 21× |
| dense 4, 2, 2 | 11.3 ms | 644 µs | 17.9–18.3× | 17.5× | 20× |
| dense 4, 2, 3 | 51.7 ms | 2.15 ms | **24.1–24.3×** | 24.0× | 32× |
| `2e2m21` | 616 µs | 80.9 µs | 10.0–10.1× | 7.6× | 18.1× |
| `2e4m21` | 2.47 ms | 196 µs | 13.9–14.1× | 12.6× | 22× |
| `3e2m21` | 3.16 ms | 967 µs | 3.3× | 3.3× | 6.1× |
| `3e2m3` | 2.18 ms | 348 µs | 6.7× | 6.3× | 14.4× |
| `3e1m123` | 1.96 ms | 420 µs | 4.8–5.0× | 4.7× | 8.7× |
| `3e3m21` | 12.5 ms | 916 µs | 14.0× | 13.7× | 23× |
| `4e1m21` | 1.24 ms | 437 µs | 3.0× | 2.8× | 7.1× |
| `4e1m123` | 11.4 ms | 1.53 ms | 7.5–7.6× | 7.5× | 12.3× |
| `4e2m21` | 23.6 ms | 2.73 ms | 8.6–8.8× | 8.6× | 15.0× |

Hex and FLINT are the means of the two orders' medians. The ratio column
divides each order's Hex median by its FLINT median less the 19.7 µs framing
overhead (`runFlintOverhead`); the raw column divides the mean medians as
measured. The ratio still grows with arity and degree on dense EEZ: at
per-factor degree 2 it is 9.0×, 8.3× and 18× at two, three and four
variables.

**Squarefree certificate from one image.** `intSqfDecomp` begins every Yun
step with `gcd(f, ∂f)` for the primitive part `f` of the current component.
On a squarefree input that gcd is `1`, and the general gcd routes spend most
of the decomposition proving it. `imageCoprime` (`HexMvGcd/Squarefree/Int.lean`)
instead evaluates every variable except the main one at a fixed sample point,
reduces modulo a word-sized prime, and runs the univariate extended Euclidean
algorithm on the two images. When the image of `f` is nonzero and keeps its
degree in the main variable, a Bezout identity `α·f̄ + β·h̄ = 1` between the
images proves `gcd(f, ∂f) = 1`, because a common factor of positive degree
would survive into the images and a common factor of degree zero divides the
content of `f`, which is `1` (`Cert.coprime_of_primitive_image`). When the
image gcd has positive degree the pair is probably not coprime, and the step
goes straight to the general routes without the first-prime attempt. When the
test is inconclusive the step runs the general dispatcher unchanged. The
correctness theorem `intSqfDecomp_eq` is unchanged.

Adjacent A B B A arms on every fixed target, with A at `226e292cc` and B at
`eb4ee7a4d`, are in
`reports/bench-results/hex-mv-factor-sqf-image-eb4ee7a4d/abba/` (CPU 96, load
average 136–149). Every arm matched its expected hash. Selected medians:

| target | A | B | B | A |
|---|---:|---:|---:|---:|
| dense 2, 3, 4 | 11.6 ms | 10.2 ms | 10.6 ms | 11.8 ms |
| dense 3, 2, 4 | 33.2 ms | 25.5 ms | 26.6 ms | 33.2 ms |
| dense 4, 2, 2 | 25.6 ms | 17.0 ms | 17.0 ms | 25.9 ms |
| dense 4, 2, 3 | 125 ms | 101 ms | 105 ms | 128 ms |
| `DenseSqf3r2e2` | 2.09 ms | 449 µs | 449 µs | 2.01 ms |
| `Repeated3e3m21` | 22.6 ms | 21.7 ms | 21.7 ms | 23.1 ms |
| `Repeated4e2m21` | 40.4 ms | 40.7 ms | 42.7 ms | 43.9 ms |

The repeated-factor rungs, whose first gcd is not `1`, stay within the spread
of their A arms. The image test costs about 5 ms on 4, 2, 3, most of it in
evaluating the 1774-term input at the sample point.

**Starting exponent by log base p.** The lift starts at the least exponent
`l ≥ 1` with `p^l` above twice the heuristic coefficient estimate
(`startingExponent`, `HexMvFactor/Input.lean`). It used to take the base-2
exponent for every prime, so at `p = 101` the modulus was about the 6.7th
power of the size needed, and every Hensel step and diophantine solve
worked with correspondingly larger coefficients.

Adjacent A B B A arms on every fixed target, with A at `eb4ee7a4d` and B at
`a3f702b10`, are in
`reports/bench-results/hex-mv-factor-lift-exponent-a3f702b10/abba/` (CPU 46,
load average 112–146). Every arm matched its expected hash. Selected
medians:

| target | A | B | B | A |
|---|---:|---:|---:|---:|
| dense 2, 2, 4 | 3.98 ms | 3.26 ms | 3.36 ms | 3.94 ms |
| dense 2, 3, 4 | 9.57 ms | 7.58 ms | 7.52 ms | 9.17 ms |
| dense 3, 2, 4 | 24.4 ms | 22.2 ms | 22.2 ms | 24.7 ms |
| dense 4, 2, 3 | 92.4 ms | 90.2 ms | 94.4 ms | 92.3 ms |
| `Count8` | 7.27 ms | 5.20 ms | 5.34 ms | 7.11 ms |
| `Recomb3` | 125 ms | 87.3 ms | 87.3 ms | 125 ms |

The other targets stay within the spread of their A arms. On 4, 2, 3 the
chosen prime is 3 and the modulus falls from about `2^46` to `2^29`; both
fit in a machine word, and the time does not change measurably.

**Duplicated work around the lift.** Four computations ran twice or more
than needed on every factorization:

- The starting exponent's size estimate formed `shift i a s` only to take
  its one-norm. `shiftedNormBound` bounds that norm in one pass over the
  terms of `s` by `Σ |c| ∏ (1 + |a_j|)^{e_j}`.
- `liftWith` ran `failure?` on the input that `inputForProbe?` had just
  checked. `liftAccepted` lifts that input directly and runs `failure?`
  only on an input raised by `raiseExponent?`.
- The certificate replay after the lift formed the product of the lifted
  factors, which `checkDecomp` forms again at the end. The lift's
  acceptance test `productIs` instead compares the Kronecker images of the
  target and the product, which is exact once the base exceeds twice the
  larger one-norm and the degrees match.
- `chooseMain` computed `lcIn s j` for every candidate variable `j`.
  `mainKey` reads the degree, the number of leading terms and whether they
  are constant from one pass over the terms.

Adjacent A B B A arms on every fixed target, with A at `a3f702b10` and B at
`37116b868`, are in `reports/bench-results/hex-mv-factor-dedup-37116b868/abba/`
(CPU 20, load average 108–121). Every arm matched its expected hash.
Selected medians:

| target | A | B | B | A |
|---|---:|---:|---:|---:|
| dense 3, 2, 3 | 9.81 ms | 8.99 ms | 9.09 ms | 9.94 ms |
| dense 3, 2, 4 | 22.2 ms | 20.6 ms | 20.7 ms | 22.3 ms |
| dense 4, 2, 3 | 98.4 ms | 87.6 ms | 87.7 ms | 101 ms |

The other targets stay within the spread of their A arms.

**Carried error and remainder in the lift.** Three changes to the Hensel
lift, each an `@[csimp]` form proved equal to the reference:

- Each level of the diophantine recursion carries its remaining right-hand
  side `c - Σ Δ_j b_j` and subtracts `Σ r_j b_j` for each step's raised
  corrections `r_j`, instead of multiplying the whole solution by the bases
  at every step (`diophantineAuxFast`, `carryFold`).
- The final equation check of `diophantinePrefix` reads the top level's
  carried remainder (`checkRemainder`) instead of forming `Σ Δ_j b_j`
  again.
- For two factors each stage carries the reduced box error itself and
  subtracts the product's change `a·g + (f + a)·b`, so it never forms the
  product or its difference from the target (`errorUpdate`,
  `reduceMod_truncate_sub`).

FLINT's `fmpz_mpoly_pfrac` and `fmpz_mpoly_hlift` update their errors the
same way. Adjacent A B B A arms on every fixed target, with A at `37116b868`
and B at `98c716b0b`, are in
`reports/bench-results/hex-mv-hensel-carry-98c716b0b/abba/` (CPU 14, load
average 126–159). Every arm matched its expected hash. Selected medians:

| target | A | B | B | A |
|---|---:|---:|---:|---:|
| dense 3, 2, 4 | 21.0 ms | 18.8 ms | 18.6 ms | 20.8 ms |
| dense 4, 2, 2 | 14.5 ms | 13.3 ms | 13.4 ms | 14.4 ms |
| dense 4, 2, 3 | 79.2 ms | 72.0 ms | 72.1 ms | 78.6 ms |
| `DenseSplit4r2e2` | 10.8 ms | 9.67 ms | 9.56 ms | 11.0 ms |

In the first round the recombination, repeated-factor and sparse rows were
inconclusive: single arms ran up to seven times their neighbours while the
host load rose. They were rerun once, unchanged, in `abba-rerun/`, where
their B arms lie within the spread of their A arms. The FLINT `compare` of
`2e4m21` was rerun once for the same reason
(`flint/rerun-compare-Repeated2e4m21.*`): three of its FLINT repeats took
200 ms each, and the rerun's took 193 µs.

**Scouting cost.** Point scouting probes four points on 4, 2, 3. Per probe,
the phase-timing harness put the image evaluation at 1.28 ms and the
factorization of the univariate image at 0.13 ms, out of 2.3 ms. Factoring
only the chosen probe's image, and counting the other probes' factors by
distinct-degree factorization modulo a prime, would therefore save at most
about 0.5 ms of the 4, 2, 3 factorization. The probes keep their full
factorizations, because every accepted probe is a candidate for the lift.

The evaluation is the cost. `imageAt` builds the recursive view, one
polynomial in the remaining variables per power of the main variable, and
then evaluates each coefficient. Its compiled form `imageAtFast`
(`HexMvHensel/Shift.lean`, through `@[csimp] imageAt_eq_fast`) adds each
term's value at the point straight into an integer coefficient array, in
the same term order. The harness puts one image at 0.73–0.90 ms after the
change, and point scouting on 4, 2, 3 at 6.4–6.6 ms, down from 9.1 ms.

Adjacent A B B A arms on every fixed target, with A at `98c716b0b` and B at
`ae32ab75a`, are in `reports/bench-results/hex-mv-factor-image-ae32ab75a/abba/`
(CPU 24, load average 116–140). Every arm matched its expected hash.
Selected medians:

| target | A | B | B | A |
|---|---:|---:|---:|---:|
| dense 3, 2, 2 | 2.85 ms | 2.60 ms | 2.59 ms | 2.98 ms |
| dense 3, 2, 4 | 20.1 ms | 18.9 ms | 18.3 ms | 19.9 ms |
| dense 4, 2, 2 | 13.9 ms | 12.9 ms | 12.9 ms | 14.0 ms |
| dense 4, 2, 3 | 77.6 ms | 77.1 ms | 74.3 ms | 77.3 ms |

Dense 4, 2, 3 is inconclusive in this run, and the other targets stay within
the spread of their A arms.

The first FLINT `compare` round for this change (`flint-round1/`) measured
a framing overhead of 41 µs, twice its usual value, and dense 2, 2, 4 at
twice its A B B A time, so it was inconclusive. The table above is its one
unchanged rerun (`flint/`). One unchanged rerun of dense 4, 2, 3
(`abba-rerun/`) was contaminated as well, with three of its four arms near
150 ms.

The FLINT columns in the older tables below, and their Hex/FLINT ratios,
come from the arm that timed the conversions. They are kept as measured.
Read them as comparisons of Hex against FLINT plus python-flint conversion,
not against `fmpz_mpoly_factor`.

**Dense EEZ against FLINT** (`fmpz_mpoly_factor` through the persistent
python-flint driver; the protocol overhead is 18.7 µs per call). Rungs are
written as variables, factors and per-factor degree. The table is measured at
commit `2be53b8ff` on the shared host (`dev-desktop`), pinned to CPU 6 (load
average 49–118 during the run). Records are in
`reports/bench-results/hex-mv-factor-sqf2-2be53b8ff/` (`run.sh` is the exact
schedule). The ratios come from the adjacent `compare` runs. The previous
ratio is the one measured at `3c2306ee2`
(`reports/bench-results/hex-mv-factor-eez-3c2306ee2/`).

| rung | Hex | FLINT | ratio | previous ratio |
|---|---:|---:|---:|---:|
| 2, 2, 2 | 2.47 ms | 0.239 ms | 10× | 17× |
| 2, 2, 4 | 9.17 ms | 0.449 ms | 20× | 32× |
| 2, 2, 6 | 18.6 ms | 0.834 ms | 22× | 38× |
| 2, 3, 4 | 20.8 ms | 0.838 ms | 25× | 38× |
| 3, 2, 2 | 8.18 ms | 0.640 ms | 13× | 27× |
| 3, 2, 3 | 27.7 ms | 1.54 ms | 18× | 33× |
| 3, 2, 4 | 72.4 ms | 2.51 ms | 29× | 54× |
| 4, 2, 2 | 50.5 ms | 1.89 ms | 27× | 56× |
| 4, 2, 3 | 345 ms | 7.49 ms | 46× | 90× |

Every rung finishes and agrees with FLINT by hash. At `2be53b8ff` the
performance target was not met: the ratio grew with arity and degree.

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


**Integer squarefree decomposition and stage product.** A phase-timing
harness, run outside the registered targets on 4, 2, 3, put `sqfDecomp` at
about 0.41 s. Of that, 0.31 s went to the one coprime gcd `gcd(f, ∂f)`:

- The dispatcher's one-step remainder prepass took 94 ms, almost all of it
  in `divMod f ∂f`.
- Route 1 tried the primes 2, 3, 5 and 7 before succeeding at 11 (80 ms).
  At 2 and 3 the derivative's leading coefficient 6 vanishes, and at 5 and
  7 the content folds stay inconclusive.
- The dispatcher replays the accepted certificate twice (24 ms each).

The rest was the main-variable content fold (31 ms), whose value is `1`
because the leading coefficient is a unit, and divisions by `1`. Route 1 at
the largest prime below `2^31` certifies the pair in 46 ms, replay included.
FLINT's `fmpz_mpoly_factor_squarefree` also runs Yun's algorithm per
variable, but its gcd works at word-sized primes from the start.

`sqfDecomp` is generic in the coefficient ring, so the only facts it has
about a gcd are the replayed certificates. Over `Int` any certificate that
`checkGcd` accepts names the canonical gcd, so the new `intSqfDecomp`
(`HexMvGcd/Squarefree/Int.lean`) can make these substitutions:

- `intGcd` tries the word-sized prime first and returns `1` when it replays.
- `intContentIn` returns `1` when a coefficient is a unit.
- `intQuotient` skips divisions by `1` and by the dividend itself.

`intSqfDecomp_eq` proves it equal to `sqfDecomp`. The driver runs it
through `@[csimp] factorStep_eq_fast`, and `factorSquarefree_eq_fast` does
the same for the second `contentIn` in `factorSquarefree`. Together the
harness puts the squarefree phase of 4, 2, 3 at 75 ms. The
`runDenseSqf3r2e2` rung now times `intSqfDecomp`.

After that, the EEZ lift recomputed the full product of the current
factors at every step (83 ms of the 4, 2, 3 lift). For two factors,
`liftStageInc` (through `@[csimp] liftStageFast_eq_inc`) updates the
product instead, `(f + a)(g + b) = fg + a·g + (f + a)·b`. That cut the lift
from about 0.23 s to 0.20 s. FLINT's `fmpz_mpoly_hlift` computes only the
next coefficient of the error. Here the stopping test reads the whole
error, so the product is kept whole.

Before and after were measured as adjacent arms, in the order A B B A, with
five repeats per arm and a 60 s cap per call. A is `8f8c89de4` (main) and B
is `2be53b8ff`. The records are those of the FLINT table above. Every run is
retained, and every completed run matched its expected hash.

| rung | A | B | B | A |
|---|---:|---:|---:|---:|
| 2, 2, 2 | 3.80 ms | 2.28 ms | 2.29 ms | 3.77 ms |
| 2, 2, 4 | 13.9 ms | 8.34 ms | 8.47 ms | 14.6 ms |
| 2, 2, 6 | 33.0 ms | 18.6 ms | 18.0 ms | 32.5 ms |
| 2, 3, 4 | 31.1 ms | 20.7 ms | 20.9 ms | 33.0 ms |
| 3, 2, 2 | 18.3 ms | 8.63 ms | 8.70 ms | 19.2 ms |
| 3, 2, 3 | 65.5 ms | 32.2 ms | 32.1 ms | 57.9 ms |
| 3, 2, 4 | 161 ms | 86.2 ms | 84.6 ms | 152 ms |
| 4, 2, 2 | 117 ms | 53.1 ms | 53.8 ms | 117 ms |
| 4, 2, 3 | 691 ms | 357 ms | 364 ms | 701 ms |
| squarefree phase, 3, 2, 2 | 11.4 ms | 4.74 ms | 4.73 ms | 10.5 ms |
| `splitAt` 3, 2, 2 | 3.00 ms | 2.96 ms | 3.00 ms | 3.07 ms |
| `splitAt` 4, 2, 2 | 24.3 ms | 23.8 ms | 23.6 ms | 26.0 ms |

The other registered hex-mv-factor and hex-mv-hensel rungs ran in the same
A B B A order (`others-*.txt`, `hensel-*.txt`), and none got slower:

- Every factor rung that runs a squarefree decomposition got 13–46% faster
  (for example, `runPoints` went from 12.7 to 6.90 ms).
- The irreducible-input and grouped-recombination rungs are unchanged.
- The hensel rungs with two-factor stages got up to 17% faster.

At 4, 2, 3 the harness now splits `factor?` (about 0.35 s) as follows:

- `splitAt` takes about 0.23 s, and the lift 0.20 s of that. The lift
  divides into the stage loop, 0.14 s (the diophantine solves 64 ms, the
  updated product about 50 ms), and the certificate check, 41 ms.
- The squarefree decomposition takes about 75 ms, of which 20 ms is its
  certificate check.
- The final `checkDecomp` takes 39 ms.

Both checks are dominated by one product of the two 180-term factors.
`MvPoly` multiplication, at about 1 µs per term product, is therefore the
largest shared cost.

Inputs with repeated factors were a separate gap. There `sqfDecomp` needs a
non-coprime gcd, and the dispatcher's later routes took seconds: `f²g`, with
`f` and `g` dense, trivariate and of degree 2, took 3.6 s.

**Repeated factors.** The dense-EEZ rungs are squarefree, so their
squarefree decomposition only does coprime gcds. The repeated-factor family
(`Repeated<v>e<d>m<multiplicities>`: dense factors of degree `d` in `v`
variables, so `3e2m21` is `f²g`) is the case where it does not. A
phase-timing harness, run outside the registered targets, split `factor?` on
`3e2m21` (3.5 s) as follows:

- Almost all of it is the first gcd, `gcd(f, ∂f) = f`, which is not
  coprime. `intGcd`'s word-prime image is inconclusive, so it called the
  dispatcher, whose route 2 (the heuristic gcd) proposes the right
  candidate in 1.5 ms.
- `checkedCandidate?` then builds the coprimality witness for the two
  cofactors with the PRS certificate. That took 2.5 of the gcd's 3.4 s.
  A route-1 image certificate for the same cofactors at the word-sized
  prime takes 3 ms.
- Route 3 (Brown at primes below 257, each image certified the same way)
  would take 7.9 s on the same pair.

`intGcd` now runs `wordGcdCert?` before the dispatcher. It proposes the
heuristic candidate and certifies it with the image certificate, and
`checkGcd` is the acceptance gate, so `intGcd_eq` still follows from
`gcd_eq_of_checkGcd`. On 4, 2, 2 with multiplicities 2, 1 (`4e2m21`), the
harness then found two further costs:

- Route 2's Kronecker evaluation raises the base to every term's full
  position. It took 55 of the candidate's 60 ms. `kroneckerEval` uses
  Horner's rule over the terms in decreasing position instead (10 ms).
- The two exact divisions by the candidate took about 50 ms, and Yun
  repeated them. The cofactors are now read off the same images,
  `f(ξ) / g(ξ)`, and `intGcdCof` hands the certificate's cofactors to Yun as
  the quotients.

Before and after were measured as adjacent arms, in the order A B B A, with
five repeats per arm and a 60 s cap per call, on the shared host
(`dev-desktop`), pinned to CPU 6 (load average 54–284 during the run). A is
`ad6eabff9` (the rungs alone) and B is `21ab1c486`. Every run is retained,
and every completed run matched FLINT's answer by hash. Records are in
`reports/bench-results/hex-mv-factor-repeated-21ab1c486/` (`run.sh` is the
exact schedule). The FLINT column comes from the adjacent `compare` runs on B.

| rung | A | B | B | A | FLINT | Hex/FLINT |
|---|---:|---:|---:|---:|---:|---:|
| `2e2m21` | 19.4 ms | 2.32 ms | 2.30 ms | 19.4 ms | 0.198 ms | 12× |
| `2e4m21` | 3.17 s | 9.76 ms | 9.75 ms | 3.16 s | 0.562 ms | 17× |
| `3e2m21` | 3.57 s | 11.8 ms | 11.8 ms | 3.52 s | 1.53 ms | 7.7× |
| `3e2m3` | 43.1 ms | 8.60 ms | 8.71 ms | 43.3 ms | 0.882 ms | 9.7× |
| `3e1m123` | 51.1 ms | 7.02 ms | 7.29 ms | 57.5 ms | 0.833 ms | 7.6× |
| `3e3m21` | killed at cap, 5 of 5 | 76.6 ms | 117 ms | killed at cap, 5 of 5 | 2.75 ms | 21× |
| `4e1m21` | 35.3 ms | 4.87 ms | 4.87 ms | 37.3 ms | 0.784 ms | 5.7× |
| `4e1m123` | 2.04 s | 62.3 ms | 62.0 ms | 1.88 s | 3.55 ms | 16× |
| `4e2m21` | killed at cap, 5 of 5 | 129 ms | 128 ms | killed at cap, 5 of 5 | 6.69 ms | 19× |
| `intSqfDecomp`, `3e2m21` | 4.04 s | 12.3 ms | 12.9 ms | 4.29 s | | |

The Hex/FLINT ratio uses the `compare` medians (for `3e3m21`, 57.6 ms). The
hex-mv-gcd rungs time `intGcd(p, ∂₀p)` against `fmpz_mpoly_gcd`:

| rung | A | B | B | A | FLINT | Hex/FLINT |
|---|---:|---:|---:|---:|---:|---:|
| `2e2m21` | 19.5 ms | 1.67 ms | 1.66 ms | 19.1 ms | 0.186 ms | 7.7× |
| `3e2m21` | 4.02 s | 8.05 ms | 8.14 ms | 3.58 s | 1.53 ms | 4.8× |
| `3e2m3` | 36.9 ms | 4.36 ms | 4.53 ms | 50.0 ms | 1.05 ms | 4.0× |
| `3e1m123` | 52.4 ms | 3.67 ms | 3.73 ms | 42.6 ms | 0.676 ms | 5.4× |
| `4e1m21` | 32.7 ms | 3.20 ms | 3.26 ms | 32.5 ms | 0.584 ms | 5.4× |
| `4e2m21` | killed at cap, 5 of 5 | 83.5 ms | 83.4 ms | killed at cap, 5 of 5 | 7.86 ms | 11× |

The dense-EEZ and phase rungs, and every other registered hex-mv-factor and
hex-mv-hensel rung, ran in the same A B B A order. None got slower: every
B/A ratio of the two-run means is between 0.70 and 1.09, and the dense-EEZ
and phase medians agree within the run-to-run spread. The public `gcd` over
`Int` still runs the dispatcher, so `gcd(p, ∂₀p)` on `3e2m21` still takes
about 3.4 s there.

On `4e2m21`, `intGcd` on `(f, ∂f)` now takes about 90 ms. Most of that is
`MvPoly` multiplication in `checkGcd`'s two product identities (about
35 ms), then the word-prime probes and the candidate.

**Other families.** These are representative observations: fixed rungs with
time and peak RSS, no timing model, and FLINT as an auxiliary reference only.
Measured at `56fddeba3` in the same run as the target table
(`reports/bench-results/hex-mv-factor-56fddeba3/phase4/`). Rungs with a FLINT
arm take both columns from their `orient-*` `compare` group, each of which
agreed, except the default recombination row, whose Hex time is from the
shells-versus-default group and whose ratio is therefore across two
invocations; the others are from `factor-all.txt` (one child per target, five
repeats, three on the smoke registrations). Ratios here are raw, Hex median over FLINT median. Peak RSS is
75–76 MB on every rung, which is the process baseline.

| family | rungs | Hex | FLINT | raw ratio |
|---|---|---|---|---:|
| nonconstant leading coefficient | 2 / 3 variables | 2.77, 5.45 ms | 0.515 ms (3 variables) | 10.6× |
| factor count | `r` = 2, 4, 6, 8 | 0.343, 1.20, 2.34, 4.52 ms | 0.332 ms (r = 8) | 13.6× |
| recombination stress, `primePoints := 0` | 1, 2, 3 spurious-split factors | 0.174, 22.6, 83.2 ms | 0.334 ms (3) | 249× |
| recombination stress, default configuration | 3 spurious-split factors | 2.47 ms | 0.334 ms | 7.4× |
| point difficulty | non-squarefree small images | 3.01 ms | 0.144 ms | 20.9× |
| coefficient size | scale `2^16`, `2^64`, `2^256` | 3.57, 7.87, 21.4 ms | — | — |
| sparse target | `k` = 4, 8 | 1.60, 3.96 ms | 0.050 ms (k = 8) | 78× |
| dense-EEZ phases | `intSqfDecomp` 3, 2, 2; `splitAt` 3, 2, 2 and 4, 2, 2 | 0.198; 2.06, 8.63 ms | — | — |
| repeated-factor phase | `intSqfDecomp` on `3e2m21` | 2.55 ms | — | — |

Dispositions:

- **Coefficient size.** The SPEC's one claim here is that times grow with
  `l²` and not faster. The rungs scale every non-leading coefficient by
  `2^16`, `2^64` and `2^256`, so the coefficient width, and with it `l`,
  grows about 16-fold across them; the time grows ×6.0, an exponent of 0.65.
  This is consistent with the bound over the sampled range only; wider
  coefficients are not measured.
- **Recombination stress.** Against FLINT this is a descriptive
  auxiliary-reference verdict (249×). The Hex-internal gap, 82 ms with
  `primePoints := 0` against 2.44 ms at the default on the same input, is
  attributed by phase rungs that time the first `splitAt` call through the
  public entry points it runs (`runRecomb*` phase rungs in
  `bench/HexMvFactor/Bench.lean`; records in
  `reports/bench-results/hex-mv-factor-9f49d1363/phases/`, CPU 184, clean tree):

  | phase of the first `splitAt` | `primePoints := 0` | default |
  |---|---:|---:|
  | scouting (`scoutPoints`) | 0.88 ms | 1.47 ms |
  | full lift at the best probe (`tryLift`) | 35.0 ms, fails | 0.66 ms, succeeds |
  | grouping search (`tryRecombine`) | 44.6 ms | — |
  | whole `splitAt` | 80.9 ms | — |
  | end to end (`factorWith`) | 81.7 ms | 2.44 ms |

  The phases account for the whole call. Without prime points the best shell
  probe has four images for three factors. Its full lift cannot reconstruct,
  and `liftAccepted` retries a failed reconstruction at the next exponent of
  the schedule, up to `cfg.doublings = 6` times (at most seven lifts at
  doubling exponents), while a lift that reconstructs stops at the exponent
  where it does: that is the 35.0 ms against 0.66 ms. The grouping search then
  tries the recombination masks in order until a two-block lift
  reconstructs, so every mask before the successful one pays for a failed
  lift of the same kind: 44.6 ms. The records establish which lifts fail and
  which succeed, not the number of exponents or masks each one used.
  Scouting is about 1%. The cost is therefore the designed price of lifting at a probe with
  spurious image factors, which the default configuration avoids by probing
  prime-coordinate points first; no defect is indicated.
- **Point difficulty.** Descriptive auxiliary-reference verdict, 20.9× FLINT.
  Thirteen of the seventeen shell points have a non-squarefree image by
  construction. Limitation: one input, and the record does not split the
  time between rejected point tests and the lift.
- **Factor count and nonconstant leading coefficient.** Descriptive
  auxiliary-reference verdicts, 13.6× and 10.6× FLINT, within the range of
  the dense-EEZ target rungs; no target in the SPEC.
- **Sparse targets.** 78× FLINT at `k = 8`. This is the recorded gap of the
  dense diophantine route on sparse input: no sparse route is specified, and
  the SPEC scopes FLINT to orientation here.
- **Phase attribution.** In the same sweep dense 3, 2, 2 takes 2.44 ms in
  total, of which the squarefree decomposition is 0.198 ms and `splitAt`
  2.06 ms, so the EEZ split, not the squarefree step, is the dense-EEZ cost;
  the image certificate in `intSqfDecomp` (above) is what moved the
  squarefree share.

There is no FLINT coefficient-size arm, because python-flint 0.9.0's
`fmpz_mpoly.factor` raises `OverflowError` in its factor-sort key for
coefficients wider than a C `long`.

**Main-variable choice.** Two rungs force the main variable through
`factorQueue`, one at each candidate. In their paired `compare` group the
larger-degree `x` takes 1.69 ms and the smaller-degree `y` takes 1.05 ms. The rule (constant leading
coefficient, then fewer leading-coefficient terms, then larger degree) picks
`x`, the slower of the two; the full `factor?` call takes 1.82 ms. The 1.6×
gap is recorded, not a defect: the rule is a heuristic the SPEC asks to be
measured, and the two forced rungs agree on the answer.

**Irreducible inputs.** When an irreducible image exists, the image route
costs 0.331 ms with `kronecker` off and 0.330 ms with it on. For
`x² − y(y²−1)(y²−4)x − 1`, every scouted image splits:

- With `kronecker` off, the producer returns no certificate after 0.038 ms.
- With `kronecker` on, it certifies by substitution after 0.601 ms.

The gap between the two routes is therefore 16× on this input.

**Point difficulty.** The input's leading coefficient factors into small
linear factors, and that design fails at every point with |a| ≤ 8. Wang's
distinct-prime-divisor condition rules each such point out, and the search
reports a point failure after 17 attempts. The registered rung therefore uses
non-squarefree small images instead.

**Regression check.** No benchmark baseline has been tagged, so the Phase 6
check compares the most recent committed baseline, `56fddeba3`, with
`1990090a7`, the Phase 6 code head. The `ABBA` run in
[`hex-mv-factor-phase6-comparison`](bench-results/hex-mv-factor-phase6-comparison/run.sh)
times both binaries in adjacent arms on CPU 175, as recorded in
[meta.txt](bench-results/hex-mv-factor-phase6-comparison/meta.txt), on the 45
registrations that both binaries have. The six `runRecomb*3` registrations added
after `56fddeba3` are
[listed](bench-results/hex-mv-factor-phase6-comparison/registrations-B-only.txt)
but not timed. Every result hash agrees. No registration is slower than 1.04×
([table](bench-results/hex-mv-factor-phase6-comparison/table.md)). The largest
ratios are `runSparse8` at 1.033×, `runRepeatedSqf3e2m21` at 1.019× and
`runIrredImageOn` at 1.011×. Most registrations are faster, down to 0.62× on the
dense four-variable rungs. Between the two commits, main also changed the
modular product test (#11884) and the lift's degree bounds (#11886).

Dense 4, 2, 3 against FLINT, with both call orders at each revision: at A,
Hex takes 50.89 and 50.52 ms and FLINT 2.148 and 2.149 ms, a ratio of 23.5–23.7×.
At B, Hex takes 32.72 and 33.30 ms and FLINT 2.156 and 2.169 ms, a ratio of
15.2–15.4×. The request overhead is 20.8 µs (A) and 20.7 µs (B). The ratio is
now about 39% under the 25× target, compared with 2.6–3.5% under it at the
watch item above.

**Watch items.** Two inputs outside the registered families are slow:

- `y² − z^900` has degree two in `y`, so the degree-one exit in `splitAt` does
  not apply. The main-variable rule's degree tie-break selects `z`, and the
  search takes 35.0 s to return both factors, compared with 0.1 ms for FLINT.
  Issue #12002 proposes an A/B comparison of that tie-break across the
  benchmark. `y − z^900` itself now takes 1 ms (previously more than 120 s).
- `z^900 + 1` compresses to arity one, so its cost is a single `ZPoly.factorize`
  of `x^900 + 1`. That call does not finish within 900 s; FLINT takes 169 ms.
  This belongs to HexBerlekampZassenhaus and is tracked as #12003.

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
