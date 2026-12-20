# HexMvGcd Performance Report

## Bench Targets

The Mathlib-free suite is registered in `bench/HexMvGcd/Bench.lean`, with the
route-mode targets in `bench/HexMvGcd/Matrix.lean`, matched external cases in
`bench/HexMvGcd/Comparators.lean`, and sampling handles in
`bench/HexMvGcd/Profile.lean`. Input construction is outside every timed
region. Each timed arm forces a structural checksum or returns a canonical
term list whose complete hash is checked by lean-bench.

The following registrations select **mode 1**, with the independently derived
family models adjacent to their registrations:

| target | operation | declared model |
|---|---|---|
| `runMonoContent` | monomial content of an `n`-term support | `n` |
| `runContent` | coefficient content | `n` |
| `runPrimPart` | primitive part | `n` |
| `runScalarContent` | scalar content | `n` |
| `runPolyNormalize` | canonical unit normalization | `n` |
| `runPolyIsUnit` | unit recognition plus support-size observation | `n` |
| `runToUnivariate` | recursive-view construction | `n * log2 (n + 1)` |
| `runCofactor` | exact division by a three-term divisor | `n * n` |

The route-dependent operations select **mode 3**. `maxSecondsPerCall` remains
only a child-process safety cap. Each timed function separately measures its
body with `IO.monoNanosNow` and raises an explicit budget-overrun error on a
ceiling violation; expected hashes independently enforce the result.

| target | operation / canonical hard input | body budget |
|---|---|---:|
| `runContentInFixed` | recursive named content, `prepPublic 2` | 10 ms |
| `runPrimPartInFixed` | recursive primitive part, `prepPublic 2` | 15 ms |
| `runGcdFixed` | public integer gcd, `prepPublic 2` | 30 ms |
| `runCofactorsFixed` | public cofactor pair, `prepPublic 2` | 60 ms |
| `runIsCoprimeFixed` | exact coprimality decision, `prepPublic 2` | 35 ms |
| `runGcdListFixed` | three-input gcd fold, `prepPublic 2` | 60 ms |
| `runLcmFixed` | gcd plus reconstructed product, `prepPublic 2` | 35 ms |
| `runSqfDecompFixed` | Yun decomposition, `prepPublic 2` | 1 s |
| `runRadicalFixed` | derivative gcd fold, `prepPublic 2` | 1 s |
| `runIsSquarefreeFixed` | derivative coprimality decision, `prepPublic 2` | 1 s |
| `Matrix.runDenseCoprime8` | genuine route-1 dense arity-8 pair | 100 ms |
| `Matrix.runSparseCoprime8` | genuine route-1 sparse arity-8 degree-128 pair | 100 ms |
| `Matrix.runDenseGcd5d5` | Brown interpolation, arity 5 / degree 5 | 50 s |
| `Matrix.runSparseStress5d16` | complete public sparse-gap gcd | 4 s |
| `Matrix.runSparseStress8d16` | the same in arity 8 | 1 s |
| `Matrix.runSparseStress12d16` | the same in arity 12 | 2 s |
| `runSwell5` | degree-5 extended PRS | 10 ms |
| `Matrix.runRationalGcd5d5` | rational lift, arity 5 / degree 5 | 10 s |
| `Matrix.runSquarefree3m1to5` | Yun levels 1 through 5 in arity 3 | 8 s |

Each family above also has a second canonical size, registered with an
expected hash and only the child-process safety cap: the public operations
and `runSwell3` on `prepPublic 6` and degree 3, `Matrix.runDenseGcd4d5`,
`Matrix.runSparseStress5d64`, `Matrix.runRationalGcd4d5` and
`Matrix.runSquarefree3m1to3`. The dense and rational families also have a
degree axis at arity 3, `Matrix.runDenseGcd3d{5,10,20}` and
`Matrix.runRationalGcd3d{5,10,20}`, and the squarefree family the pattern
`2,3,5,7` in five variables, `Matrix.runSquarefree5m2357`. Route 1 has genuine route-1 pairs at arities 2,
4 and 6, dense and sparse degree 128 (`Matrix.runRoute{Dense,Sparse}{2,4,6}`),
and a sparse arity-8 pair at degree 32 (`Matrix.runRouteSparse8d32`). Every
route-1 pair has a `…Ref` arm timing its operation bound (see
[Representative observations](#representative-observations)).

The ordered-rule attempts rule out stronger modes operation by operation:

- The SPEC gives `contentIn`, the dispatcher, Brown, rational lifting, Yun,
  and the PRS fallback in probe counts. It explicitly omits each probe's
  image-gcd, interpolation, CRT, coefficient, and replay costs, so those counts
  do not derive a tight wall model.
- The old coprime arity schedule was not a route-1 experiment: both constructors
  returned `(f, f + 1)`, and the one-step-remainder prepass discharged every
  case before route 1. The replacement canonical inputs are lazily checked
  after structural reduction to bypass that prepass, produce a checker-accepted
  route-1 certificate, and restore it to the original pair before the timed
  public `gcd` call.
- The attempted dense integer shapes `3d5, 3d10, 3d20, 4d5, 5d5`, rational
  analogues, sparse degree/arity endpoints, squarefree multiplicity patterns,
  and PRS degrees all change several independent costs at once. They cannot
  support a one-parameter declaration read off their timings. In particular,
  the old degree-4096 sparse rows returned zero after one bounded Brown image;
  they measured a decline protocol rather than a completed gcd and are removed.
- Mode 2 is unavailable for every one of these targets: neither the SPEC nor a
  cited published result bounds the complete implementation phase which the
  profiles show dominating. A probe-count citation for work below the image gcd
  or PRS would not meet the dominant-phase rule.

Consequently, asymptotic regression detection has been given up for each
mode-3 operation in favor of its canonical absolute ceiling. The attempted
grids still cover the declared arity, degree, and multiplicity ranges; mode 3
retains the hardest completed point observed in each family rather than
misrepresenting that multi-axis grid as a scalar model. The exception is the
old sparse degree-4096 decline, which remains attempt evidence only; the
canonical sparse gate instead completes the advertised public gcd.

The existing FLINT and Singular values do not supply meaningful ceilings:
both tools dispatch to tuned and sparse algorithms outside this SPEC, and the
old coprime comparator endpoints exercise Hex's one-step-remainder prepass
rather than its modular route. Their rows therefore remain informational
semantic and process-protocol anchors. Measured native baselines plus stated
margins are the applicable mode-3 fallback.

The fixed `runDivExactFixed`, `runCoprimeFamilyFixed`, `runDenseFixed`,
`runSparseFixed`, `runRationalFixed`, and `runSquarefreeFixed` rows are limited
expected-hash smoke anchors. The FLINT/Singular registrations are comparator
and process-protocol anchors. None of those rows is used as performance
coverage.

Every external-comparator family has two matched endpoints and three arms:
Hex, **FLINT fmpz_mpoly and fmpq_mpoly via python-flint**, and
**Singular gcd, quotient, and factorize**. All 48 registrations pin the same
semantic hash per endpoint. Integer and rational GCD, exact division, and squarefree
decomposition therefore compare like outputs even where the systems choose
different algorithms.

## Verdicts

The scientific runs used commit `986822afd75dd5968eca037cb59ce270e3490ce3`
on `hex-build` (AMD EPYC 9R14, x86-64 Linux), Lean `4.37.0-rc2`, and
lean-bench `0.1.0`, one leased CPU, load average 417 to 513. Its exports record
`git_dirty = true` for untracked run scripts only. The script, logs and
exports are in [`hex-mv-gcd-986822afd/phase4`](bench-results/hex-mv-gcd-986822afd/phase4/run.sh).
The parametric command was:

```sh
.lake/build/bin/hexmvgcd_bench run \
  Hex.MvGcdBench.runMonoContent Hex.MvGcdBench.runContent \
  Hex.MvGcdBench.runPrimPart Hex.MvGcdBench.runScalarContent \
  Hex.MvGcdBench.runPolyNormalize Hex.MvGcdBench.runPolyIsUnit \
  Hex.MvGcdBench.runToUnivariate Hex.MvGcdBench.runCofactor \
  --outer-trials 3 --export-file gcd-parametric.json
```

The export has SHA-256 `00ec2471dadfb0807505046721f4e1d358d018a65cf45141be0acbd3459977ad`. Every target is
consistent with its declared complexity, and every successful rung has a
stable result hash.

| target | successful rungs | first → last median | residual slope β | normalized cost | verdict |
|---|---:|---:|---:|---:|---|
| `runMonoContent` | 1,024…32,768 | 0.047928 → 1.509290 ms | −0.010 | 44.728…47.588 | consistent |
| `runContent` | 1,024…32,768 | 0.115609 → 3.720545 ms | −0.000 | 112.900…113.663 | consistent |
| `runPrimPart` | 1,024…32,768 | 0.162436 → 5.246258 ms | +0.005 | 157.775…160.103 | consistent |
| `runScalarContent` | 1,024…32,768 | 0.115860 → 3.716386 ms | +0.002 | 112.361…113.415 | consistent |
| `runPolyNormalize` | 1,024…32,768 | 0.123608 → 4.038675 ms | +0.005 | 120.711…123.286 | consistent |
| `runPolyIsUnit` | 1,024…32,768 | 0.005919 → 0.207090 ms | +0.008 | 5.781…6.372 | consistent |
| `runToUnivariate` | 1,024…32,768 | 0.089697 → 2.932240 ms | −0.096 | 5.966…8.759 | consistent |
| `runCofactor` | 16…128 | 0.159455 → 9.549793 ms | −0.033 | 564.058…622.870 | consistent |

`runCofactor`'s exact division is Monagan–Pearce heap division, which costs
`O(t_q · t_g · log t_g)`. The quotient has `(n + 1)²` terms and the divisor
three, so the heap holds at most two entries and the cost is quadratic.

The earlier exports remain the attempted-schedule records:
`hex-mv-gcd-parametric-9f668741-chungus2.json` and the 31-row
`hex-mv-gcd-native-9f668741-chungus2.json` (SHA-256
`db83de71181514f5d1753f063ddc00a4f14fa744bfe6ac22369faf6777b328dd`), whose
timings record the mode-selection attempts summarized above and are not
performance verdicts. The old bounded sparse probes there returned zero after
a single Brown image; because they did not complete the advertised gcd
operation, the suite does not register them.

Two completed runs at earlier heads are retained and superseded by this one,
because main has since changed the multiplication and division they rely on:
[`hex-mv-gcd-1cb1d88f8/phase4`](bench-results/hex-mv-gcd-1cb1d88f8/phase4/run.sh),
the previous Phase 4 run, and
[`hex-mv-gcd-527671c27/mode3`](bench-results/hex-mv-gcd-527671c27/mode3/run.sh),
the first run of the second sizes and route-1 arms.

The mode-3 export, from the same run, is `gcd-mode3.json`, SHA-256
`ffddc91fb72e7d4edca04760c8daef1f2eb7dfa3d3fbafbf0dafb3eb6b5f22d2`. It holds
every fixed-budget registration of `hexmvgcd_bench`. All 58 registrations
completed with agreeing repeat hashes, and all 50 expected hashes matched (the
eight `Eval`, `Prepass`, `Proposal` and `Check` arms pin none). The first-size
rows:

| target | median | body budget |
|---|---:|---:|
| `runContentInFixed` | 1.014 ms | 10 ms |
| `runPrimPartInFixed` | 1.061 ms | 15 ms |
| `runGcdFixed` | 0.5392 ms | 30 ms |
| `runCofactorsFixed` | 0.5189 ms | 60 ms |
| `runIsCoprimeFixed` | 0.5139 ms | 35 ms |
| `runGcdListFixed` | 0.8037 ms | 60 ms |
| `runLcmFixed` | 0.5359 ms | 35 ms |
| `runSqfDecompFixed` | 6.174 ms | 1 s |
| `runRadicalFixed` | 4.227 ms | 1 s |
| `runIsSquarefreeFixed` | 4.045 ms | 1 s |
| `Matrix.runDenseCoprime8` | 4.306 ms | 100 ms |
| `Matrix.runSparseCoprime8` | 0.5549 ms | 100 ms |
| `Matrix.runDenseGcd5d5` | 1386 ms | 50 s |
| `Matrix.runSparseStress5d16` | 7.917 ms | 4 s |
| `Matrix.runSparseStress8d16` | 42.06 ms | 1 s |
| `Matrix.runSparseStress12d16` | 243.3 ms | 2 s |
| `runSwell5` | 0.5284 ms | 10 ms |
| `Matrix.runRationalGcd5d5` | 393.6 ms | 10 s |
| `Matrix.runSquarefree3m1to5` | 248.1 ms | 8 s |

The table reports lean-bench's whole-runner medians. Input preparation occurs
before the internal body stopwatch, so these values conservatively include
small runner overhead while the named ceiling applies only to the operation.

## Representative observations

No independently derived wall model or cited upper bound covers these
operations (see [Bench Targets](#bench-targets)), so each mode-3 family is
recorded at two sizes against the source operation bound, per
SPEC/benchmarking.md. The SPEC's complexity table gives probe counts and omits
per-probe cost; the bounds below multiply each count by the cost of one probe
from the source: evaluating a `t`-term input to a univariate image is
`O(n · t)` coefficient operations, and a univariate image gcd at degree `d` is
`O(d²)`. These bounds establish no scaling law; growth beyond them would be a
finding.

The record is `gcd-mode3.json` of
[`hex-mv-gcd-986822afd/phase4`](bench-results/hex-mv-gcd-986822afd/phase4/run.sh),
described under [Verdicts](#verdicts). Peak RSS is the largest over the
repeats, in decimal megabytes; the process baseline of the runner is about
70 MB.

### Route 1

Route 1's operation bound is the probe it runs: for each of the `n`
variables, one univariate image of each input and the gcd of the two images,
the `n` input evaluations plus the `n` image gcds at degree `d`. The `…Ref`
arms run exactly that, `probeVars` at the first word prime from seed `0`. The
proposal and the check each perform this work once, so a route-1 `gcd` is
bounded by about twice the arm plus the structural reduction, the declined
one-step-remainder prepass and the scalar Bézout weights.

| pair | `gcd` | operation bound | `gcd` / bound |
|---|---:|---:|---:|
| dense, arity 2 | 26.77 µs | 5.275 µs | 5.1× |
| dense, arity 4 | 127.8 µs | 33.76 µs | 3.8× |
| dense, arity 6 | 724.7 µs | 202.8 µs | 3.6× |
| dense, arity 8 | 4.306 ms | 1.267 ms | 3.4× |
| sparse degree 128, arity 2 | 117.4 µs | 48.38 µs | 2.4× |
| sparse degree 128, arity 4 | 236.9 µs | 99.16 µs | 2.4× |
| sparse degree 128, arity 6 | 363.0 µs | 159.1 µs | 2.3× |
| sparse degree 128, arity 8 | 554.9 µs | 256.0 µs | 2.2× |
| sparse degree 32, arity 8 | 323.7 µs | 154.3 µs | 2.1× |

The sparse pairs sit at about twice the bound at every arity and both
degrees: the proposal (327.6 µs at arity 8) and the check (202.7 µs) each
cost about one bound. The dense pairs add the prepass (609.0 µs at arity 8)
and the structural reduction over many terms, 3.4× to 3.8× from arity 4 up.
At arity 2 the whole call is 27 µs, and the phase arms, registered at
arity 8 only, do not attribute it; the bound itself is 5 µs there. No
interpolation runs in any of them. Peak RSS stays at the 70 MB baseline.

Every route-1 pair is a small multiple of the operation bound: 2.1× to 2.4×
for the sparse pairs, 3.4× to 3.8× for the dense pairs from arity 4 up, and
5.1× for the dense arity-2 pair, the largest ratio, where the bound itself is
5 µs.

The bound has two limits. It assumes the first point of every probe is
lucky; an unlucky point costs another probe of the same size, up to eight per
variable. And it counts the probe at one prime, as route 1 does at word-sized
primes; below `2^16` a missed attempt falls back to the content-fold
certificate, which the bound does not cover.

### Other families

| family | sizes | time | peak RSS | time ratio | bound ratio |
|---|---|---:|---:|---:|---:|
| `contentIn` | `prepPublic 2` → `6` | 1.014 → 3.372 ms | 70.5 → 70.5 MB | 3.3× | 13× |
| `primPartIn` | `prepPublic 2` → `6` | 1.061 → 3.443 ms | 70.2 → 70.6 MB | 3.2× | 13× |
| `gcd` | `prepPublic 2` → `6` | 0.539 → 2.114 ms | 70.5 → 70.6 MB | 3.9× | 17× |
| `cofactors` | `prepPublic 2` → `6` | 0.519 → 2.135 ms | 70.4 → 70.4 MB | 4.1× | 17× |
| `isCoprime` | `prepPublic 2` → `6` | 0.514 → 2.123 ms | 70.5 → 70.5 MB | 4.1× | 17× |
| `gcdList` | `prepPublic 2` → `6` | 0.804 → 3.549 ms | 70.6 → 70.6 MB | 4.4× | 17× |
| `lcm` | `prepPublic 2` → `6` | 0.536 → 2.186 ms | 70.3 → 70.2 MB | 4.1× | 17× |
| `sqfDecomp` | `prepPublic 2` → `6` | 6.174 → 55.20 ms | 70.6 → 72.6 MB | 8.9× | 24× |
| `radical` | `prepPublic 2` → `6` | 4.227 → 48.03 ms | 70.2 → 72.6 MB | 11× | 24× |
| `isSquarefree` | `prepPublic 2` → `6` | 4.045 → 41.56 ms | 70.3 → 70.8 MB | 10× | 24× |
| Brown dense gcd | arity 4 → 5, degree 5 | 132.5 → 1386 ms | 74.5 → 87.7 MB | 10× | 61× |
| sparse stress | arity 5, degree 16 → 64 | 7.917 → 37.82 ms | 70.5 → 70.5 MB | 4.8× | 35× |
| Brown dense gcd | arity 3, degree 5 → 10 → 20 | 13.64 → 51.98 → 483.8 ms | 72.6 → 74.4 → 81.9 MB | 3.8×, 35× | 22×, 790× |
| rational gcd | arity 4 → 5, degree 5 | 58.72 → 393.6 ms | 74.6 → 107.5 MB | 6.7× | 61× |
| rational gcd | arity 3, degree 5 → 10 → 20 | 8.185 → 47.56 → 343.6 ms | 70.7 → 74.6 → 88.9 MB | 5.8×, 42× | 22×, 790× |
| squarefree | arity 3, `1..3` → `1..5` | 5.317 → 248.1 ms | 70.5 → 73.3 MB | 47× | 230× |
| swell | degree 3 → 5 | 0.358 → 0.528 ms | 70.4 → 70.4 MB | 1.5× | 3.6× |

The arity-3 degree rows are the endpoint record
[`hex-mv-gcd-e6ab80c1e/endpoints`](bench-results/hex-mv-gcd-e6ab80c1e/endpoints/run.sh)
(`endpoints.json`, SHA-256
`bc56398699a4a6f4d9e1ed8e094fde2cd561c50f4a8133bb4fecd558f31a33c0`, one leased
CPU, load average 441 to 445), built from this change's bench sources; it
changes no library source from `986822afd`. All seven registrations matched
their expected hashes. The same record holds the squarefree pattern `2,3,5,7`
in five variables on `squarefreeStress5`, whose factors each involve one or
two variables: 33.82 ms, 73.0 MB. The pattern on four linear factors that
each involve all five variables, a product of degree 17 in every variable,
was killed at the 60 s cap in all three repeats
([`hex-mv-gcd-5ed7491a8/endpoints`](bench-results/hex-mv-gcd-5ed7491a8/endpoints/run.sh));
that shape is outside what the suite can run within its caps, and the
registration uses the sparser one.

The sparse-stress family also has arities 8 and 12 at degree 16 (42.06 ms and
243.3 ms, 70.4 and 70.5 MB). The bound ratios come from the operand inventory of
each family and the source bound of the route that settles it:

- `prepPublic k` multiplies the common factor `x + y + 1` by two bivariate
  cofactors of degree `k` in each variable, so the gcd inputs have degree
  `d = k + 1` and dense size `D = (d + 1)²`: `d = 3`, `D = 16` at `k = 2` and
  `d = 7`, `D = 64` at `k = 6`. The dispatcher's gcd is bounded by route 3,
  `O(D)` images, each an `O(n · D)` evaluation and an `O(d²)` gcd, so
  `O(D · (n · D + d²))`: 656 → 11,328, about 17×. `cofactors`, `isCoprime`
  and `lcm` add the exact divisions or the product that rebuilds the
  cofactors, and `gcdList` folds a third input, `input.product`, of degree
  `3k + 3`; the bound counts the gcd on the pair only.
- `contentIn`, `primPartIn` and the squarefree operations act on the
  product `common³ · left² · right`, of degree `3k + 3` = 9 and 21 in each
  variable. `contentIn` takes `d` recursive gcds on univariate coefficients
  of degree at most `d`, `O(d · d²)`, so `(21/9)³ ≈ 13`. `primPartIn` does
  the same and then divides each coefficient exactly by the content; that
  division, a multivariate `divExact?`, is not counted.
  The squarefree operations take `O(n · M)` gcds with `M` fixed, each
  bounded by route 3 at dense size `(d + 1)²` = 100 and 484: about 24×.
- `denseGcd n 5` multiplies a degree-5 box in every variable by a linear
  common factor, and the right input by `x₀` once more: degree 6, and 7 in
  `x₀`, so `D = 8 · 7ⁿ⁻¹`, with `t ≤ D` terms. Brown takes
  `O(D)` images, each an `O(n · t)` evaluation and an `O(d²)` gcd, so the
  bound grows as `D² · n`: `7² · 5/4 ≈ 61` from arity 4 to 5. The rational
  family is the same shape over `ℚ`, plus a linear denominator scan. At
  arity 3 and cofactor degree 5, 10 and 20, `D` = 392, 1,872 and 11,132, and
  `D · (n · D + d²)` with `d` the largest degree, 7, 12 and 22, grows 22×
  and 790×.
- `sparseGapGcd 5 d` has a fixed number of terms, with maximum degree 21 and
  69 in a variable at `d` = 16 and 64. Zippel takes `O(n · deg · T)` image
  gcds, each an evaluation of the fixed terms and an `O(deg²)` gcd, so the
  count grows at most as `deg³`, `(69/21)³ ≈ 35.5`. The evaluation's
  exponentiation and image-array initialization also grow with `deg` and are
  not counted.
- `squarefreeShape 3 [1, …, M]` is a product of linear factors of total
  degree `M(M + 1)/2`, 6 and 15. Yun takes `O(n · M)` gcds, each bounded by
  route 3 at dense size `(deg + 1)³` and image degree `deg`,
  `O(D · (n · D + deg²))`: `5/3 · 51,253,248 / 365,295 ≈ 230`.
- `swellGcd d` is bivariate, of degree `d + 1` and `d + 2` in `x₀`, the
  variable route 4's subresultant chain runs in, over `ℤ[x₁]`. `prsCert`
  runs that chain on the pair and a second one on the cofactor pair for the
  coprimality certificate. The operand inventory
  ([`hex-mv-gcd-swell-inventory/prs.py`](bench-results/hex-mv-gcd-swell-inventory/prs.py),
  output in `prs.txt`) computes both chains: four polynomials each, the first
  remainder already of `x₀`-degree 2 (1 for the cofactors), and the last
  remainder of `x₁`-degree 5 → 7 with 9 → 13 digits (4 → 6 and 7 → 10 for the
  cofactors). A dense schoolbook reference score of the script's own
  pseudo-division, which charges each coefficient product in `ℤ[x₁]` at
  terms × terms × digits × digits, including the multiply-back of each exact
  division, gives 17,137 → 62,212, 3.6×. It is a reference count of that
  implementation, not of the Lean pseudo-division, which forms quotient and
  remainder coefficients directly.

Every bound ratio above is a probe-count proxy: the source's probe count times
the cost of one image evaluation and one image gcd, omitting the work each
item names. Every family with such a proxy has an observed ratio below it, and
memory stays within 38 MB of the process baseline at both sizes. The
limits: the dispatcher may settle a pair by route 2 or route 4 instead of
route 3, and the bound covers the route-3 cost only. The swell score counts
the two chains' pseudo-remainders and exact divisions as the reference script
performs them, not the Bézout
cofactor updates that use the same quotients, the contents and primitive
parts around the chains, or the certificate's exact divisions. And the bounds count probes at the first prime, not
the additional primes Brown and Zippel take when coefficients outgrow one
word.

## Route-1 probe certificate

Route 1 certifies coprimality with one image probe per variable and a scalar
Bézout identity on the coefficients (see the SPEC's route-1 section). The
paired run compares A = `749797ca5`, whose route 1 recursed through
content-fold splits, with PRS certificates for fold steps its images could
not settle, against B, the same tree with the probe certificate. A's proposal
also replayed its certificate before the dispatcher's own replay; B replays
once, in the dispatcher. Both binaries were built from the bench sources of
this change with the earlier 2 s and 4 s body ceilings and no `8d16` or
`12d16` expected hash; the 100 ms, 1 s and 2 s ceilings and those hashes were
set from B's results here. Neither binary has the
Zippel prime-supply change, so the sparse-stress rows include its prime
generation. The arms ran
adjacent, in `AB` then `BA` order, pinned to one automatically selected CPU of
the shared host (load average 135 to 197 during the run). Data, scripts and
host notes are in `bench-results/hex-mv-gcd-749797ca5/route1-probes/`. The
FLINT arms in `run.sh` had no interpreter and recorded no result, which is
why each runner exited `1`; every other row completed, and its result hash
agrees between A and B. Medians in ms:

| target | A (AB / BA) | B (AB / BA) | A / B |
|---|---:|---:|---:|
| `Matrix.runDenseCoprime8` | 206.2 / 340.6 | 15.4 / 15.7 | 17.6× |
| `Matrix.runSparseCoprime8` | 61.8 / 96.9 | 9.14 / 8.88 | 8.8× |
| `Matrix.runDenseCoprime8Proposal` | 187.1 / 326.9 | 3.07 / 3.17 | 82× |
| `Matrix.runSparseCoprime8Proposal` | 36.3 / 56.4 | 1.57 / 1.58 | 29× |
| `Matrix.runDenseCoprime8Check` | 4.80 / 15.1 | 10.9 / 11.2 | 0.90× |
| `Matrix.runSparseCoprime8Check` | 11.9 / 21.9 | 7.44 / 7.53 | 2.3× |
| `Matrix.runDenseCoprime8Eval` | 9.72 / 20.0 | 8.86 / 9.41 | 1.6× |
| `Matrix.runSparseCoprime8Eval` | 2.89 / 3.03 | 2.99 / 2.92 | 1.0× |
| `ComparatorCases.runLeanCoprimeRouteDense8` | 215.3 / 353.9 | 15.4 / 15.6 | 18× |
| `ComparatorCases.runLeanCoprimeRouteSparse8` | 56.4 / 102.1 | 8.94 / 9.17 | 8.8× |
| `Matrix.runSparseStress5d16` | 108.2 / 149.6 | 74.3 / 74.3 | 1.7× |
| `Matrix.runSparseStress8d16` | 232.1 / 332.7 | 109.6 / 111.0 | 2.6× |
| `Matrix.runSparseStress12d16` | 2018 / 3034 | 320.6 / 337.4 | 7.7× |
| `Matrix.runSquarefree3m1to5` | 378.9 / 650.1 | 284.5 / 303.8 | 1.7× |
| `runIsCoprimeFixed` | 1.50 / 1.66 | 0.787 / 0.792 | 2.0× |
| `runSparseFixed` | 16.1 / 26.3 | 4.29 / 4.64 | 4.8× |

The `Eval` arms run identical code in both binaries and set the SPEC's
reference cost: one univariate image of each input per variable. B's route-1
calls are 1.7× (dense) and 3.1× (sparse) that cost. The checker's replay
dominates what remains: its `imageAt` builds the recursive view and evaluates
it, where the producer evaluates term by term. The A arms ran slower in the
`BA` slot throughout, including the unchanged `Eval` arms, so the A/B column
uses the sum of both slots.

FLINT's `fmpz_mpoly.gcd` on the same pairs (`flint.sh`, run once from B with
python-flint 0.9.0) takes 2.056 ms dense and 0.144 ms sparse. B's matched
`ComparatorCases` arms are 7.5× and 63× FLINT; the next section removes most
of the replay cost.

## Route-1 checker

The probe certificate's replay recomputed each image through recursive
views, which expand every exponent of every variable densely, and checked
the image Bézout identity by two `FpPoly` products. The checker now compiles
`imageAt` to `imageTerms`, a term-by-term evaluation proved equal by
`imageAt_eq_imageTerms`; compares each image's size with the view size read
off the terms; and requires the image gcd to be a nonzero constant, so the
certificate carries only the points. The paired run compares A = `bdfeb644e`
with B, the same tree with these changes, on the same bench sources, adjacent
in `AB` then `BA` order on one automatically selected CPU of the shared host
(load average 200 to 213). Data and the script are in
`bench-results/hex-mv-gcd-bdfeb644e/image-terms/`; every result hash agrees
between A and B and every expected hash matched. Medians in ms:

| target | A (AB / BA) | B (AB / BA) | A / B |
|---|---:|---:|---:|
| `Matrix.runDenseCoprime8` | 19.92 / 18.16 | 7.137 / 6.924 | 2.7× |
| `Matrix.runSparseCoprime8` | 10.56 / 10.45 | 0.6575 / 0.6358 | 16× |
| `Matrix.runDenseCoprime8Proposal` | 3.744 / 3.811 | 3.615 / 3.616 | 1.0× |
| `Matrix.runSparseCoprime8Proposal` | 1.839 / 1.800 | 0.4117 / 0.3965 | 4.5× |
| `Matrix.runDenseCoprime8Check` | 13.42 / 13.33 | 1.870 / 1.844 | 7.2× |
| `Matrix.runSparseCoprime8Check` | 9.035 / 8.912 | 0.2432 / 0.2443 | 37× |
| `Matrix.runDenseCoprime8Eval` | 9.675 / 11.46 | 1.547 / 1.447 | 7.1× |
| `Matrix.runSparseCoprime8Eval` | 3.342 / 3.457 | 0.06473 / 0.06374 | 53× |
| `ComparatorCases.runLeanCoprimeRouteDense8` | 18.27 / 17.51 | 7.288 / 7.401 | 2.4× |
| `ComparatorCases.runLeanCoprimeRouteSparse8` | 10.75 / 10.39 | 0.6623 / 0.7577 | 15× |
| `ComparatorCases.runFlintCoprimeRouteDense8` | 2.378 / 2.765 | 2.340 / 2.848 | 0.99× |
| `ComparatorCases.runFlintCoprimeRouteSparse8` | 0.1689 / 0.1691 | 0.1538 / 0.1817 | 1.0× |
| `runIsCoprimeFixed` | 0.9851 / 0.8696 | 0.7633 / 0.8272 | 1.2× |

The sparse-stress, squarefree and `runLeanCoprimeSparse8` rows are within
2% of 1.0×, and `runLeanCoprimeDense2` (0.04 ms) is 0.91×. The
`runCoprimeFamilyFixed`, `runDenseFixed` and `runSparseFixed` rows each have
one arm whose five repeats are scattered (`runSparseFixed` A in `BA`: 5.7 to
205 ms), with medians 22.9, 32.3 and 114 ms against 0.08 to 0.10, 0.42 and 3.7
to 9.6 ms in the other arms, so they give no ratio. The `Eval` arms time `imageAt` itself, so they
speed up with the checker; B's route-1 calls are 4.9× (dense) and 11×
(sparse) those arms. Against FLINT's `fmpz_mpoly.gcd` on the same pairs, B's
matched `ComparatorCases` arms are 2.8× dense and 4.2× sparse.

## Comparator Ratios

The matched runs come from the Phase 4 run of [Verdicts](#verdicts), with python-flint
`0.9.0` on FLINT `3.6.0` and Singular `4.4.1`. Each family endpoint is one
`compare` of its Hex, FLINT and Singular arms
(`cmp-<endpoint>.json`); every one of the 16 groups reports that all
functions agree on output, and every expected hash matched. The route-1
groups ran a second time with the arms in reverse order
(`cmp-<endpoint>-rev.json`), again all agreeing. The empty-call medians
(`gcd-overhead.json`) are 15.14 µs for FLINT and 35.87 µs for
Singular, below 50% of each comparator's fastest point, so every ratio is
eligible. Ratios are Hex/comparator; adjusted ratios subtract that
comparator's empty-call median first. The adjustment removes only the empty
call: both external arms still serialize the polynomials and build them in
the comparator on every call, so that conversion cost remains in the
denominator of every ratio.

| family | endpoint | Hex | FLINT | raw | adjusted | Singular | raw | adjusted |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `coprime-pairs` | dense 2 | 0.01846 ms | 0.0455 ms | 0.41× | 0.61× | 0.07655 ms | 0.24× | 0.45× |
| `coprime-pairs` | sparse 8 | 0.04736 ms | 0.1169 ms | 0.41× | 0.47× | 0.1513 ms | 0.31× | 0.41× |
| `coprime route 1` | dense 8 | 4.179 ms | 1.937 ms | 2.16× | 2.17× | 2.537 ms | 1.65× | 1.67× |
| `coprime route 1` | sparse 8 | 0.5308 ms | 0.1304 ms | 4.07× | 4.61× | 0.1661 ms | 3.20× | 4.08× |
| `dense-gcds` | 3d5 | 1.601 ms | 2.044 ms | 0.78× | 0.79× | 2.881 ms | 0.56× | 0.56× |
| `dense-gcds` | 4d5 | 12.27 ms | 12.63 ms | 0.97× | 0.97× | 19.14 ms | 0.64× | 0.64× |
| `sparse-stress` | 5d4 | 5.101 ms | 0.5243 ms | 9.73× | 10.02× | 0.6304 ms | 8.09× | 8.58× |
| `sparse-stress` | 5d16 | 7.866 ms | 0.8574 ms | 9.17× | 9.34× | 0.9683 ms | 8.12× | 8.44× |
| `swell` | degree 3 | 0.3356 ms | 0.07842 ms | 4.28× | 5.30× | 0.1222 ms | 2.75× | 3.89× |
| `swell` | degree 5 | 0.3594 ms | 0.07896 ms | 4.55× | 5.63× | 0.1226 ms | 2.93× | 4.14× |
| `rational` | 3d5 | 8.151 ms | 2.646 ms | 3.08× | 3.10× | 3.466 ms | 2.35× | 2.38× |
| `rational` | 4d5 | 56.78 ms | 16.35 ms | 3.47× | 3.48× | 22.83 ms | 2.49× | 2.49× |
| `squarefree` | 2m1 | 0.07387 ms | 0.03755 ms | 1.97× | 3.30× | 0.07575 ms | 0.98× | 1.85× |
| `squarefree` | 4m7 | 32.42 ms | 0.8884 ms | 36.50× | 37.13× | 1.763 ms | 18.39× | 18.77× |
| `cofactor-heavy` | degree 16 | 0.1628 ms | 0.9178 ms | 0.18× | 0.18× | 1.686 ms | 0.10× | 0.10× |
| `cofactor-heavy` | degree 64 | 2.37 ms | 13.54 ms | 0.18× | 0.18× | 24.00 ms | 0.10× | 0.10× |

Route-1 medians in the forward (Hex, FLINT, Singular) and reverse order:

| endpoint | Hex | FLINT | Singular |
|---|---:|---:|---:|
| dense 8 | 4.179 / 4.194 ms | 1.937 / 1.929 ms | 2.537 / 2.541 ms |
| sparse 8 | 0.5308 / 0.5368 ms | 0.1304 / 0.1314 ms | 0.1661 / 0.1648 ms |

The repeated-factor gcd `gcd(p, ∂₀p)` against FLINT (`cmp-repeated-<rung>.json`,
all six groups agreeing):

| rung | Hex | FLINT | raw | adjusted |
|---|---:|---:|---:|---:|
| `2e2m21` | 0.2695 ms | 0.1799 ms | 1.50× | 1.64× |
| `3e2m21` | 1.866 ms | 1.505 ms | 1.24× | 1.25× |
| `3e2m3` | 1.488 ms | 1.039 ms | 1.43× | 1.45× |
| `3e1m123` | 1.02 ms | 0.6733 ms | 1.51× | 1.55× |
| `4e1m21` | 0.6705 ms | 0.5777 ms | 1.16× | 1.19× |
| `4e2m21` | 17.07 ms | 7.71 ms | 2.21× | 2.22× |

The SPEC sets two targets on the coprime family: the time should be a small
multiple of route 1's operation bound, and the ratio to the comparators should
be a small constant, since every side should discharge the inputs without
interpolation. The route-1 rows meet the second: 2.17× (dense) and 4.61×
(sparse) FLINT and 1.67× and 4.08× Singular, adjusted. The first is assessed
in [Representative observations](#route-1): 2.1× to 2.4× the bound on the
sparse pairs, 3.4× to 3.8× on the dense pairs from arity 4 up, and 5.1× on
the dense arity-2 pair, whose bound is 5 µs.

The coprime-pairs endpoints take Hex's one-step-remainder prepass on
`(f, f + 1)` and do not measure the modular route; the route-1 rows do. The
dense-gcd ratios, 0.78× to 0.97× FLINT, are within the SPEC's "competitive on
the dense and coprime families". The sparse, squarefree, swell, rational and
cofactor ratios are informational: the SPEC makes no ratio claim on those
families, and they expose representation, protocol and route differences.

The comparator-runtime plots, generated by
`scripts/plots/hex-mv-gcd-comparator.py`, draw the earlier 42-result export
`hex-mv-gcd-comparators-9f668741-chungus2.json`:

![coprime-pairs comparator](figures/hex-mv-gcd-comparator-coprime-pairs.svg)

![dense-gcds comparator](figures/hex-mv-gcd-comparator-dense-gcds.svg)

![sparse-stress comparator](figures/hex-mv-gcd-comparator-sparse-stress.svg)

![swell comparator](figures/hex-mv-gcd-comparator-swell.svg)

![rational comparator](figures/hex-mv-gcd-comparator-rational.svg)

![squarefree comparator](figures/hex-mv-gcd-comparator-squarefree.svg)

![cofactor-heavy comparator](figures/hex-mv-gcd-comparator-cofactor-heavy.svg)

## Profile

One representative Hex case per family was captured from clean commit
`37eb7686df31622eca346ee20bc9a70f44d5d8e5` on the same host and toolchain,
using lean-bench-samply commit
`9356baa2f5757ee40320a897bd284914d5bb9f5e`, samply `0.13.1`, and a 999 Hz
rate. The one-point `Profile` registrations run the same prepared inputs and
core operations as the Hex comparator arms, forcing results with the native
matrix checksums; their synthetic parameter has a constant model and makes no
scaling claim. The command form was:

```sh
LEAN_BENCH_SAMPLY_HOME=/tmp/lean-bench-samply.SDVVOD/repo \
  scripts/profile/run_profile.sh \
  ./.lake/build/bin/hexmvgcd_bench \
  Hex.MvGcdBench.Profile.TARGET 0 3000000000
```

The targets were `runCoprime`, `runDense`, `runSparse`, `runSwell`,
`runRational`, `runSquarefree`, and `runCofactor`. Raw filtered profiles and
symbol sidecars remain under `/tmp` and are not committed. The committed
analytical summary is
`reports/bench-results/hex-mv-gcd-sampling-profiles.json`, SHA-256
`167ad76b31fb882ceb2ccb43454fac219995630fa3397c542c347c722f351075`.

| family | own code | GMP | allocation/free | Lean runtime | other |
|---|---:|---:|---:|---:|---:|
| `coprime-pairs` | 4.94% | 0.32% | 40.80% | 38.98% | 14.97% |
| `dense-gcds` | 5.14% | 0.29% | 42.54% | 36.96% | 15.07% |
| `sparse-stress` | 13.36% | 3.64% | 34.29% | 29.40% | 19.30% |
| `swell` | 8.39% | 1.28% | 39.44% | 31.35% | 19.55% |
| `rational` | 4.72% | 2.29% | 43.10% | 35.43% | 14.46% |
| `squarefree` | 5.95% | 21.45% | 29.27% | 31.96% | 11.37% |
| `cofactor-heavy` | 5.27% | 0.00% | 43.21% | 32.03% | 19.48% |

Inclusive attribution confirms that every profile is inside its registered
operation. The coprime and dense profiles spend 100.0% and 98.9% respectively
under `gcd`/`gcdCertWith`; the sparse profile spends 99.8% under
`intBrownCert?` and 98.4% under `brownCandidate?`; the swell profile spends
62.1% under `intHeuristicLoop` and 32.9% under the terminal subresultant path;
the rational profile spends 76.7% under `ratConcreteProposal`; the squarefree
profile spends 82.4% under `sqfStep`; and the cofactor-heavy profile spends
97.5% under `divExactAux`. Allocation and runtime traversal dominate leaf
samples for most routes, while squarefree uniquely exposes substantial GMP
coefficient work.

All filtering runs passed confidence and the ±5 ms sensitivity test:

| family | residual | timed duration | retained / rejected | other-thread noise |
|---|---:|---:|---:|---:|
| `coprime-pairs` | 0.872 ms | 2,542.352 ms | 2,532 / 7 | 0 |
| `dense-gcds` | 0.729 ms | 2,801.054 ms | 2,800 / 13 | 0 |
| `sparse-stress` | 0.522 ms | 2,897.633 ms | 2,881 / 7 | 0 |
| `swell` | 1.503 ms | 2,359.271 ms | 2,348 / 8 | 0 |
| `rational` | 0.806 ms | 2,271.768 ms | 2,269 / 77 | 0 |
| `squarefree` | 0.498 ms | 3,052.728 ms | 3,044 / 9 | 0 |
| `cofactor-heavy` | 0.672 ms | 1,747.005 ms | 1,745 / 62 | 0 |

No dominant inclusive cost lies outside the corresponding registered target.

## Zippel prime supply

A profile of the sparse comparator arm at `89cb5920c` showed trial division
(`Nat.isPrimeTrialAux`, with its `Nat` powers and their GMP allocation) inside
the timed region: the integer Zippel route regenerated its word-sized primes
with `ZMod64.primesBelow` on every call. For the default prime fuel that
supply is a prefix of the cached `wordPrimes`, which the route now takes; a
larger fuel still generates its longer supply. The paired run in
[`hex-mv-gcd-89cb5920c/zippel-primes`](bench-results/hex-mv-gcd-89cb5920c/zippel-primes/run.sh)
compares `89cb5920c` (A) with the same tree taking the supply from
`wordPrimes` (B), adjacent arms, AB then BA, on one CPU chosen by
`scripts/bench/idle_core.py` (load average 70 to 73). Every hash agrees:

| target | A (AB / BA) | B (AB / BA) |
|---|---:|---:|
| `ComparatorCases.runLeanSparse5d16` | 81.632 / 80.747 ms | 19.224 / 18.851 ms |
| `Matrix.runSparseStress5d16` | 81.141 / 81.111 ms | 19.186 / 19.177 ms |
| `ComparatorCases.runLeanSparse5d4` | 12.368 / 12.439 ms | 12.346 / 12.444 ms |
| `runSparseFixed` | 15.139 / 15.144 ms | 15.058 / 15.017 ms |

The two targets on the arity-5, degree-16 sparse input drop by 4.2x to 4.3x;
the other two are unchanged within 0.13 ms.

## Regression check

No benchmark baseline has been tagged, so the regression check runs against
the most recent committed baseline: the whole-suite paired run in
`hex-mv-poly-heap-division/abba`, whose B arm measured `420e084ba`. The
paired run in
[`hex-mv-gcd-hensel-regression-e50a00a05`](bench-results/hex-mv-gcd-hensel-regression-e50a00a05/run.sh)
compares A = `420e084ba`, that baseline revision rebuilt, with B = `e50a00a05`,
every registration of `hexmvgcd_bench` and `hexmvhensel_bench`, adjacent arms
in `ABBA` order on one leased CPU (load average 53 to 127). `table.md` lists
the 123 registrations present in both revisions; the registrations added since
(the Phase 4 families) have their own committed records. The seven `Profile`
handles have a constant model, so lean-bench reports no verdict-eligible rows
for them and exits `2` on every GCD arm. Every result hash agrees between the
arms. The geometric mean of B/A is 0.996 over the 106 GCD registrations and
0.972 over the 17 Hensel registrations (0.80× to 1.09×). Four rows were above
1.04×: `runCoefficientSize` 1.09× (its A arms differ by 1.04×),
`runFlintRepeatedGcd4e2m21` 1.07×, `runFlintCofactor64` 1.05× and
`runFlintDense4d5` 1.05×. The one unchanged rerun of those four
([`rerun/`](bench-results/hex-mv-gcd-hensel-regression-e50a00a05/rerun.sh), with B
at `f9800b995`, which differs from `e50a00a05` only in docstrings and names)
gives 0.95×, 0.98×, 1.00× and 1.00×, every result hash agreeing. Later
revisions of this branch change only docstrings, names and SPEC text.

The ratios therefore include every change merged between the two revisions,
not only this branch's. The baseline `420e084ba` does not contain #11650 (its
merge commit `301280baa` is not an ancestor of `420e084ba`), and `e50a00a05`
does. #11650 changes `intContentIn`, the integer content fold in the
squarefree decomposition step `intSqfStep`, so it is on the benchmarked path
of the squarefree-decomposition registrations (`runSquarefreeFixed`,
`runSqfDecompFixed`, `Matrix.runSquarefree3m1to5` and the Lean
`ComparatorCases` squarefree rows), whose B/A is 0.98× to 1.01×. Also between
the revisions are #11569, #11580, #11624, #11665 and #11686.

Earlier runs of the same script are retained:
[`hex-mv-gcd-hensel-regression-420e084ba`](bench-results/hex-mv-gcd-hensel-regression-420e084ba/run.sh)
(B = `86f2c4c87`, geometric mean 0.98) and
[`hex-mv-gcd-hensel-regression-6a4ccdccc`](bench-results/hex-mv-gcd-hensel-regression-6a4ccdccc/run.sh)
(against the merge commit `cc57ccd61`, geometric mean 1.000).
