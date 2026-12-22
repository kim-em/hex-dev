# CAD performance

Compiled-track evidence for `HexCAD`: one parametric registration, `liftLines`, and fifteen
fixed registrations in `Hex.CAD.Bench` (`bench/HexCAD/Bench.lean`, `lake exe hexcad_bench`),
among them a compare group of the three projection operators and two registrations of the `cad`
tactic's certificate path. The proof track (`cad` on representative goals) is HexCADTheory's
proof-probe root `bench/HexCADTheory/ProofProbe`, which carries no timing obligation.

The current evidence is run4, run5 and run6 (§Runs), at the current library sources. One parametric
verdict is inconclusive and has a finite-range explanation with measured phase costs
(§`liftLines`). The compare group agrees on its common domain (§Operator comparison). One case is
a known limit: Collins' operator on Kahan's ellipse with free centre and free axis takes 1486 s,
against 1.3 s under Lazard's operator. The time is in the lifting shared by all operators, over
prefixes with several irrational coordinates (§Known limits). `Φ_3(x, 1)` exceeds the 32G memory
cap in its projection under every operator tried (§Stress cases).

## Registrations

| Registration | Kind | Input | Claim |
| --- | --- | --- | --- |
| `liftLines n` | parametric | full decomposition of `ℝ²` for `n` lines in general position, over the prepared projection | `Θ(n⁴)`, derived in the bench comment and in the SPEC |
| `circleParabolaQE`, `kahanCentreQE`, `davenportHeintzQE`, `quadraticRootQE`, `boundedAboveQE` | fixed | corpus cases under Collins' operator | none (hash only) |
| `kahanCentreMcCallumQE`, `kahanCentreLazardQE` | fixed | Kahan's ellipse with free centre under McCallum's and Lazard's operators | none |
| `kahanAxisMcCallumQE`, `kahanAxisLazardQE` | fixed | Kahan's ellipse with free centre and free axis (`kahan-axis`) | representative observation |
| `phi2LazardQE` | fixed | the Davenport–Heintz formula `Φ_2(x, 1)` on seven coordinates | representative observation |
| `answersCollins`, `answersMcCallum`, `answersLazard` | fixed, compare group | `qe` on the corpus cases of the common domain under each operator, hashing the answers' truth values | agreement (`compare`), timing descriptive |
| `certifyKahanCentre`, `certifyPhi2` | fixed | `Cert.certify` under Lazard's operator on `kahan-centre` and `Φ_2` | representative observation |

`kahanAxisMcCallumQE`, `kahanAxisLazardQE` and `phi2LazardQE` are the doubly exponential stress cases of the SPEC. No independently derived
model exists for them, and no cited bound covers their cost: Collins' analysis and the bound of
§Stress cases count cells, while the measured code also pays for the projection and its
multivariate factorization, the root isolation over algebraic samples whose degrees and
coefficient sizes those bounds do not fix, and sign evaluation at an adaptive precision. So they
are fixed registrations, with time and memory recorded at the sizes that finish and the cap hits
recorded at the sizes that do not. `hexcad_bench sizes <case> <operator> [proj]` prints the
projection and cell inventory of one run.

`Φ_k(x, y)` is `y = x²` for `k = 0`, and `∃ z ∀ a ∀ b. (a = x ∧ b = z) ∨ (a = z ∧ b = y) →
Φ_{k-1}(a, b)` after that. It says `y = x^(2^(2^k))` with `3 k + 2` coordinates. The bench takes
`y = 1`, as the corpus case `davenport-heintz` (which is `Φ_1(x, 1)`) does, so `Φ_k(x, 1)` has
`3 k + 1` coordinates.

## Runs

### run4, run5 and run6 (current)

All three ran on the shared development desktop (`dev-desktop`, AMD EPYC 9R14) with Lean 4.37.0. Every
measured process was pinned to its own CPU chosen by `scripts/bench/idle_core.py`, in its own 32G
memory scope without swap, with the CPU and load average logged before and after it; host load
was recorded and never used to reject a sample. Every completed run is retained, including the
runs stopped by the memory cap.

`idle_core.py` chooses an idle CPU without reserving it, so two processes launched in the same
second can choose the same one. That happened once: run4's `liftLines` run and the first stress
inventory run (`sizes kahan-centre collins`, 0.65 s) both launched on CPU 120 within the same
second, 11:13:53Z. The logs' one-second timestamps do not resolve whether that run overlapped
`liftLines`' first timed trial. Both samples are kept as recorded; the other CPUs that appear twice
belong to runs that one stream ran one after the other.

- **run4** measured commit `6d93c3dfac`, which is `main` at `f1a719b1a0` plus the bench changes
  ([source](data/hexcad-bench/run4.source.patch), [script](data/hexcad-bench/run4.sh),
  [context](data/hexcad-bench/run4.context.json)). lean-bench records it as `6d93c3d-dirty`:
  the only untracked files were run4's own outputs under `reports/`.
  - `liftLines` with the registered rungs and four outer trials
    ([jsonl](data/hexcad-bench/run4-liftLines.jsonl), [log](data/hexcad-bench/run4-liftLines.log));
  - the thirteen non-compare fixed registrations of that commit, five repeats each
    ([jsonl](data/hexcad-bench/run4-fixed.jsonl), [log](data/hexcad-bench/run4-fixed.log));
  - the compare group ([jsonl](data/hexcad-bench/run4-compare.jsonl),
    [log](data/hexcad-bench/run4-compare.log));
  - the stress inventory, each run capped at 1800 s and 32G
    ([sizes](data/hexcad-bench/run4-sizes.txt)), and the projection operands
    ([operands](data/hexcad-bench/run4-operands.txt));
  - the `liftLines` phase split at `n = 12, 16, 24, 32` ([phases](data/hexcad-bench/run4-phases.txt));
  - the per-stack phase split of `kahan-axis` under Collins' and Lazard's operators
    (`hexcad_bench stacks`, [stacks](data/hexcad-bench/run4-stacks.txt)).
- **run5** measured the bench head `877a6df04b` ([script](data/hexcad-bench/run5.sh),
  [context](data/hexcad-bench/run5.context.json)): the level-by-level projection of `Φ_3(x, 1)`
  under Lazard's and Collins' operators (`hexcad_bench levels`,
  [Lazard](data/hexcad-bench/run5-levels-phi3-lazard.txt),
  [Collins](data/hexcad-bench/run5-levels-phi3-collins.txt)), and three runs of
  `hexcad_bench certify kahan-axis` ([certify](data/hexcad-bench/run5-certify-kahan-axis.txt)).
- **run6** ran at `f8ec613202` ([script](https://github.com/kim-em/hex-dev/blob/41db2040c0/reports/data/hexcad-bench/run6.sh), [context](https://github.com/kim-em/hex-dev/blob/41db2040c0/reports/data/hexcad-bench/run6.context.json)):
  `hexcad_bench sizes` on `product-value` and `quadratic-root` under McCallum's operator
  ([output](https://github.com/kim-em/hex-dev/blob/41db2040c0/reports/data/hexcad-bench/run6-fallback.txt)), the evidence for the compare group's domain. It is diagnostic
  text output, following the stress-inventory precedent, not a lean-bench run.

The bench head `877a6df04b` that run5 measured differs from run4's commit only in
`bench/HexCAD/Bench.lean` and in the files of #12396, which the measured executable does not build
from (`git diff --stat 6d93c3dfac 877a6df04b`):

```
 bench/HexCAD/Bench.lean                   |  88 +++++-
 conformance/HexCAD/Conformance.lean       | 498 +++++++++++++++++++++---------
 conformance/HexCADTheory/Conformance.lean |  13 +-
 libraries.yml                             |   2 +-
 4 files changed, 444 insertions(+), 157 deletions(-)
```

After `877a6df04b`, `bench/HexCAD/Bench.lean` changes only in comments and docstrings, at
`0b3fcc64e3`, `f8ec613202` and `cac654e1d6` (`git diff 877a6df04b cac654e1d6 --
bench/HexCAD/Bench.lean`: 48 insertions and 33 deletions, all inside comments); no executable code
changed, so run5 and run6 (at `f8ec613202`) measured the final executable code. The other commits after it change only `reports/`, `HexCAD/SPEC/hex-cad.md` and
`libraries.yml`.

The bench change after run4 moves `certifyKahanAxis` out of the fixed registrations into the
`certify` subcommand, because its 14 s per call alone would put `verify` over the per-library
30 s warning on a slow runner, and adds the `levels` subcommand; `certify` calls the same
`Cert.certify` as the registration did, so run4's `certifyKahanAxis` timings stand. An earlier
level log of `Φ_3` under Lazard's operator, measured at `9b23c54f98` with the same probe as a
separate executable ([log](data/hexcad-bench/phi3-lazard-levels.txt),
[probe](data/hexcad-bench/phi3-lazard-levels.lean.txt)), is retained as history.

### run1–run3 (history)

Every run used one CPU pinned with `taskset` and held under a lease, so that cooperating Hex
measurements do not choose the same logical CPU, with Lean 4.37.0-rc2. run1 and run2 ran on the
shared build host (`LEAN_BENCH_HOST=shared-build-host`) and run3 on the shared development desktop,
both AMD EPYC 9R14. Host load is in each run's context file or log and was not used to reject
samples. The library sources are those of `main` at `64eac1d1f`. Each run's bench source is retained
as a patch against that commit; the changes after run2 add the `phases` diagnostic, the operand
columns and operator check of `sizes`, and docstrings, and leave the registrations unchanged. The
`run1.sh`, `run2.sh` and `run3.sh` scripts are the exact commands of the benchmark, inventory and
phase runs. They do not contain the profile collection: the profiles were taken separately, with
flat `perf record` on the same binaries, and retain the top 30 symbols of `perf report --sort
symbol`.

* run1 ([context](data/hexcad-bench/run1.context.json), [script](data/hexcad-bench/run1.sh),
  [source](data/hexcad-bench/run1.source.patch)):
  - `liftLines` with lean-bench's default schedule and four outer trials
    ([jsonl](data/hexcad-bench/run1-liftLines.jsonl), [log](data/hexcad-bench/run1-liftLines.log));
  - the ten fixed registrations with five repeats each
    ([jsonl](data/hexcad-bench/run1-fixed.jsonl), [log](data/hexcad-bench/run1-fixed.log));
  - the stress-case inventory, each run capped at 1800 s
    ([sizes](data/hexcad-bench/run1-sizes.txt)).
* run2 ([context](data/hexcad-bench/run2.context.json), [script](data/hexcad-bench/run2.sh),
  [source](data/hexcad-bench/run2.source.patch)): `liftLines` with the corrected plan below
  ([jsonl](data/hexcad-bench/run2-liftLines.jsonl), [log](data/hexcad-bench/run2-liftLines.log)).
  Two profiles accompany it, flat `perf record` profiles of one lift at `n = 12` and `n = 32`
  ([n = 12](data/hexcad-bench/run2-liftLines-profile-n12.txt),
  [n = 32](data/hexcad-bench/run2-liftLines-profile-n32.txt)). There is also a profile of the first
  180 s of `qe` on `kahan-axis` under Collins' operator
  ([profile](data/hexcad-bench/run2-kahan-axis-collins-profile.txt)). The host's
  `perf_event_paranoid` setting of 2 refuses call-graph recording, so the profiles are flat.
* run3 ([context](data/hexcad-bench/run3.context.json), [script](data/hexcad-bench/run3.sh),
  [source](data/hexcad-bench/run3.source.patch)): the phase split of one lift of `liftLines` at
  `n = 12, 16, 24, 32` (`hexcad_bench phases n`, [output](data/hexcad-bench/run3-phases.txt)) and
  the projection operand inventory of the stress cases (`hexcad_bench sizes <case> <op> proj`,
  [output](data/hexcad-bench/run3-operands.txt)).

## `liftLines`

The model is `Θ(n⁴)`: the prepared projection of `n` lines in general position has `Θ(n²)`
linear factors and `Θ(n²)` base cells. Every cell records one sign per factor of its level.
That gives `Θ(n²) · Θ(n²)` at the base and `Θ(n³)` stack cells times `n` lines above it.
Each stack makes one root-isolation call per line, `n` in all, and has `n` distinct roots, or
`n - 1` over a crossing section, where two lines share a root; isolating and sorting them costs
`O(n log n)`, counting rational operations as unit cost. The bench comment derives it from the source, with the functions each term comes from.

### run4 (current)

| `n` | median per call | spread (4 trials) |
| --- | --- | --- |
| 8 | 0.142 s | below the signal floor |
| 12 | 0.560 s | 2.7% |
| 16 | 1.508 s | 2.6% |
| 24 | 6.486 s | 2.1% |
| 32 | 18.648 s | 2.8% |

The verdict is `inconclusive`. The constant `time / n⁴` falls from about 27 000 to 17 800 ns over
`12 ≤ n ≤ 32`. The local log-log slopes are 3.44 (12→16), 3.60 (16→24) and 3.67 (24→32): below
the model's exponent 4 and rising toward it. Every rung is faster than in run2 (18.6 s against
32.1 s at `n = 32`), and the slopes are closer to 4.

**Disposition: finite-range explanation**, as for run2 below, with run4's phase split
(`phases n`, [output](data/hexcad-bench/run4-phases.txt)). The phases sum to within 6% of a full
lift, and the full lift is within 5% of the registration's medians.

| `n` | distinct roots | cells | recorded signs | stack time | sample time | sign time | stack time per distinct root | sample time per cell | sign time per recorded sign |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 12 | 1896 | 3950 | 57 762 | 0.23 s (45%) | 0.05 s (11%) | 0.23 s (44%) | 122 µs | 13.8 µs | 3.96 µs |
| 16 | 4384 | 9042 | 177 432 | 0.55 s (39%) | 0.13 s (9%) | 0.74 s (52%) | 125 µs | 14.3 µs | 4.17 µs |
| 24 | 14 448 | 29 498 | 873 828 | 2.10 s (33%) | 0.49 s (8%) | 3.85 s (60%) | 145 µs | 16.4 µs | 4.41 µs |
| 32 | 33 856 | 68 770 | 2 724 912 | 5.02 s (27%) | 1.18 s (6%) | 12.58 s (67%) | 148 µs | 17.1 µs | 4.62 µs |

- The operation counts are those of run3. The stack time per distinct root is now about 122–148 µs
  instead of about 444 µs, while the time per recorded sign is unchanged at about 4–4.6 µs. The
  sources moved between the two runs, among them the `HexCoverings` specialization (#11816,
  #12391); this is an observation across bases, not attributed by a paired measurement. So the
  `Θ(n⁴)` sign term is the largest phase from `n = 16` on and grows from 44%
  to 67% of the phase sum, and the `Θ(n³)` stack term falls from 45% to 27%.
- Prediction from `n = 12` alone: the per-operation costs at `n = 12` times the operation counts at
  each size give local slopes 3.38, 3.50 and 3.60, against 3.44, 3.60 and 3.67 measured, and a
  ratio of 30.8 from `n = 12` to `n = 32`, against 33.3 measured and 50.6 for `n⁴` alone. At
  `n = 32` the measured phase sum exceeds the prediction by 18% and the full lift by 12%: the
  per-operation costs grow slowly, by 22% per root, 17% per sign and 24% per sample over the range,
  plausibly with the bit length of the sample points as the crossing abscissae crowd together (not
  measured).
- The lower-order `Θ(n³)` term with its large constant still explains slopes below 4 that rise
  toward 4, now with less of the range below the model, as its constant is smaller. The deviation is
  not an implementation defect: the claim stays `Θ(n⁴)`, and the verdict is explained.

### run1–run3 (history)

**run1.** The default ladder stopped at `n = 16` on lean-bench's default 1 s cap per call. One
lift takes 0.35 s at `n = 8`, so `n = 16` costs several seconds. Every completed rung was below
ten times the spawn floor, so the verdict was below resolution. Its samples are retained.

**Plan correction (run2).** The registration now pins the rungs `8, 12, 16, 24, 32`, with a
300 s cap. The timed operation, the model and the trial count are unchanged.

| `n` | median per call | spread (4 trials) |
| --- | --- | --- |
| 8 | 0.35 s | below the signal floor |
| 12 | 1.254 s | 1.3% |
| 16 | 3.186 s | 2.8% |
| 24 | 12.116 s | 1.3% |
| 32 | 32.121 s | 1.3% |

The verdict is `inconclusive`. The constant `time / n⁴` falls from about 60 000 to 30 600 ns
over `12 ≤ n ≤ 32`. The local log-log slopes are 3.24 (12→16), 3.29 (16→24) and 3.39 (24→32),
so growth is below the model's exponent 4 and rising toward it.

**Disposition at run2: finite-range explanation.** The model counts operations of very different cost:
one root isolation per stack root, which is `Θ(n³)` in all, and one sign evaluation per factor
and cell, which is `Θ(n⁴)`. `phases n` repeats the lift of `liftLines n` with each phase timed
on its own: building the stacks (`stackOf`: specialization, root isolation and sorting),
choosing the cell samples (`cellSample`), and the sign record (`Stack.signs`, one
`nonzeroSign` call per nonzero sign, which evaluates over rational intervals, refining or
falling back to exact evaluation when needed). Its phases sum to within 2% of a
full lift, and its full lift matches run2's medians within 1%.

| `n` | distinct roots | cells | recorded signs | stack time | sample time | sign time | stack time per distinct root | sample time per cell | sign time per recorded sign |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 12 | 1896 | 3950 | 57 762 | 0.78 s (63%) | 0.22 s (18%) | 0.23 s (19%) | 410 µs | 57 µs | 4.06 µs |
| 16 | 4384 | 9042 | 177 432 | 1.95 s (60%) | 0.56 s (17%) | 0.76 s (23%) | 444 µs | 62 µs | 4.27 µs |
| 24 | 14 448 | 29 498 | 873 828 | 6.49 s (53%) | 1.89 s (15%) | 3.88 s (32%) | 449 µs | 64 µs | 4.44 µs |
| 32 | 33 856 | 68 770 | 2 724 912 | 15.04 s (47%) | 4.44 s (14%) | 12.26 s (39%) | 444 µs | 65 µs | 4.50 µs |

- The per-operation costs are nearly constant: the stack time per distinct root is about 100 times
  the time per recorded sign, because each stack isolates the roots of `n` linear polynomials
  specialized at an algebraic sample through the general isolation path of `HexRoots`; its
  `Seed.near` is the hottest Lean function in both run2 profiles.
- So stack construction, the `Θ(n³)` term, is the largest measured phase in the range, and the
  `Θ(n⁴)` sign term grows from 19% to 39% of the phase sum. The two are equal where `4.5 µs · signs
  = 444 µs · roots`; with signs ≈ 2.5 `n` · roots here, that is near `n = 40`.
- Prediction from `n = 12` alone: the per-operation costs at `n = 12` times the operation counts at
  `n = 32` give 28.9 s, a ratio of 23.3 over `n = 12`. The measured ratio is 25.6 for the run2
  medians, 25.8 for the run3 full lifts and 25.7 for the run3 phase sums, and `n⁴` alone predicts
  50.6. The predicted local slopes are 3.12, 3.21 and 3.31, against 3.24, 3.29 and 3.39 measured. At
  `n = 32` the measured phase sum exceeds the prediction by 10% and the full lift by 12%. That
  excess is the slow growth of the per-operation costs (8% per root, 11% per sign, 14% per sample),
  plausibly the growing bit length of the sample points as the crossing abscissae crowd together
  (not measured).
- This predicts local slopes between 3 and 4 that rise toward 4 with `n`, which is what run2 shows.
  The deviation is a lower-order term with a large constant, not an implementation defect: the claim
  stays `Θ(n⁴)`, and the verdict is explained.

## Stress cases

**Source operation bound.** Collins (1975) bounds the projection, and with it the number of cells,
doubly exponentially in the number of coordinates. For a given projection the source gives a direct
bound: the stack of the level-`k` factors over a cell of level `k − 1` (over the empty prefix
for `k = 0`) has at most `2 R_k + 1` cells, where `R_k` is the sum of the
degrees in `x_k` of the level-`k` factors (`stackOfM` collects the roots of each factor, or of its
Lazard evaluation, whose degree in `x_k` is no larger). So for one attempt with that projection (a
retry builds a different one), the cells of level `k` are at most `∏_{j ≤ k} (2 R_j + 1)`, and the
cells of all levels at most the sum of these products. Each cell costs one sample, one sign per
factor, and the stack above it, whose root isolation works over the algebraic sample of the cell;
that work grows with the degrees and coefficient sizes of the factors and of the sample points.

**Inventory (run4, current).** The time is the run4 fixed-registration median where the case is
registered and otherwise the run4 inventory (`sizes`, one run); peak RSS is the inventory run's.
The projection sizes, `R` per level, degrees, bit lengths and cell bounds are those of run3
below, which run4's operand inventory ([operands](data/hexcad-bench/run4-operands.txt))
reproduces at every level.

| Case | Operator | Time (source) | Cells | Peak RSS (inventory) |
| --- | --- | --- | --- | --- |
| `kahan-centre` (3 coordinates) | Collins | 0.141 s (fixed) | 755 | 79 MB |
| | McCallum | 0.108 s (fixed) | 611 | 79 MB |
| | Lazard | 0.090 s (fixed) | 493 | 79 MB |
| `kahan-axis` (4 coordinates) | Collins | 1486 s (inventory, load1 about 200 at the end) | 35 875 | 568 MB |
| | McCallum | 1.511 s (fixed) | 5915 | 81 MB |
| | Lazard | 1.287 s (fixed) | 4899 | 81 MB |
| `Φ_2(x, 1)` (7 coordinates) | Collins | 1.845 s (inventory) | 9592 | 80 MB |
| | McCallum | 1.800 s (inventory) | 9592 | 81 MB |
| | Lazard | 1.637 s (fixed) | 9592 | 81 MB |
| `Φ_3(x, 1)` (10 coordinates) | Lazard | projection alone: 32G memory cap after 855 s (inventory) | — | 32G at the cap |
| | Collins | projection alone: 32G memory cap after 1037 s (inventory) | — | 32G at the cap |
| | Lazard, full `qe` | 32G memory cap after 819 s (inventory) | — | 32G at the cap |

- The cells per level are those of run1 in every case that finished there, and for Collins'
  `kahan-axis`, which did not, those of the later finished run in §Known limits (47, 1101, 8177
  and 26 550).
- **`Φ_3`.** Under Lazard's operator the projection reaches level 0 in about 19.6 s (run5,
  [levels](data/hexcad-bench/run5-levels-phi3-lazard.txt)): the raw projections take under a
  second each, and the factor sets of levels 2 and 1 take 1.5 s and 17.4 s. There, 2333 raw
  polynomials of degree up to 8192 with coefficients of up to 4609 bits make the factor-set step
  exceed the 32G cap after 13 minutes (797 s in all), so lifting is never reached. Under Collins'
  operator the factor sets of levels 2 and 1 take 89 s and 51 s, the level-0 raw projection
  (7266 polynomials of degree up to 8192, coefficients of up to 111 bits) is reached after 211 s,
  and its factor set exceeds the cap after 987 s in all
  ([levels](data/hexcad-bench/run5-levels-phi3-collins.txt)). These are limits of the current
  factor-set step at this size, not a scaling claim; the earlier log at `9b23c54f98` shows the
  same Lazard sizes and the same stop.

**Inventory (run1, history).** The time is from the run1 fixed-registration median where the case is
registered, and otherwise from the run1 inventory (`sizes`, one run). Peak RSS is the inventory
run's. Cells are the totals over all levels (per-level counts are in
[run1-sizes.txt](data/hexcad-bench/run1-sizes.txt)). The projection time and operands are from
run3: `R` is `R_k` per level, and degree and bits are the largest total degree and coefficient
bit length over all levels.

| Case | Operator | Time (source) | Projection sizes | `R` per level | degree, bits | Cell bound (all levels) | Cells | Peak RSS (inventory) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `kahan-centre` (3 coordinates) | Collins | 0.196 s (fixed) | 15, 5, 2 | 19, 6, 4 | 2, 8 | 5 109 | 755 | 79 MB |
| | McCallum | 0.150 s (fixed) | 9, 5, 2 | 11, 6, 4 | 2, 8 | 3 013 | 611 | 79 MB |
| | Lazard | 0.124 s (fixed) | 8, 5, 2 | 10, 6, 4 | 2, 8 | 2 751 | 493 | 76 MB |
| `kahan-axis` (4 coordinates) | Collins | > 1800 s, cap (inventory) | 26, 13, 5, 2 | 47, 17, 6, 4 | 4, 9 | 435 670 | — | 260 MB at the cap |
| | McCallum | 2.159 s (fixed) | 8, 7, 5, 2 | 11, 9, 6, 4 | 4, 7 | 57 270 | 5915 | 79 MB |
| | Lazard | 1.847 s (fixed) | 8, 6, 5, 2 | 11, 8, 6, 4 | 4, 7 | 51 244 | 4899 | 79 MB |
| `Φ_2(x, 1)` (7 coordinates) | Collins | 2.83 s (inventory) | 9, 8, 9, 6, 6, 5, 3 | 25, 10, 15, 6, 7, 7, 3 | 8, 1 | 7.8 · 10⁸ | 9592 | 76 MB |
| | McCallum | 2.83 s (inventory) | the same | the same | 8, 1 | 7.8 · 10⁸ | 9592 | 78 MB |
| | Lazard | 2.857 s (fixed) | the same | the same | 8, 1 | 7.8 · 10⁸ | 9592 | 79 MB |
| `Φ_3(x, 1)` (10 coordinates) | Collins | projection alone > 1800 s, cap (inventory) | — | — | — | — | — | 709 MB at the cap |
| | Lazard | projection alone > 1800 s, cap (inventory) | — | — | — | — | — | 2.1 GB at the cap |

The projections take 3–8 ms (run3), except Collins' on `kahan-axis`, which takes 19 ms (0.13 s wall
time for the whole command in run1). So in every finished case the time is predominantly outside the
measured projection: preparation, lifting, and the construction and validation of the solution.

- **Which costs vary.** Across the finished cases the time follows the cells and the operands of the
  stacks: `kahan-axis` has about 10 times the cells of `kahan-centre` and degree-4 factors instead
  of degree-2 ones, and takes 14–15 times as long under the same operator; `Φ_2` has 1.6–2 times the
  cells of `kahan-axis`, factors of total degree up to 8 with 1-bit coefficients, and takes 1.3–1.5
  times as long. The bound exceeds the cells by factors from 4.9 to 8.2 · 10⁴, and no case reaches
  it.
- **`Φ_2`.** The three operators give the same projection sizes, the same `R`, degrees and bit
  lengths at every level, and the same per-level cell counts. Its atoms are linear except `b = a²`.
  The inventory does not compare the projection sets themselves.
- **`Φ_3`.** Neither Collins' nor Lazard's projection of its ten coordinates completes within the
  cap, so lifting is not reached. The cap hits record where the runs stopped; with one finished
  member (`Φ_2`) above the corpus' `Φ_1`, they establish no scaling.
- **Coverage.** The intended downstream use is `cad` on goals of the corpus' size, under Lazard's
  operator by default. The cases cover three and four coordinates under all three operators
  (`kahan-centre`, `kahan-axis`), the corpus' `Φ_1` (four coordinates, registered as
  `davenportHeintzQE`) and `Φ_2` on seven, with time and memory at each, and `Φ_3` marks the first
  size beyond the caps.

## Operator comparison

The SPEC's alternative algorithms are the three projection operators. `compare answersCollins
answersMcCallum answersLazard` runs `qe` under each on the same cases and hashes the truth values
of the answers: the truth of each sentence, and for each elimination the truth of the sentence
`φ(a)` at fifteen rational points `a` on both sides of and at every rational boundary of the
answers. The answer formulas and cells differ between operators; their truth values must not.

**Common domain.** The committed sentences, eliminations and biconditionals of the corpus on which
all three operators run as requested. A fallback to Collins' operator hashes the operator that ran,
so that it fails the comparison. McCallum's operator falls back to Collins' on `product-value` and
`quadratic-root`, which have a factor nullified over a sample (`x₁ x₂ - x₀` over `x₀ = x₁ = 0`, `x₀
x₃² + x₁ x₃ + x₂` over `x₀ = x₁ = x₂ = 0`): run6's `sizes <case> mcCallum` reports
`used=Hex.CAD.Operator.collins` for both
([output](https://github.com/kim-em/hex-dev/blob/41db2040c0/reports/data/hexcad-bench/run6-fallback.txt),
[script](https://github.com/kim-em/hex-dev/blob/41db2040c0/reports/data/hexcad-bench/run6.sh)),
diagnostic text output following the stress-inventory precedent, not a lean-bench run. Both are left
out of the domain, with the reason stated in the bench. `kahan-axis` is outside it because Collins'
operator exceeds the measurement caps there, and `Φ_2` because under the three operators its
projections have the same sizes, root bounds, degrees and bit lengths at every level and its runs
the same cell counts (the stress inventory); those matching summaries are the reason it is left out.

**Development runs.** early dev runs without --export-file; retained as history only, not evidence;
exception granted by the RCF coordinator, 2026-12-22. The first comparison, over the whole corpus,
diverged; it ran on an uncommitted bench version, which differed only in having no domain filter on
the compare group; the run is the motivation for the filter, not evidence for any claim; the
filter's evidence is run6. Its log ([unfiltered
compare](data/hexcad-bench/dev/compare-unfiltered.log)) is retained, with the first filtered
comparison ([filtered compare](data/hexcad-bench/dev/compare-filtered.log)), the first `verify`
([verify](data/hexcad-bench/dev/verify-first.log)) and the first certificate timings
([certify](data/hexcad-bench/dev/certify-first.log)) of those working versions, recorded by
lean-bench as `f1a719b-dirty`. The source of the unfiltered version was not kept; its executable
survives in the local Lake artifact cache (SHA-256
`4d156aa618b923c03d28b1b74d7391c05a426125dab86127eea59dcbe1c8e6ea`, not committed). Three probes,
run with `lake lean`, are retained with their output: Q1 runs `qe` on each corpus case under each
operator and prints the operator that ran ([source](data/hexcad-bench/dev/probe-Q1.lean.txt),
[output](data/hexcad-bench/dev/probe-Q1.out)); Q2 runs `Cert.certify` on the certificate cases
([source](data/hexcad-bench/dev/probe-Q2.lean.txt), [output](data/hexcad-bench/dev/probe-Q2.out));
Q3, which located the divergence, prints for each compare case and operator the operator that ran
and the truth values at the fifteen points ([source](data/hexcad-bench/dev/probe-Q3.lean.txt),
[output](data/hexcad-bench/dev/probe-Q3.out)). Host names and local paths in these records are
replaced by `dev-desktop` and relative paths.

**run4** ([log](data/hexcad-bench/run4-compare.log)): `all functions agree on output`, with the
expected hash `0x1147914aa0a709f1` for all three. The medians of five repeats are 262 ms (Collins),
227 ms (McCallum) and 206 ms (Lazard). The comparison makes no timing claim; the per-operator
timings on larger inputs are the `kahanCentre*QE` and `kahanAxis*QE` registrations above.

## Certificate path

The `cad` tactic runs `Cert.proveEIO` under Lazard's operator: elimination, certificate export and
the native check (`checkQEM`). `Cert.certify` does that work, and `certifyKahanCentre` and
`certifyPhi2` time it, hashing the answer and the verdict of the compiled checker `checkQE`, which
replays the check once more; the operator is not hashed, since a run that falls back from Lazard's
operator panics. The bench comment gives the source operation bound (one cover per exported stack;
per cover over `m` members below the root, one specialization per member to test nullification and
form its fibre evidence, then one root isolation per member, which specializes again; one point per
used chain root and exported cell, each linked to the parent sample below the root; at most `m`
derivative and `m (m - 1) / 2` pair resultant certificates; the recomputed projection and a
factorization of each of its polynomials over the path; a sign witness per answer atom at each cell
of the free level and per matrix atom at each leaf, for atoms of at most the cell's level, with each
nonempty one factored over the path; the check replays the same). The cost of each of these grows
with the degrees and coefficient sizes, which no count fixes, so the registrations are
representative observations without a model.

| Case | Coordinates | `certify` (median, run4) | Peak RSS | `qe` under Lazard (run4) | ratio |
| --- | --- | --- | --- | --- | --- |
| `kahan-centre` | 3 | 0.632 s | 85 MB | 0.090 s | 7.0 |
| `kahan-axis` | 4 | 13.60 s | 115 MB | 1.287 s | 10.6 |
| `Φ_2(x, 1)` | 7 | 5.081 s | 128 MB | 1.637 s | 3.1 |

`kahan-axis` is from run4's `certifyKahanAxis` registration at `6d93c3dfac`; at the final head the
same `Cert.certify` runs through `hexcad_bench certify kahan-axis`, which run5 timed at 13.50 s, 13.15 s and 13.62 s, with a peak RSS of 113–114 MB.
The split of `certify` between the run, the export and the check is not measured.

## Known limits

- **Collins' operator on `kahan-axis`.** The cost is in the lifting, not in the projection or the
  cell count.
  - **run4 (current).** `qe` finished in 1486 s, with 47, 1101, 8177 and 26 550 cells per level,
    against 1.287 s under Lazard's operator. `hexcad_bench stacks kahan-axis collins`
    ([stacks](data/hexcad-bench/run4-stacks.txt)) reran it (1515 s) and then rebuilt each of the
    9326 stacks it lifted, timing the specialization of the level's factors at the prefix and the
    stack boundaries of the specializations (the eliminant, its factors and their isolation over an
    irrational prefix) separately: 874 s and 509 s. The 44 stacks that take over 1 s account for
    1310 s of the 1383 s: 842 s of specialization and 468 s of boundaries. Forty of them lie over
    prefixes with three irrational coordinates (36 of degrees 4, 4, 8 and 4 of degrees 3, 6, 12)
    and four over two (degrees 3, 1, 6). The slowest, over the degree-3, 6, 12 prefix, takes 184 s
    to specialize and 3.3 s for its boundaries. The same rebuild under Lazard's operator has 1246
    stacks, 0.32 s of specialization and 0.57 s of boundaries, and no stack over 1 s.
  - So the explanation of run2 below stands at the current head with fresh phase attribution: a
    few stacks over prefixes with several irrational coordinates dominate, and their time is
    mostly the specialization by canonical arithmetic, shared by all operators. Evaluating in the
    number field of the prefix is #11849 (`HexCoverings`).
  - The history follows.
  - The projection takes 19 ms, with sizes 26, 13, 5, 2 against 8, 6, 5, 2 under Lazard's
    operator, base roots bounded by 47 instead of 11, and a cell bound 8.5 times Lazard's.
  - In the inventory, `qe` did not finish within 1800 s. A later run on one CPU at load1 45–60
    finished in 1362 s, with 47, 1101, 8177 and 26 550 cells per level.
  - A per-stack profile of the full lifting (every cell, no pruning) is partial: it was cut at
    1800 s after more than 10 000 of the 12 929 level-3 stacks, at load1 96–106. In it, 57 stacks
    took over 1 s, 1656 s in total, and the rest took milliseconds. Of the first 10 000 stacks,
    7609 took under 1 ms, 1689 under 10 ms, 489 under 100 ms, 165 under 1 s, 4 under 10 s, 40
    between 10 and 100 s, and 4 over 100 s.
  - The 57 stacks lie over prefixes with two or three irrational coordinates, of degrees up to
    3, 6 and 12. Their time splits as `specialize` 1056 s, factoring the eliminant 386 s and
    isolating its factors 212 s.
    - Over two or more irrational coordinates `Sample.eval` evaluates each coefficient by
      canonical arithmetic. One factor over the degree-3, 6, 12 prefix takes 181 s.
    - The eliminant has the product of the coordinate degrees (432 there, 256 over a degree-4,
      4, 8 prefix) even when the field of the prefix is nested (of degree 12 and 8).
  - The same stack replayed through Lazard's lifting takes the same 185 s. The cost therefore
    belongs to the shared lifting code, not to the operator: Lazard's projection keeps this
    case's samples at a degree product of at most 4, and its full lifting takes 1.45 s.
    Evaluating in the number field of the prefix is #11849.
  - The flat profile of the first 180 s of the inventory run
    ([profile](data/hexcad-bench/run2-kahan-axis-collins-profile.txt)) has 92.6% of all samples
    in GMP's `mpn` routines, consistent with this canonical arithmetic on large eliminants.
  - Frequency, counting stacks over prefixes with two or more irrational coordinates in a full
    lifting:
    - No case in the `all` corpus or in the biconditionals has one under any operator.
    - `kahan-axis` under Lazard's operator has 40, with a degree product of at most 4 (85 ms of
      1451 ms), and none over 1 s.
    - In the rcf usefulness corpus only 54 of the 505 goals have been run under `cad`. The one
      `cad` timeout among them, `Mathlib/Analysis/Complex/BorelCaratheodory.lean:100:6#2`, has
      no such stack: its time is in the kernel check of the certificate (#12350).
  - The default path's fallbacks to Collins' operator do not occur on the corpus. Under
    `certOptions { operator := .lazard }` the counts for a refused level, an answer that is not
    definable and a failed export or check are 0, 0 and 0 over the 17 cases.

## Projection factoring

McCallum's and Lazard's projections divide each raw projection polynomial by the factors already
found before factoring the cofactor (`Projection.factorSetDivM`, #11584). On the Lazard level
`k = 7` of the kissing-number formula `kissing_3_3`, 13 of its 52 raw polynomials leave a
constant cofactor after division by the factors found before them, counting inputs that were
already constant. Four blocks in alternating AB/BA order on one leased CPU, run in
the interpreter on the same raw list, gave these times ([data](data/hexcad-bench/kissing-k7-factorset.txt),
[probe](data/hexcad-bench/KissTD.lean.txt)):

| | run 1 | run 2 | run 3 | run 4 |
| --- | --- | --- | --- | --- |
| factor each input (`factorSetM`) | 109.5 s | 108.4 s | 106.9 s | 107.2 s |
| divide first (`factorSetDivM`) | 14.7 s | 14.7 s | 14.2 s | 14.4 s |

Both return the same factor set.

## Future work: equational-constraint projection

`kissing_3_3` has three equational constraints, `x0²+x1²+x2² = 1`, `x3²+x4²+x5² = 1` and
`x6²+x7²+x8² = 1`, at levels 2, 5 and 8 of the projection order.

McCallum's reduced projection (1999) projects only the equational constraint `E` at its level,
and Nair, Bradford and Davenport (2019) give the Lazard version. The projected set is:
- the coefficients of `E` (under Lazard, its leading and trailing coefficients);
- the discriminant of `E`;
- `res(E, g)` for every other `g` at that level.

Applied at level 8 of `kissing_3_3`
([levels](data/hexcad-bench/kissing-projection-levels.txt), harness
[KissL.lean.txt](data/hexcad-bench/KissL.lean.txt); measured before #11584 and #11592):

| level | Lazard | with the constraint |
| --- | --- | --- |
| `k = 7` family | 8 | 3 |
| `k = 6` family | 43 | 10 |
| `k = 6` pairs | 903 | 45 |
| largest `k = 6` member | 662 terms | 78 terms |

All 10 members at `k = 6` pass the primitivity certificate. Under plain Lazard, the certificate
check (`Projection.primCert`) returned `false` for 6 of the first 28 of the 43; the probe does not
record whether a degree bound or the search for a nonzero resultant failed. The check stopped at
its 60 s limit. No constraint propagates
to level 7, because the sphere's discriminant is not an equation.

Remaining obligations:
- The certificate checker needs a soundness argument first. Off the constraint's zero set it must
  accept cells as false without sign-invariance of the other polynomials.
- Even the reduced `k = 6` level did not complete its factorization in the recorded run.
  Multivariate factorization of its resultants dominates: irreducible 432-term resultants take
  36 s and 40 s, and a 1571-term one takes 144 s.

## Limitations

- Absolute times describe the recorded host.
- The fixed registrations make no performance claim; `verify` checks their hashes only.
- The stress cases have no scaling claim. Their inventory is a representative observation at
  the sizes listed, with cap hits recorded as limits.
- The `liftLines` phase split comes from a separate timed repetition of the lift (`phases`),
  not from the registration's own samples, and the `kahan-axis` stack split from a rebuild of
  the run's stacks (`stacks`); call-graph attribution was not available on the hosts.
- The compare group's timings are descriptive; it is an agreement check on its stated domain.
- The certificate registrations have no model; the split of `certify` into its phases is not
  measured.
