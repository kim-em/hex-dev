# CAD performance

Compiled-track evidence for `HexCAD`: one parametric registration, `liftLines`, and ten fixed
registrations in `Hex.CAD.Bench` (`bench/HexCAD/Bench.lean`, `lake exe hexcad_bench`). The proof
track (`cad` on representative goals) is HexCADTheory's proof-probe root
`bench/HexCADTheory/ProofProbe`, which carries no timing obligation.

One parametric verdict is inconclusive and has a finite-range explanation with measured phase
costs (§`liftLines`). One case is a known limit: Collins' operator on Kahan's ellipse with free
centre and free axis takes 1362 s or more, against 1.8 s under Lazard's operator. The time is in
the lifting shared by all operators, over prefixes with several irrational coordinates
(§Known limits).

## Registrations

| Registration | Kind | Input | Claim |
| --- | --- | --- | --- |
| `liftLines n` | parametric | full decomposition of `ℝ²` for `n` lines in general position, over the prepared projection | `Θ(n⁴)`, derived in the bench comment and in the SPEC |
| `circleParabolaQE`, `kahanCentreQE`, `davenportHeintzQE`, `quadraticRootQE`, `boundedAboveQE` | fixed | corpus cases under Collins' operator | none (hash only) |
| `kahanCentreMcCallumQE`, `kahanCentreLazardQE` | fixed | Kahan's ellipse with free centre under McCallum's and Lazard's operators | none |
| `kahanAxisMcCallumQE`, `kahanAxisLazardQE` | fixed | Kahan's ellipse with free centre and free axis (`kahan-axis`) | representative observation |
| `phi2LazardQE` | fixed | the Davenport–Heintz formula `Φ_2(x, 1)` on seven coordinates | representative observation |

The last three are the doubly exponential stress cases of the SPEC. No independently derived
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
Isolating and sorting a stack's roots costs `O(n log n)`, counting rational operations as unit
cost.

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

**Disposition: finite-range explanation.** The model counts operations of very different cost:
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

**Inventory.** The time is from the run1 fixed-registration median where the case is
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

## Known limits

- **Collins' operator on `kahan-axis`.** The cost is in the lifting, not in the projection or the
  cell count.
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
  not from the registration's own samples; call-graph attribution was not available on the
  hosts.
