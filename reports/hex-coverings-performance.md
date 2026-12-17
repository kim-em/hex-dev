# Coverings performance

Compiled-track evidence for `HexCoverings`: 27 parametric registrations in
`Hex.Coverings.Bench` (`bench/HexCoverings/Bench.lean`, `lake exe hexcoverings_bench`),
covering search, lifting, export, projection, projection-witness production and the
compiled replay checkers (`Covering.checkRefutationWith`, `checkModel`), plus
deterministic certificate sizes. Kernel replay is the theory library's proof track and is
not measured here, apart from the null check of (d). Seven registrations remain open
(§Open findings): two source defects whose fixes are pending, a rational-construction cost
that dominates the coefficient ladder, and an unattributed excess over the witness
producer's unit-cost model. The list-based lookups of the replay checker (d) are reduced,
and `checkDegreeDrop` passes lean-bench's `Θ(k²)` verdict on the measured revision; its residual scans are listed
there.

## Families

Every family is generated from its parameter; the bench module docstring states each
formula. Every refutation family exports with McCallum's operator
(`Covering.refutationAuto` chooses it at every rung, `sizes.jsonl`).

| Family | Ladder | Phases registered |
| --- | --- | --- |
| `atoms k` | atom count, univariate, bounded coefficients | search, export, replay |
| `chain n` | variable count, linear atoms, bounded projections | search, export, replay |
| `chainReversed n` | variable order (same constraints, reversed coordinates) | search |
| `coefficient b` | coefficient size (`b`-bit `B`, two linear atoms) | search, lifting, replay |
| `interleaved d` | atom degree, rational sections | search, replay |
| `interleavedAlgebraic d` | atom degree, quadratic irrational sections | search, replay |
| `rationalModel d` / `algebraicModel d` | atom degree, rational vs algebraic sample | model replay |
| `evalAt d` | root-count endpoint evaluation `BPoly.evalAt` | checker primitive |
| `lifted k` over `x = 1/3` / `x = √2` | atom count, rational vs algebraic prefix | lifting |
| `dense d` | main degree of a dense bivariate atom | projection (`collinsRawM`) |
| `repeated k` | repeated projection support: `Θ(k²)` raw members, one distinct | projection |
| `densePair d` | main degree of a generic pair, coefficients linear in `x` | `Chain.produce` |
| `repeatedRoots k` | atom count, a triple root in every atom | search, replay |
| `degreeDrop k` | atom count, every atom drops from degree 3 to 2 over the sample | search, export, replay |

Lifting is `atomConflicts` on one level's atoms over a fixed sample prefix, outside the
search's recursion, coverage and projection. Sparse and dense inputs are covered across
families rather than by a separate ladder: the `atoms`, `chain`, `coefficient`, `lifted`
and `degreeDrop` atoms are sparse, while `dense`, `densePair` and the model atoms are dense.

## Runs

All runs used one CPU leased on the shared build host (AMD EPYC 9R14), pinned with
`taskset`, lean-bench's fixed trial-major schedule (4 outer trials per rung), 100 ms
warm child-side batches, `signalFloorMultiplier := 1.0` (the host's spawn floor is about
40 ms; see the bench module), Lean 4.37.0-rc2. Each run's bench source is retained as a
patch against a commit on `main`: `runN.source.patch` applies to that commit and
reproduces the measured `bench/HexCoverings/Bench.lean` and `lakefile.lean`.

Runs 1–3 were measured on the historical base `9486e4a75`. Every `HexCoverings` source
file is that commit's, with SHA-256s in run1's context.

* [run1.jsonl](data/hexcoverings-bench/run1.jsonl) (log, [context](data/hexcoverings-bench/run1.context.json),
  [source](data/hexcoverings-bench/run1.source.patch)): the first 18 registrations,
  `LEAN_BENCH_HOST=shared-build-host taskset -c <cpu> .lake/build/bin/hexcoverings_bench run --filter Hex.Coverings.Bench --export-file reports/data/hexcoverings-bench/run1.jsonl`.
* `run2-<name>.jsonl` (logs, [context](data/hexcoverings-bench/run2.context.json),
  [source](data/hexcoverings-bench/run2.source.patch)): the 8 registrations whose run1
  schedules ended in cap kills, rerun with `run Hex.Coverings.Bench.<name>`. The per-call
  cap also covers the child's preparation (search plus `refutationAuto`, which exports and
  checks, plus a second export), and every run1 cap kill except `searchCoefficient`'s and
  `projectDense`'s was preparation: run1's `exportAtoms` was killed at `k = 64`, where run2 times the export at
  6.0 s. The plan correction raised those caps to 900 s (`searchCoefficient`: 120 s) and
  lets the replay preparation reuse `refutationAuto`'s certificate instead of exporting
  twice. The timed operations, schedules and trial counts are unchanged. Run1's samples
  and verdicts are retained.
* [run3-produceWitness.jsonl](data/hexcoverings-bench/run3-produceWitness.jsonl) (log,
  [context](data/hexcoverings-bench/run3.context.json),
  [source](data/hexcoverings-bench/run3.source.patch)): `produceWitness` on a corrected
  family. The `sizes produce` inventory showed that run1's pair has a degenerate
  subresultant chain of 7 steps for every `d ≥ 8`, whereas the model counts `d` steps.
  The family was replaced by `densePair`, whose chain is normal.

Runs 4–5 were measured on the current base `5b4e41d98`, which changes compiled
`HexMvPoly` multiplication and `HexMvGcd` arithmetic relative to `9486e4a75`. The
`HexCoverings` sources are unchanged.

* `run4-<name>.jsonl` (logs, [context](data/hexcoverings-bench/run4.context.json),
  [source](data/hexcoverings-bench/run4.source.patch)): the 9 new registrations; `projectDense`,
  which now times `collinsRawM`, the search's projection path, instead of `collinsRaw`;
  `produceWitness`, whose declared model was rederived (below); and `searchCoefficient`
  adjacent to `liftCoefficient`, with the same command shape as run2.
* [run5-produceWitness.jsonl](data/hexcoverings-bench/run5-produceWitness.jsonl) (log,
  [context](data/hexcoverings-bench/run5.context.json),
  [source](data/hexcoverings-bench/run5.source.patch)): the single unchanged rerun of the
  inconclusive `produceWitness`.

Declared models changed on retained data. `produceWitness` was declared `Θ(d⁴ log d)`
in runs 1 and 3 and is now `Θ(d⁴)`: the `log d` factor came from tree-map insertion,
which the compiled multiplication does not do. `searchCoefficient` was declared with
the cited bound `O(b²)` in runs 1, 2 and 4 and is now a representative observation (no
derived model). Their retained JSONL carries the verdicts computed against the formulas
in force at the time. The derivations for `projectDense` and the interleaved families were
rewritten without changing their formulas; `projectDense`'s `d⁶` is now labelled an
operation count with no timing claim (finding (b)).

`verify` (CI settings) passes all 27 registrations, also with `LEAN_ABORT_ON_PANIC=1`,
in 0.6 s on a leased core.

## Verdicts

β is lean-bench's residual log-log slope against the declared model; "local" lists the
exponents between adjacent rungs' medians. Times are medians at the largest completed rung.

| Registration | Claim | Rungs (run) | Largest | β | Local exponents | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| `evalAt` | model `d` | 64–1024 (1) | 72.3 ms | +1.00 | 2.03 1.99 1.97 2.04 | **open: Θ(d²), defect (a)** |
| `checkRationalModel` | model `d` | 64–1024 (1) | 34.6 ms | +0.97 | 1.85 1.96 1.95 1.99 | **open: Θ(d²), defect (a)** |
| `checkAlgebraicModel` | model `d²` | 32–512 (1) | 735 ms | +0.88 | 2.62 2.79 2.90 2.95 | **open: Θ(d³), defect (a)** |
| `projectDense` | operation count `d⁶` | 2–5, cap at 6 (4) | 957 ms | — | 6.19 11.94 18.46 | **open: superpolynomial, defect (b)** |
| `searchCoefficient` | representative | 256–16384, cap at 65536 (4) | 17.6 s | −0.84 | 1.00 1.08 1.41 | **open: rational construction (c)** |
| `liftCoefficient` | representative | 256–16384, cap at 65536 (4) | 16.7 s | −0.86 | 0.99 1.05 1.40 | **open: rational construction (c)** |
| `checkDegreeDrop` | model `k²` | 4–32 (4) | 554 ms | +0.55 | 1.92 2.51 3.22 | reduced (d): 172 ms, β +0.02 to +0.05, local 1.74 2.14 2.19 |
| `exportAtoms` | model `k²` | 16–256 (2) | 98.5 s | −0.01 | 1.93 1.95 2.00 2.04 | consistent |
| `checkAtoms` | model `k²` | 16–256 (2) | 1.32 s | +0.01 | 1.92 2.02 2.07 1.94 | consistent |
| `liftAtomsRational` | model `k` | 64–1024 (4) | 429 ms | +0.00 | 0.98 1.00 1.04 0.95 | consistent |
| `liftAtomsAlgebraic` | model `k` | 64–1024 (4) | 1.45 s | +0.00 | 0.95 1.00 1.00 1.02 | consistent |
| `projectRepeated` | model `k²` | 16–256 (4) | 201 ms | +0.10 | 1.96 2.02 2.08 2.21 | consistent |
| `checkRepeatedRoots` | model `k²` | 16–128 (4) | 333 ms | −0.04 | 1.92 1.97 1.97 | consistent |
| `searchDegreeDrop` | model `k²` | 4–32 (4) | 1.10 s | −0.05 | 1.86 1.95 2.04 | consistent |
| `exportDegreeDrop` | model `k²` | 4–32 (4) | 9.02 s | −0.06 | 1.78 1.96 2.06 | consistent |
| `produceWitness` | model `d⁴` | 4–32 (4, 5) | 730 / 822 ms | +0.29 / +0.29 | 4.81 4.05 4.10 / 4.75 4.10 4.10 | **open: unattributed excess (e)** |
| `searchAtoms` | model `k²` | 16–256 (1) | 262 ms | −0.96 | 0.99 1.03 1.04 1.07 | explained: finite range |
| `searchRepeatedRoots` | model `k²` | 16–256 (4) | 276 ms | −0.95 | 0.99 1.03 1.04 1.08 | explained: finite range |
| `searchChain` | model `n³` | 4–64 (1) | 1.49 s | −0.73 | 1.66 1.91 2.23 2.69 | explained: finite range |
| `searchChainReversed` | model `n³` | 4–64 (1) | 1.54 s | −0.74 | 1.64 1.87 2.21 2.72 | explained: finite range |
| `exportChain` | model `n³` | 4–64 (2) | 8.62 s | −0.93 | 1.92 2.01 2.06 2.15 | explained: finite range |
| `checkChain` | model `n³` | 4–64 (2) | 693 ms | −0.28 | 2.12 2.41 2.68 3.07 | explained: finite range |
| `checkCoefficient` | cited bound `b²` | 128–4096 (2) | 0.43 ms | −1.59 | 0.02 … 0.80 | bound satisfied |
| `searchInterleaved` | representative | 4–32 (1) | 615 ms | +0.50 | 1.18 2.72 3.54 | descriptive |
| `searchInterleavedAlgebraic` | representative | 4–32 (1) | 1.86 s | +0.62 | 1.42 3.04 3.27 | descriptive |
| `checkInterleaved` | representative | 4–32 (2) | 89.0 ms | −0.77 | 2.00 2.23 2.47 | descriptive |
| `checkInterleavedAlgebraic` | representative | 4–32 (2) | 455 ms | −0.88 | 2.08 2.13 2.15 | descriptive |

The harness verdict is `consistent_with_declared_complexity` for the eight rows marked
consistent and `inconclusive` for the others. Superseded rows, retained in their files:
run1 `projectDense` (`collinsRaw`, historical base; 1.26 s at `d = 5`, local 6.3 11.8
18.5), run1–2 `searchCoefficient` (19.9 s at 16384, local 1.01 1.04 1.43), run1
`produceWitness` (degenerate family) and run3 `produceWitness` (historical base, 890 ms
at 32, local 4.70 4.06 4.08).

## Open findings

**(a) Per-term linear powering in the replay checkers (`evalAt`, `checkRationalModel`,
`checkAlgebraicModel`).** `BPoly.evalAt` (`HexCoverings/RootCount.lean`) computes
`Σ_k p_k · powZ a k · powZ d (deg - k)`, and `LiteralSample.termValue` (`Sample.lean`)
computes `powZ a eᵢ` for every term; `powZ` is linear recursion. A degree-`d` evaluation
therefore performs `Θ(d²)` polynomial products, against `Θ(d)` for Horner's rule or one
running power. With bounded operands (`evalAt` at `a = d = 1`, and the rational model at
`x = -1`) the observed exponent is 2.0 at every rung against the declared 1. At the
algebraic sample `θ = √2` (`a = t`, so each product costs the current length) the
predicted `Θ(d³)`, against Horner's `Θ(d²)`, appears as local exponents rising to 2.95. Measured: 72 ms
for one degree-1024 endpoint evaluation and 735 ms for one degree-512 model check. The
fix landed in #11551, after these runs; the three rungs are rerun on a base that has it.

**(b) Laplace determinants in the compiled projection (`projectDense`).** The search
projects through `collinsRawM` (`HexCoverings/Projection.lean`), which evaluates every
principal subresultant coefficient with `Poly.detSquare` = `SubresultantMinor.det`, a
first-row Laplace expansion whose own docstring says "its factorial recursion is not an
executable resultant algorithm". On this raw projection fixture, local exponents are
6.19, 11.94 and 18.46 (×12, ×30, ×62 per step) against the subresultant-chain model's
`d⁶` (×3.8 from 4 to 5), and `d = 6` exceeds the 10 s cap in all four trials. The
declared `d⁶` counts unit-cost integer operations of the subresultant-chain algorithm:
`O(i j (i + j)²)` for reducta of degrees `i > j`, including the first pseudo-division's
degree gap and intermediate coefficients of `x`-degree `O(i + j)`; the integers have
at least `Θ(log d)` bits, since the derivative's coefficients reach `d (d + 2)`; the
bench module bounds the minors' entries but not the later chain intermediates. That
sketch covers normal chains at unit cost, and this fixture's chains are not all normal
(derivation and caveats in the bench module). No independently derived timing model or
cited timing bound covers this family, so the registration labels `d⁶` an operation count
of the intended chain, retained for paired sampling with a descriptive fitted verdict and
no timing-scaling claim; the observed rungs do not fit the declared `d⁶` curve. The run4
row was measured under the earlier `d⁶` model label; its samples are unchanged. The Laplace
evaluation was an open implementation defect when these rungs were measured (fixed since,
below). The producer-complexity PR (branch `w22e-coverings-producer`) computes the `j = 0` coefficients of nonzero inputs
at their degrees by Brown's sequence; the fix for the remaining `j > 0` principal subresultant
coefficients is the separate chain-PSC work, which computes all of them from one
subresultant chain. The `projectDense` rungs are rerun once both land. `Chain.produce`, Brown's chain in this
library, takes 0.73 s for one generic pair at `d = 32` (`produceWitness`).

The checker's and lifting's own compiled bodies now read their principal subresultant
coefficients off the same Brown runs as the producers. `Cert.projection`,
`Covering.cross`, `Chain.laplace` (through `Poly.pscAt`, as `eliminant`), `collinsRaw`
and `crossRaw` have `@[csimp]` twins proved equal on all inputs, and their kernel bodies
are unchanged. `Poly.pscM` (HexCAD's `resultantsM` and `primCertM`) then took zero inputs
and indices above `0` at the inputs' degrees through `DensePoly.pscsM`. Paired AB/BA runs
(data and commands in [hexcoverings-det-twins](data/hexcoverings-det-twins/context.json),
`summary.txt`; main `fd531344a` against the branch, one leased core) measured the
following. Compiled `checkRefutationWith .collins`, summed over the 20 corpus
refutations, is 0.60 times main (0.59–0.61, six trials; 17.9 against 29.8 ms).
`Cert.projection` of `[y⁸ - 2, 8 y⁷]` takes 0.13 ms and of `dense 8` takes 12.3 ms,
where main exceeds the 1800 s cap in both trials. A zero input against a degree-11
input in `Poly.pscM` takes 14 µs against main's 25.0 s, an `11 × 11` Laplace
expansion. Both fixture emitters are unchanged end to end (1.01 and 0.98 times), with
byte-identical output. On a 42-member family in ten variables taken from a
covering search (`w12bnd-8-42.txt`, projected in coordinate 8), `collinsRaw 8` takes 426 s against main's 1466 s (0.29 times, two trials;
identical results); the remaining time is not attributed here. Kernel replay of the
`KernelRefutations` theorems and `nra` goals, whose kernel bodies are unchanged, is 1.04
times main (four trials, 0.64–1.08; the 0.64 is main's first, cold run). `Poly.detSquare`
and `Poly.psc` are now kernel-only specifications with no compiled body, and the monadic
Laplace expansions are gone; compiled code computes a single coefficient at the views'
degrees with `Poly.pscAt` (closed forms, Brown's resultant, direct expansions of at most
`3 × 3`, or a Brown run stopped at its index; SPEC `hex-coverings`).

**(c) Rational construction dominates the coefficient ladder (`searchCoefficient`,
`liftCoefficient`).** The adjacent run4 registrations attribute the search's cost to
lifting: `liftCoefficient` takes 95–100% of `searchCoefficient` at every rung (139.5
against 139.2 ms at `b = 256`, 2.38 against 2.50 s at 4096, 16.7 against 17.6 s at
16384). Comparing the two roots, about `2^{-2b}` apart, is therefore a small part, and so
is `pruneCover`. A stage split of one atom's lifting (`hexcoverings_bench split b`,
wall-clock, one call each, on a leased core) narrows it further. It was built on base
`5b4e41d98` from the `split` subcommand as committed with this report; run5's source patch
predates its `specialize` and `sign` probes, so no retained patch covers it.

| Stage, `b = 256` / `4096` | ms |
| --- | --- |
| `realRootsZ` of `B x - (B + 1)` (factorization and isolation) | 0.76 / 9.8 |
| `RealAlgebraicNumber.ofRat ((B + 1)/B)` | 0.58 / 6.1 |
| `specialize #[] P` (two coefficients `B`, `-(B + 1)`) | 40.5 / 660 |
| `Sample.sign` at `x = 2` (value `B - 1`) | 17.1 / 298 |
| `atomConflicts` (both atoms) | 154 / 2664 |

At a rational sample, `Sample.eval` returns `RealAlgebraicNumber.ofRat (evalRat …)`, so
`specialize` and every `Sample.sign` build a canonical algebraic number for each
rational value (`AlgebraicPoly.Common.rational?`, then `AlgebraicRoot.exactEliminant?`).
For an integer of magnitude about `2^b` that construction costs about 20 ms at 256 bits
and 330 ms at 4096, against 0.6 ms for `(B + 1)/B`, whose magnitude is about 1. Its cost
grows about linearly in `b` up to 4096 bits and faster beyond. The profile of
`liftCoefficient 4096` is GMP copies, shifts and additions under dyadic arithmetic
(`__gmpn_copyi`, `__gmpz_init_set`, `__gmpz_mul_2exp`, `lean_nat_big_shiftl`,
`Dyadic.add`/`mul`). This is consistent with an isolation of the value's root that
descends a number of levels proportional to its bit length from a root bound, but the
level count is not established here, so no model is declared. The consumers need only the
rational and its sign: `rootsWith` reads the coefficients back with `toRat?`, and
`Sample.sign` takes `.sign` of the constructed number. The same construction appears in
export's `bracket`, which builds `ofRat` of both dyadic endpoints at every precision it
tries. Open as a source defect; not changed here.

**(d) List lookups in the replay checker (`checkDegreeDrop`).** Declared `Θ(k²)` for the
`Θ(k²)` bounded facts (308, 1068, 4032 and 15616 at `k = 4, 8, 16, 32`, approaching `15k²`: 28%, 11%, 5% and 1.7% above it, `sizes.jsonl`). Observed local exponents
rise to 3.22. The level-1 family of this certificate is the `Θ(k²)` factors of the
projection, and the checker addresses it positionally and searches it linearly:
`countOf` reads `fam[k]?` (list indexing), `lookup` scans a point's counts with `find?`,
`childOK` does both for each member of the section child, and `requiredMcProjection`
deduplicates by `List.eraseDups`. The section child over `x = 0` carries the projected
members, the whole `Θ(k²)`-member family, so its indexed reads and count lookups alone can
reach `Θ(k⁴)`. The source establishes these terms. A flat profile of 40 checks at `k = 32`
agrees with them: `List.get?Internal` 11.5%, the `List.any` of `eraseDupsBy` 10.2%, the
`List.beq` inside `Cert.lookup` 9.7%, `List.lengthTR` 4.6%, and 5.4% in a `List.beq` under a
compiler specialization of `List.eraseDups` that carries the name `Covering.cross`.
`cross` belongs to the Collins branch, and these certificates use McCallum, so that
symbol is a specialization shared by name. The flat profile does not identify its caller;
McCallum's path deduplicates the same type in `requiredMcProjection`.

Reduced. The compiled checker now runs `childOK`, `required` and `requiredMcProjection`
through `@[csimp]` replacements (`childOKImpl`, `requiredImpl`, `requiredMcProjectionImpl` in
`HexCoverings/Covering.lean`), proved equal to the definitions, so the kernel definitions and
the accepted certificates do not change. `childOKImpl` reads the family as an array and a
point's counts through a hash map of its facts (`Cert.countTable`, equal to `lookup` by
`countTable_getElem?`). `requiredImpl` does the same at every chain point and also reads the
chain's defining members from an array. `requiredMcProjectionImpl` reads the members of each
required family from an array (`mcProjectionsArr`). The last two deduplicate with the hash-set
`eraseDupsOn`. Costs count a polynomial hash or comparison as one step; each really costs the
polynomial's size. The bounds are of the replaced reads and deduplication; both versions also
visit every child, and the replacements first convert the family (`O(F)`).
- `childOK`, for a child with `m` members of an `F`-member family and `c` facts at its point:
  from `O(m (F + c))` list steps and comparisons to `O(F + c + m)` expected hash operations.
- `required`, with `r` count reads, `L` chain points, and `s` listed singletons and pairs of
  which `D` are distinct: from `O(r (F + c + L) + s D)` to `O(F + c + L + r + s)`, with `c` now
  the facts at all chain points.
- `requiredMcProjection`, for `n` required families and `P` projected entries with `D'`
  distinct: from `O(n F + P D')` to `O(F + n + P)`, besides the projections themselves.

At the level-1 section child of this certificate, `m`, `F`, `c`, `r`, `s` and `n` are all
`Θ(k²)`, so these terms fall from `Θ(k⁴)` to `Θ(k²)`. In paired AB/BA runs on one leased CPU
(`reports/data/hexcoverings-replay-lookups`), `checkDegreeDrop` takes 0.967, 0.843, 0.647
and 0.303 times the previous time at `k = 4, 8, 16, 32` (566 ms to 172 ms at `k = 32`). The
local exponents move from 1.93 2.54 3.27 to 1.74 2.14 2.19. lean-bench's verdict moves from
inconclusive in every run (β +0.57 to +0.59) to consistent with `Θ(k²)` in every run on these
rungs (β +0.02 to +0.05). Both arms were measured on #11609's base, before #11614's
compiled coefficient split (`McCallum.bucketsImpl`), which the replay also calls. Some per-member reads of the checker
still scan lists:
- `members.all (· < fam.length)` in `checkNode`, which is `Θ(k⁴)` list steps at the level-1
  section child if the length is recomputed for each member;
- `lookup` in `checkSector`;
- `countOf` in `Cell.mem` and the chain-point checks;
- the projection-member checks (`Prod.check`).
Those are kernel-facing definitions and are not changed by these replacements (the sector
check is addressed below). `checkAtoms`, whose children
have few members, is unchanged (0.985–1.014). Kernel replay of the `KernelRefutations`
theorems and the `nra` goals gives per-case medians of four paired ratios of 0.76–1.08
(median 1.011), against 0.895–1.035 in an A/A control on the same schedule. The kernel checks
identical definitions in both arms; the widest case is `refutation0` (pairs 0.54–1.04).

**Sector scans.** Of the reads listed above, `checkSector` made `fam[g]?` and one or two
`lookup`s per member: one per finite bound, or one at the cell's point when both ends are infinite. The sector check now runs as `checkSectorWalk` in both checkers. With increasing members, as
the exporters now list them, one structural walk along the family reads each member's polynomial.
It reads the member's count at the cell's point and at both bounding chain points from the fact
at the same position among that point's facts of the level, where the exporter lists the
family's facts in family order. It falls back to `lookup` for a fact out of place, and to
`checkSector` for members out of order. Every fact of a checked point is checked, so two facts
of one member agree on what the sector check reads (`Cert.Coherent`), and the walk is proved
equal to `checkSector` (`checkSectorWalk_eq`). Through the full checkers, where every point's counts come from
`Point.counts`, acceptance is unchanged for every certificate; the proofs read `Sees` in its
membership form. `fam.length` is hoisted in `checkNode` (`reports/data/hexcoverings-scans`).

| read | before | after |
|---|---|---|
| `checkSector`, `m` members, `F`-member family, `c` facts per point | per member: `fam[g]?` (`O(F)`) and a `lookup` (`O(c)`) at each finite bound's chain point, or at the cell's point when both ends are infinite, besides finding the bounding chain points | with increasing members and each point's facts of the level aligned with the family: `O(F)` per child once the bounds and the level's first fact are found, with positional reads at up to three points per member, plus a failed positional read and one `O(c)` `lookup` per misplaced fact; members out of order: the old cost after an `O(F)` walk |
| `members.all (· < fam.length)` | `O(m)` comparisons, with `fam.length` recomputed if the kernel does not share it | `O(m)` comparisons after one `fam.length` in the source; whether the kernel shared it before was not established |
| `countOf` in `Cell.mem`, `aboveLo`, `isRootOf` | one call (family indexing and a `lookup`) per existing bound per cell membership test, repeated for each ancestor by `memPath` | unchanged; not per member |
| `Prod.check` factor reads | `O(j + m + k)` per factor | unchanged; about 0.4% of the corpus kernel time (below) |

A kernel micro-benchmark compared encodings of the family-index access alone, with a
trivial predicate on each member read and no point facts (`reports/data/hexcoverings-scans/kenc/gen.py`, run by `kenc/run.sh`
on one leased core; every raw time is in `kenc/raw.txt`). Each entry is the median in ms of 5
declaration checks in one process, for a family of the size in the header. The index list is half
that size: sorted distinct indices for the sorted rows, and random indices with replacement for
the unsorted rows. A dash marks a case that was not run. The merge walk is the prototype of the
encoding used.

| encoding | 64 | 256 | 1024 | 4096 |
|---|---|---|---|---|
| sorted: base | 16.6 | 400 | 8020 | - |
| sorted: trie | 15.0 | 103 | 871 | 5438 |
| sorted: merge | 3.7 | 15.4 | 84.4 | 458 |
| sorted: zip | 8.5 | 37.1 | 245 | 1290 |
| sorted: sort+merge | 16.3 | 103 | 743 | 4090 |
| unsorted: base | 15.7 | 316 | 6690 | - |
| unsorted: trie | 14.2 | 89.9 | 796 | 4751 |
| unsorted: sort+merge | 16.2 | 102 | 741 | 4043 |

The corpus certificates have small sector subfamilies: 501 sector children carry 615 members
in all, some none. Every one is in order, and no read falls back (`scan-count.csv`). Four paired AB/BA trials
on one leased core (`pairs-*.csv`, `summary.txt`) gave these kernel ratios:
- the replay suite: per-case medians 0.969–1.076, median 1.020;
- the Collins and `refutationAuto` refutations of every unsat corpus case: 0.902–1.107, median
  0.986, and 1.002 and 1.009 on `sphere-product`, the largest (14–15 s);
- the whole kernel check of `nra`'s certificate for IMO 1964 P2 (`imo1964p2.prop`, CPU time,
  fresh processes): 1.032, range 0.993–1.036.
The pairs show no clear overall kernel change. The two largest corpus checks are at parity
(`sphere-product`, 1.002 and 1.009). Individual medians range from 0.902 to 1.107, with
`auto/tower8` (1.107) and `two-squares` (1.076, all four pairs above 1) the slowest. Each arm
checks its own export, and the exports differ in member order (three corpus certificates and
`imo1964p2`). The raw exports differ in three corpus cases across four export formats (12 rows). For the
corpus, normalizing member order and keying each product and chain certificate by what it
certifies, keeping multiplicities, gives matching normalized hashes for all 80 exports, with no
repeated members (`fixture-diff.txt`). The normalizer pairs each cover's products with its projection
members only after checking that they are equally many above level 0, as the checker requires,
and stops with an error otherwise; it pads the chain certificates to the required families
with the empty certificate, as the checker does. Both arms pass that check on all 80 exports; `imo1964p2` has only a whole-expression hash and no
normalized comparison. The quadratic term the walk removes appears only with large sector subfamilies,
which these certificates do not have.

The compiled checker runs the same walk. In lean-bench AB/BA pairs (4 trials, one leased core),
`checkDegreeDrop` took 1.015, 1.015, 0.927 and 0.816 times the base at `k = 4, 8, 16, 32`
(177 ms to 144 ms at `k = 32`), and `checkAtoms` took 0.968–1.013 (`pairs-checkDegreeDrop`,
`pairs-checkAtoms`).

`Prod.check`'s factor reads were profiled before any change to them. Every projection product
of the corpus's Collins and McCallum refutations was kernel-checked twice as its own
declaration: the whole `Prod.check`, and the factor reads alone. Over 655 products with 563
factors, the reads took 314 ms against 1686 ms for the checks (`prod-lookup.csv`). That figure
includes each declaration's fixed cost, about 0.17–0.19 ms for a product with no factors.
Measured standalone, all product checks come to about 2.1–2.3% of the corpus's whole kernel
checks (74–82 s per trial for arm B), and the reads to about 0.4%. Standalone timings include
fixed costs and do not bound the reads' share inside the embedded checks, but they show no
sign that the reads matter, so the per-cover index trie was not built.

Export of the same family has the analogous linear scans. Each node maps its boundary
members to family indices with `fam.findIdx?` (`exportCoverM`,
`HexCoverings/CoveringExport.lean`). For the level-1 section child, whose boundary is the
`Θ(k²)`-member family, that is `Θ(k²)` scans making `Θ(k⁴)` polynomial comparisons,
each usually decided at the first term. `exportDegreeDrop` keeps the quadratic model as
the intended work. Its observed exponents (up to 2.06) are consistent with that model on
this schedule, but the total time alone does not say which of the scan and the per-fact
`bracket` cost dominates, and the model does not cover the scan. `searchDegreeDrop`
agrees with `Θ(k²)`. The replay terms are reduced above. On main, the export's `fam.findIdx?`
scans are replaced by `indexOf` hash maps (#11595), which neither arm of that export measurement contains (both sector-scan arms above have it).

**(e) Unattributed excess in `produceWitness`.** Declared `Θ(d⁴)` integer operations
(derivation in the bench module: `mulDense` products and leading-term exact division, no sorting), accepted as a
unit-cost count. The exact step count `Σ_j j (d - j)² = d²(d² - 1)/12` gives local exponents
4.07, 4.02 and 4.00. Both runs, run4 and run5, show 4.1 at the top two segments and 4.8
from 4 to 8, and both are retained; the harness verdict stays `inconclusive` after the one
permitted rerun. The excess is not attributed. Two effects below the unit-cost count
change the per-product constant across the schedule, and neither is quantified here.
First, the integers grow: the largest coefficient of the chain has 18, 40, 91 and 209 bits
at `d = 4`, 8, 16 and 32 (`max_bits`, `sizes produce`), so from `d = 8` some products leave
Lean's unboxed scalar `Int` (below `2^63`) for GMP objects. Second, `mulFast`
(`HexMvPoly/Operations.lean`) sends products with fewer than 32 term products, or a
single-term factor, through `ofTerms`, which sorts, rather than the dense box. The short
coefficients of the early steps pass that test, and so do most products at `d = 4`, where a
coefficient has about four terms (`sizes produce`). The mix of the two paths therefore
shifts with `d`. The inventory (`sizes produce`) confirms a normal chain: `d - 1` steps, with `x`-degrees
`2(d - j) + 1` except that the degree-16 chain has 8 and 10 where 9 and 11 are expected.

**Export cost per fact.** `exportAtoms` agrees with its model, but its constant is large:
98.5 s at `k = 256` for 198,404 facts, 0.50 ms per fact, nearly the same at every rung
(0.46 ms at `k = 16`). `exportChain` likewise spends 0.45–0.53 ms per fact. In `factOf`,
each fact calls `bracket`, which builds canonical numbers for its endpoints (see (c)),
with `rootsOver` of its member over the prefix. This re-isolates (and, for integer
specializations, re-factors) the same member's roots at every point of the covering. The
profile's leading Lean symbols are root isolation (`Seed.near`, `DyadicSquare.subdivide`)
and dyadic arithmetic. The constant matters at these sizes, but it is not a scaling
defect.

## Explained dispositions

**`searchAtoms`, `searchRepeatedRoots`.** Declared `Θ(k²)` from `pruneCover` and
`cellSlots`; observed `Θ(k)` throughout, about 1 ms per atom. That is the lifting
constant: `liftAtomsRational` spends 0.42 ms per atom on the same per-atom work (isolation,
two sector points and signs). The quadratic `pruneCover` work at `k = 256` is about `515²`
slot updates, well under a millisecond, so the quadratic term cannot dominate before `k`
is in the tens of thousands. Faster than the model, from nonnegative lower-order work. The
triple roots cost 5% (276 against 262 ms at `k = 256`; different runs and bases).

**`searchChain`, `searchChainReversed`.** Declared `Θ(n³)` (atom signs at each sample).
Local exponents rise monotonically from 1.6 to 2.7, the shape of a cubic leading term
under a large linear per-level cost (projection, factorization and sample operations on
`Poly n`). Reversing the variable order changes the cost by under 5% at every rung,
with the same cell count (`2n`). No excess growth.

**`exportChain`.** Declared `Θ(n³)`: `Θ(n²)` facts (exactly `4n² + 4`, from `sizes`), each
specializing a linear member in `j ≤ n` coordinates. Observed `Θ(n²)` with an almost
constant cost per fact (0.45 ms at `n = 4`, 0.53 ms at 64): the per-fact bracket and
root isolation above dominate the `Θ(j)` specialization in this range.

**`checkChain`.** Declared `Θ(n³)`; local exponents 2.12, 2.41, 2.68, 3.07, reaching the
model at the top rungs. Finite-range lower-order work.

**`checkCoefficient`.** Cited bound `O(b²)` for a bounded number of operations on `O(b)`-bit
integers (schoolbook products and Euclidean gcd, Knuth TAOCP 2 §4.3.1, §4.5.2). The
certificate has 2 cells and 8 facts at every rung, so the shape is fixed. The check stays
under 0.5 ms up to 4096 bits, faster than the bound, which lean-bench cannot yet check
one-sidedly. The replay ladder ends at 4096 because export fails from `b = 16384`:
`bracket` starts at 8 bits and doubles with fuel 12, so it last tries 16,384 bits, and the
two roots are about `2^{-2b}` apart.

**Lifting (`liftAtomsRational`, `liftAtomsAlgebraic`).** Both are `Θ(k)` as derived. The
algebraic prefix costs 3.4 times the rational one per atom (1.42 against 0.42 ms). It
adds evaluation in `ℚ(√2)`, the eliminant path of `rootsOver`, and two candidate roots
filtered by interval evaluation and `fieldRoot?`.

**Repeated projection support (`projectRepeated`).** `Θ(k²)` raw members (779 at `k = 16`
to 166,019 at 256, `sizes.jsonl`) normalize to the single member `x`. The hash-set
deduplication of `normSetM` keeps the projection at `Θ(k²)`. The list-based `insertNew`
of `collinsRaw` would be quadratic on this fixture too, because the list it searches never
holds more than one member. The top segment's 2.21 is still within the `consistent`
verdict.

**Repeated roots and degree drops.** `checkRepeatedRoots` agrees with `Θ(k²)`. Its certificate
differs from `atoms`' only in the exponent 3 of the conflict products and the order of
their factors (literal diff at `k = 2`), so its byte counts equal those of `atoms` at every
rendered rung. `searchDegreeDrop` and `exportDegreeDrop` agree with `Θ(k²)` on this
schedule. The export path also contains `Θ(k²)` linear scans (`fam.findIdx?`) making
`Θ(k⁴)` comparisons, and the
replay's list lookups exceeded the model. Both are under finding (d).

**Representative families (`*Interleaved*`).** Their formulas are operation counts with
descriptive verdicts and no timing-scaling claim; the bench module derives the source
operation bounds from the executed paths. Search: `Θ(d²)` operations on
`O(d log d)`-bit integers from the `Θ(d)` sector signs, each `evalRat` with individual
powers, at rational samples in both variants, plus the factorizations. That count is
partial: every rational sign also builds `RealAlgebraicNumber.ofRat` of the value and
reads its sign, the construction of finding (c). The values have `Θ(d log d)` bits (at
`x = -1` the even-root atom's value is `∏ (2i + 1)`), and the construction's cost in the
bit length is not bounded. Replay: `Θ(d²)`
bounded fact checks, at rational chain points for `checkInterleaved` and quadratic ones for
`checkInterleavedAlgebraic`, plus `Θ(d³ log d)` operations from the conflict signs and
product checks of the high-degree atoms at rational conflict samples. Observed local
exponents: search up to 3.5, replay 2.0–2.5. The replay agrees with its bound. The search
is recorded as an observation only, since its count leaves out the `ofRat` constructions.

## Export root isolation

Export isolated each family member's roots once for the covering's stack and then again in
every fact that needed a bracket (`factOf`), so a covering with `p` points and `r` requested
facts per point could run up to `p · r` further isolations. Export now isolates each member
once per covering and passes those roots to every fact (hex-coverings § Search, termination
and fall-through). Paired AB/BA runs, 6 trials on one leased CPU, arm A main and arm B the
change (`reports/data/hexcoverings-shared-roots`, `ExportTime.lean`). For the refutation
formats the timed interval is the export call plus rendering the certificate's Lean literal
and hashing it; HexCAD's `certify` is timed end to end. Medians of the paired B/A ratio, from
`summary-2.txt`:

| case | Collins | McCallum | `Cert` format |
|---|---|---|---|
| `atoms 128` (one level, 128 interval atoms) | 0.574 | 0.575 | 0.575 |
| `shift 32` (the same in `y - x`, over the sector `x > 0`) | 0.700 | 0.703 | 0.700 |
| `surd 32` (`shift 32` with `x > 0` replaced by `x² = 2`) | 0.243 | 0.245 | 0.238 |

In `surd k` the `y` facts bracket over an irrational prefix and the sections `x = ±√2` bound
the path cells, so the isolations that are now shared are expensive; the ratio falls from
0.33 at `k = 8` to 0.24 at `k = 32`. These runs do not attribute the remaining time. Over the
refutation corpus cases whose arm-A median is at least 5 ms the median ratio is 0.60 (0.49 to
0.79); HexCAD's `certify` over the same cutoff takes 0.76 (0.69 to 0.90), and 0.78 (0.69 to
0.91) over all its cases. Above the 5 ms cutoff no case's median ratio in the second run
exceeds 0.90. The 39 cases below the cutoff have medians from 0.586 to 1.003 (median 0.782);
the few above 1 are sub-millisecond exports, such as `random3-7` in the `Cert` format (1.003)
and the near-zero `constant-false` exports in the first run. In every pair both
arms produced the same refutation literal hash, and for HexCAD the same operator and cell
counts; the committed fixtures and kernel modules regenerate byte-identical.

## Certificate bytes

Certificate size is deterministic, so it is recorded by `lake exe hexcoverings_bench
sizes` ([sizes.jsonl](data/hexcoverings-bench/sizes.jsonl)) as exact byte counts of the
literal text `Literal.Covering.cover` (what the kernel replay elaborates), with cell,
chain-point, node and fact counts. It is not timed and carries no lean-bench verdict. The
families of runs 1–3 were sized on the historical base, and `repeated`, `repeatedRoots`,
`degreeDrop` and `produce` on the current base. The size model follows from the format:
every root-count fact carries its chain, two bracket sides and endpoint sign lists, and
every `SignWitness` carries an `IntTarskiCertificate`, so bytes are proportional to facts.

| Family | Facts | Bytes | Bytes per fact |
| --- | --- | --- | --- |
| `atoms` 16 / 64 | 884 / 12,740 | 6.4 MB / 92 MB | 7,285 / 7,223 |
| `repeatedRoots` 16 / 64 | 884 / 12,740 | 6.4 MB / 92 MB | 7,285 / 7,223 |
| `chain` 4 / 64 | 68 / 16,388 | 0.51 MB / 121 MB | 7,482 / 7,403 |
| `chainReversed` 4 / 64 | 68 / 16,388 | 0.51 MB / 122 MB | 7,507 / 7,436 |
| `degreeDrop` 4 / 32 | 308 / 15,616 | 2.5 MB / 122 MB | 7,975 / 7,787 |
| `interleaved` 4 / 32 | 128 / 8,192 | 0.94 MB / 59 MB | 7,355 / 7,224 |
| `interleavedAlgebraic` 4 / 32 | 248 / 16,320 | 2.8 MB / 184 MB | 11,423 / 11,304 |
| `coefficient` 128 / 4096 | 8 / 8 | 69 KB / 277 KB | 8,682 / 34,671 |

The literal is rendered only up to 20,000 facts. `atoms` 128 and 256 (50,052 and 198,404
facts) and `repeatedRoots` 128 record their counts with `certificate_bytes: null`, about
360 MB and 1.4 GB at the measured rate. Facts grow as the models predict (`4n² + 4` for
`chain`, `8d²` for `interleaved`, about `3k²` for `atoms`, about `15k²` for `degreeDrop`),
and bytes per fact stay constant to within 3%, so bytes are `Θ(facts)`. For `coefficient`
the fact count is fixed and the bytes grow linearly in `b`, because the coefficients and
dyadic brackets are written in full.

The constant is large: about 7.2 KB per fact for a linear member at a rational sample. A
fact holds `2·|chain| + 3` direct sign witnesses (bracket sides, endpoint signs and
`atPoint`), plus the chain's `headLead` and one `nextLead` per step. A linear member's
two-polynomial chain has one step, so it has nine witnesses. Every witness decided without a
Tarski query (zero or constant remainder, an enclosure-decided sign, or `filler`) stores
the sample's own count certificate `s.count` (`RefuteExport.valueWitness`, `filler`). That
certificate is 599 bytes at a rational sample (`count_certificate_bytes`), so the copies
account for up to 5.4 KB of the 7.2 KB. Writing a reference to the sample's certificate, or
leaving it empty for those witnesses, would remove most of it. Model certificates are
small: 2.3 KB at every rational-model degree and 4.2–25 KB for the algebraic model up to
degree 512.

## Profiles

Flat user-space profiles (`perf record -e cpu-clock:u -F 499`, no call graphs, which the
host does not allow) of untimed calls through the bench's `once NAME PARAM` subcommand
on a leased core. `once` runs the registration's preparation inside the call, and for
`checkDegreeDrop` exports once and then checks 40 times. `once`, `split b` (the stage split
of (c)) and `literal FAMILY PARAM` (certificate text, for the literal diff above) are manual
diagnostics. The scientific timings in this report come only from lean-bench runs. They attribute the costs discussed
above and are not retained as data. In every profile, allocation and freeing (`mi_free`,
`lean_alloc_small_object_core`, `malloc`/`free`, `lean_dec_ref_cold`) take 25–40% of samples.
The first four were taken on the historical base, the last two on the current one.

| Call | Leading non-allocator symbols |
| --- | --- |
| `searchCoefficient 4096` | GMP copy/init/shift (`__gmpn_copyi`, `__gmpz_init_set`, `__gmpz_mul_2exp`), `Int.shiftLeft`, `Dyadic.mul`/`ofIntWithPrec`/`ble`/`add`, `taylorInt` |
| `searchAtoms 256` | `Dyadic.add`, `Seed.near`, `DyadicSquare.subdivide`, `Int.shiftLeft` |
| `projectDense 5` | `lean_apply_2`, `SubresultantMinor.deleteFirst`, `SubresultantMinor.det` (`Poly.detSquare`), `DenseMul.products`, `Subresultant.coeffMatrixAt` |
| `exportChain 32` | `Seed.near`, `Dyadic.add`, `trimTrailingZeros`, `DyadicSquare.subdivide` |
| `liftCoefficient 4096` | `__gmpn_copyi`, `__gmpz_init_set`, `__gmpz_realloc`, `__gmpz_mul_2exp`, `__gmpz_sub`, `lean_nat_big_shiftl`, `lean_int_big_neg`, `Int.shiftLeft`, `Dyadic.add`/`mul` |
| `checkDegreeDrop 32` (×40) | `List.get?Internal`, `List.any` (`eraseDupsBy`), `List.beq` (`Cert.lookup`), `List.beq` (under a `List.eraseDups` specialization named after `Covering.cross`; see (d)), `List.lengthTR` |

## Limitations

The models count arithmetic operations at the operand sizes stated in each adjacent
comment. Families with growing integers (`interleaved*`) and the coefficient search and
lifting are representative observations only. Timings describe one leased core of the
shared build host. Kernel replay time, LRAT replay and cell checking in the kernel are the
proof track and are not measured here, apart from the null check of (d). Phase 4 stays open: the findings above, in
particular (a) and (b), block it, as does the unattributed `produceWitness` excess. No
`done_through` is raised.
