# Coverings performance

Compiled-track evidence for `HexCoverings`: 29 parametric registrations in
`Hex.Coverings.Bench` (`bench/HexCoverings/Bench.lean`, `lake exe hexcoverings_bench`),
covering search, lifting, export, projection, projection-witness production and the
compiled replay checkers (`Covering.checkRefutationWith`, `checkModel`), plus
deterministic certificate sizes. Two of the registrations form a `compare` group of
Collins' and McCallum's operators (§Run 8). Kernel replay is the theory library's proof track
and is not measured here.

The current evidence is run 7: one complete run of the 27 registrations other than the
`compare` group, measured at `3e333ec052`, plus single unchanged reruns of four of them; and
run 8, one `compare` of that group at the code head `8a8a9b6249`. Every timing finding of
runs 7 and 8 has a disposition below. Run 6, one complete run at `f5ff71ed52` with five
reruns, was measured on a different base (§Run 6) and is kept as context. Of the findings (a)–(e) of runs 1–5:

- (a) was partly fixed by #11551 (homogenized Horner evaluation and shared powers). Its
  remaining term, the list reads of `checkRationalModel`, is removed at `3e333ec052`; run 7
  agrees with `Θ(d)` there.
- (b) was fixed by #11604 (all principal subresultant coefficients of a pair from one Brown
  run).
- (c) was fixed by #11590 and #12105 (rational lifting paths and exact seeding of linear
  roots).
- (d) was closed by the replay-checker lookups described below.
- (e) is attributed in part to the change of integer representation, with instruction counts
  and profiles.

Runs 1–5 and their verdicts are kept under §Historical runs.

`3e333ec052` gives the cleared substitution compiled array reads and rederives three
declared formulas (`produceWitness`, `checkInterleaved`, `checkInterleavedAlgebraic`) from the
source. The code head `8a8a9b6249` only adds the `compare` group to it: no library source,
lakefile, manifest or toolchain changes between the two, and the bench module with its comments
removed differs by one pure addition, the group's definitions and two registrations
([run8-strip-3e333ec052-8a8a9b6249.diff](https://github.com/kim-em/hex-dev/blob/044bfe7879/reports/data/hexcoverings-bench/run8-strip-3e333ec052-8a8a9b6249.diff),
from [strip_comments.py](https://github.com/kim-em/hex-dev/blob/044bfe7879/reports/data/hexcoverings-bench/strip_comments.py)). Run 7's 27 registrations and
everything they use are therefore the code run 7 measured; the bench module's comments also
changed (source citations and the corrections to the counts of `searchInterleaved`,
`searchInterleavedAlgebraic`, `checkRationalModel` and `produceWitness`).

Links to run-8 data are pinned to commit `044bfe7879`, links to run-7 data to `6673a30862`,
each the commit that adds the data, and links to run-6 data to `1d69e6f63b`.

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

## Run 6

Run 6 was measured on a different base. It ran a binary built from `e0da2a4a13`, the commit
that rebasing onto `main` turned into `f5ff71ed52`. The bench module is identical between
the two (`git diff e0da2a4a13 f5ff71ed52 -- bench/HexCoverings` is empty), but `HexCoverings`
and its dependencies moved with `main`:

- `HexCoverings/Lifting.lean`: ticked sample evaluation through the canonical operations'
  ticked twins (#12179) and natural powers in number fields (#12191);
- `HexCoverings/Model.lean` and `HexCoverings/Search.lean`: the bound on the field export
  evaluates in (#12272), and in `Model.lean` the deletion of unused declarations (#12367);
- `HexCoverings/LaplaceWork.lean`: #12377 (#11959);
- `HexCoverings/SPEC/hex-coverings.md`;
- dependencies across the tree, among them `HexNumberField` (`Convert`, `TickedExact`,
  `TickedField`, `Roots`, `Ticked`, `Basic`), `HexRealAlgebraic` (`Roots`, `Ticked`) and
  `HexRealFormula` (`Kernel`, `Prenex`).

So differences between run 6 and run 7 are not attributed to this change except where the
source says so, and no run-6 to run-7 ratio is given as its effect. `e0da2a4a13` is not
published, so this report names run 6's commit by its rebased form `f5ff71ed52` and its data
by `1d69e6f63b`; their bench is what run 6 measured, their library is not.

The binary was built once, with a clean tree. Every registration ran in its
own process, at the same time as the others, under
[run6.sh](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/run6.sh). Each run took the least busy free CPU among CPUs 96–191, held its
lock (`/var/tmp/hex-cpu-locks`) and pinned the bench process to it with `taskset`, inside a
32G memory scope. lean-bench used its fixed trial-major schedule (4 outer trials per rung)
with 100 ms warm child-side batches and `signalFloorMultiplier := 1.0` (the bench
module explains this; the measured spawn floors were 43.6–54.7 ms). The toolchain was Lean
4.37.0. Each `run6-<name>.context.json` records
the CPU, the load average before and after, the commit and the SHA-256 of every
`HexCoverings` source, the bench module, `lean-toolchain`, `lake-manifest.json` and the
script.

lean-bench marks every row `e0da2a4-dirty`, because the run's own outputs were untracked
files in the tree. The first runs' contexts record no tracked change
(`dirty_tracked: false`), except those of `exportAtoms` and `checkInterleavedAlgebraic`,
which record the later bench hash (`dirty_tracked: true`). The five reruns ran after the
bench comments were edited in the working tree, and their contexts record that change too.
The two bench hashes are those of run 6's commit and of its data commit (`f5ff71ed52` and
`1d69e6f63b` after the rebase); the diff between them is comment-only, and every run used the same binary.

Every completed sample is retained. All rows have status `ok`, with no cap kills. The
first run is `run6-<name>.{jsonl,log,context.json}` for all 27 registrations. The single
unchanged reruns are `run6-rerun-<name>.*` for the five inconclusive registrations whose β
was within about 0.3 of zero: `searchAtoms`, `searchRepeatedRoots`, `searchInterleaved`,
`checkRationalModel` and `produceWitness`. Each rerun reproduced the first run's verdict and
its β to within 0.015. The other inconclusive registrations are far from the threshold, and
SPEC/benchmarking.md does not ask for a rerun only to cross it.
[run6-summary.txt](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/run6-summary.txt) (from [summ6.py](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/summ6.py)) lists every
median and local exponent.

### Verdicts (run 6, different base)

β is lean-bench's residual log-log slope against the declared formula. "Local" lists the
exponents between adjacent rungs' medians, and "largest" is the median at the largest rung.
The harness verdict is `consistent_with_declared_complexity` for the rows marked consistent
and `inconclusive` for all others. The disposition column refers to §Dispositions.

| Registration | Claim | Rungs | Largest | β | Local exponents | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| `evalAt` | model `d` | 64–1024 | 0.243 ms | −0.01 | 1.01 1.00 0.97 1.02 | consistent; (a) fixed |
| `checkAlgebraicModel` | model `d²` | 32–512 | 13.7 ms | −0.11 | 1.53 1.79 1.93 1.95 | consistent; (a) fixed |
| `checkRationalModel` | model `d` | 64–1024 | 1.14 ms | +0.30 / +0.31 | 1.00 1.14 1.27 1.51 | `Θ(d²)` list reads, removed at `3e333ec052` (§Dispositions) |
| `projectDense` | operation count `d⁶` | 4–24 | 4.61 s | −0.62 | 5.12 4.98 5.40 5.36 5.62 | descriptive; (b) closed |
| `searchCoefficient` | representative | 256–65536 | 1.62 s | −0.56 | 0.62 0.92 1.68 1.64 | (c) closed; within source bound |
| `liftCoefficient` | representative | 256–65536 | 1.64 s | −0.49 | 0.88 1.01 1.76 1.67 | (c) closed; within source bound |
| `checkDegreeDrop` | model `k²` | 4–32 | 54.0 ms | −0.49 | 1.31 1.53 1.69 | (d) closed; finite range |
| `produceWitness` | model `d⁴` | 4–32 | 697 / 671 ms | +0.29 / +0.29 | 4.74 4.14 4.04 / 4.76 4.12 4.05 | (e) in part scalar to GMP; formula rederived |
| `exportAtoms` | model `k²` | 16–256 | 25.3 s | +0.01 | 1.91 1.99 1.98 2.07 | consistent |
| `checkAtoms` | model `k²` | 16–256 | 1.26 s | −0.06 | 1.99 1.92 1.91 2.00 | consistent |
| `checkRepeatedRoots` | model `k²` | 16–128 | 338 ms | −0.05 | 1.96 1.95 1.95 | consistent |
| `projectRepeated` | model `k²` | 16–256 | 164 ms | +0.08 | 1.96 2.00 2.06 2.19 | consistent |
| `liftAtomsRational` | model `k` | 64–1024 | 116 ms | +0.03 | 0.96 1.05 1.04 1.00 | consistent |
| `liftAtomsAlgebraic` | model `k` | 64–1024 | 1.55 s | +0.01 | 1.03 1.00 0.97 1.07 | consistent |
| `searchInterleavedAlgebraic` | representative | 4–32 | 305 ms | −0.09 | 1.41 1.88 2.46 | consistent; descriptive |
| `searchAtoms` | model `k log k` | 16–256 | 97.4 / 95.9 ms | −0.20 / −0.20 | 1.00 1.01 1.02 1.06 | finite range |
| `searchRepeatedRoots` | model `k log k` | 16–256 | 88.6 / 85.4 ms | −0.22 / −0.21 | 0.97 0.97 1.00 1.04 | finite range |
| `searchDegreeDrop` | model `k²` | 4–32 | 28.0 ms | −1.09 | 0.84 0.91 0.99 | finite range, as predicted |
| `exportDegreeDrop` | model `k²` | 4–32 | 378 ms | −0.55 | 1.30 1.42 1.64 | finite range |
| `searchChain` | model `n³` | 4–64 | 59.4 ms | −1.78 | 1.30 1.15 1.18 1.35 | finite range |
| `searchChainReversed` | model `n³` | 4–64 | 104 ms | −1.53 | 1.28 1.16 1.31 1.99 | finite range |
| `exportChain` | model `n³` | 4–64 | 605 ms | −1.05 | 1.61 1.73 1.94 2.20 | finite range |
| `checkChain` | model `n³` | 4–64 | 174 ms | −0.77 | 1.74 2.01 2.26 2.40 | finite range |
| `checkCoefficient` | cited bound `b²` | 128–4096 | 0.560 ms | −1.56 | 0.05 0.05 0.31 0.50 0.91 | bound satisfied |
| `searchInterleaved` | representative | 4–32 | 134 / 134 ms | +0.16 / +0.17 | 1.30 2.33 2.79 | descriptive; factorization |
| `checkInterleaved` | representative | 4–32 | 73.8 ms | −0.88 | 1.96 2.12 2.30 | within source bound |
| `checkInterleavedAlgebraic` | representative | 4–32 | 402 ms | −0.94 | 2.07 2.05 2.07 | within source bound |

Where two values are given, the second is the rerun's; the local exponents of
`searchAtoms`, `searchRepeatedRoots`, `searchInterleaved` and `checkRationalModel` agree
between runs to within 0.04, and the second set is shown only for `produceWitness`. Local
exponents are computed from the JSONL medians.

The run-6 verdicts of `produceWitness`, `checkInterleaved` and `checkInterleavedAlgebraic`
are against the formulas of `f5ff71ed52` (`d⁴`, `d³`, `d³`). At `3e333ec052` they declare
`d⁴ log d`, `d³ log d` and `d³ log d`, derived in the bench comments (§Dispositions).

## Run 7

The binary was built from `4581aaaf12`, whose code equals `3e333ec052`
(`git diff --quiet 3e333ec052 4581aaaf12 -- . ':!reports'`); the commits between them change
only this report and its data. Every registration ran in its own process under
[run7.sh](https://github.com/kim-em/hex-dev/blob/6673a30862/reports/data/hexcoverings-bench/run7.sh). Each run was pinned with `taskset` to the CPU that
`scripts/bench/idle_core.py` chose, holding a lock on it (`/var/tmp/hex-cpu-locks`) so that
two runs never shared a CPU, inside a 32G memory scope. lean-bench's settings were those of
run 6: its fixed trial-major schedule, 4 outer trials per rung, 100 ms warm child-side
batches and `signalFloorMultiplier := 1.0`; the measured spawn floors were 40.2–46.2 ms. Each
`run7-<name>.context.json` records the CPU, the load average and uptime before and after, the
commit and the SHA-256 of every `HexCoverings` source, the bench module, `lean-toolchain`,
`lake-manifest.json` and the script. No context records a tracked change. The recorded bench
module hash is that of `3e333ec052`; the later commit `0ec722a605` changes only comments of the bench
module (its source line citations after the rebase), so the measured code is unchanged. lean-bench marks
every row `4581aaa-dirty`, because the run's own outputs were untracked files in the tree.
The 1-minute load average was 58–65 during the first runs and 76–83 during the reruns
([run7-driver.log](https://github.com/kim-em/hex-dev/blob/6673a30862/reports/data/hexcoverings-bench/run7-driver.log), [run7-rerun-driver.log](https://github.com/kim-em/hex-dev/blob/6673a30862/reports/data/hexcoverings-bench/run7-rerun-driver.log)).

Every completed sample is retained, and all rows have status `ok`, with no cap kills. The
single unchanged reruns are `run7-rerun-<name>.*` for the inconclusive registrations whose β
was within about 0.3 of zero: `searchAtoms`, `searchRepeatedRoots`, `searchInterleaved` and
`produceWitness`. Each reproduced the first run's verdict and its β to within 0.01.
[run7-summary.txt](https://github.com/kim-em/hex-dev/blob/6673a30862/reports/data/hexcoverings-bench/run7-summary.txt) (from [summ7.py](https://github.com/kim-em/hex-dev/blob/6673a30862/reports/data/hexcoverings-bench/summ7.py), which reads the JSONL)
lists every median and local exponent.

| Registration | Claim | Rungs | Largest | β | Local exponents | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| `evalAt` | model `d` | 64–1024 | 0.244 ms | −0.01 | 1.01 0.97 1.00 1.02 | consistent; (a) fixed |
| `checkAlgebraicModel` | model `d²` | 32–512 | 12.8 ms | −0.12 | 1.54 1.85 1.87 1.92 | consistent; (a) fixed |
| `checkRationalModel` | model `d` | 64–1024 | 0.492 ms | −0.02 | 0.91 0.96 0.97 1.01 | consistent; list reads removed |
| `projectDense` | operation count `d⁶` | 4–24 | 4.40 s | −0.63 | 5.27 5.03 5.44 5.36 5.52 | descriptive; (b) closed |
| `searchCoefficient` | representative | 256–65536 | 206 ms | −0.82 | 0.25 0.59 1.40 1.48 | (c) closed; within source bound |
| `liftCoefficient` | representative | 256–65536 | 125 ms | −0.59 | 0.12 0.69 1.80 1.61 | (c) closed; within source bound |
| `checkDegreeDrop` | model `k²` | 4–32 | 48.8 ms | −0.49 | 1.33 1.50 1.72 | (d) closed; finite range |
| `produceWitness` | model `d⁴ log d` | 4–32 | 667 / 665 ms | −0.16 / −0.16 | 4.74 4.11 4.04 / 4.76 4.08 4.07 | (e) in part scalar to GMP |
| `exportAtoms` | model `k²` | 16–256 | 24.4 s | +0.03 | 1.95 2.01 2.03 2.05 | consistent |
| `checkAtoms` | model `k²` | 16–256 | 1.21 s | −0.02 | 1.88 1.99 1.98 1.99 | consistent |
| `checkRepeatedRoots` | model `k²` | 16–128 | 302 ms | −0.07 | 1.85 1.95 2.00 | consistent |
| `projectRepeated` | model `k²` | 16–256 | 145 ms | +0.03 | 1.95 1.99 2.01 2.08 | consistent |
| `liftAtomsRational` | model `k` | 64–1024 | 86.2 ms | +0.03 | 1.02 1.08 0.91 1.14 | consistent |
| `liftAtomsAlgebraic` | model `k` | 64–1024 | 1.39 s | +0.01 | 1.00 1.01 1.00 1.04 | consistent |
| `searchInterleavedAlgebraic` | representative | 4–32 | 303 ms | −0.03 | 1.46 1.94 2.52 | consistent; descriptive |
| `searchAtoms` | model `k log k` | 16–256 | 80.9 / 81.1 ms | −0.19 / −0.19 | 1.02 1.01 1.03 1.06 | finite range |
| `searchRepeatedRoots` | model `k log k` | 16–256 | 69.9 / 70.4 ms | −0.21 / −0.21 | 0.97 0.99 1.01 1.04 | finite range |
| `searchDegreeDrop` | model `k²` | 4–32 | 23.1 ms | −1.07 | 0.88 0.93 0.98 | finite range, as predicted |
| `exportDegreeDrop` | model `k²` | 4–32 | 337 ms | −0.53 | 1.29 1.48 1.65 | finite range |
| `searchChain` | model `n³` | 4–64 | 50.5 ms | −1.75 | 1.29 1.20 1.20 1.35 | finite range |
| `searchChainReversed` | model `n³` | 4–64 | 97.0 ms | −1.47 | 1.28 1.20 1.36 2.10 | finite range |
| `exportChain` | model `n³` | 4–64 | 595 ms | −1.03 | 1.59 1.78 1.94 2.21 | finite range |
| `checkChain` | model `n³` | 4–64 | 166 ms | −0.78 | 1.72 2.03 2.21 2.42 | finite range |
| `checkCoefficient` | cited bound `b²` | 128–4096 | 0.528 ms | −1.57 | 0.11 0.02 0.34 0.51 0.84 | bound satisfied |
| `searchInterleaved` | representative | 4–32 | 130 / 130 ms | +0.24 / +0.24 | 1.39 2.42 2.84 | descriptive; factorization |
| `checkInterleaved` | representative; count `d³ log d` | 4–32 | 65.7 ms | −1.34 | 1.97 2.09 2.23 | within source bound |
| `checkInterleavedAlgebraic` | representative; count `d³ log d` | 4–32 | 395 ms | −1.37 | 2.02 2.09 2.07 | within source bound |

β is lean-bench's residual log-log slope against the declared formula, "local" lists the
exponents between adjacent rungs' medians, and "largest" is the median at the largest rung.
The harness verdict is `consistent_with_declared_complexity` for the rows marked consistent
and `inconclusive` for all others. Where two values are given, the second is the rerun's; the
local exponents of `searchAtoms`, `searchRepeatedRoots` and `searchInterleaved` agree between
runs to within 0.03, and the second set is shown only for `produceWitness`.

## Run 8

One lean-bench `compare` of `refuteCollins` and `refuteMcCallum`
([run8.sh](https://github.com/kim-em/hex-dev/blob/044bfe7879/reports/data/hexcoverings-bench/run8.sh)), built and run at `717ea0593d`, whose code is the
code head `8a8a9b6249`'s (the commit between them changes only this report), pinned to the CPU `scripts/bench/idle_core.py` chose under the
same lock and 32G scope as run 7, with run 7's lean-bench settings; the 1-minute load average
was 115.8 before and 111.6 after
([run8-compare.log](https://github.com/kim-em/hex-dev/blob/044bfe7879/reports/data/hexcoverings-bench/run8-compare.log),
[run8-compare.jsonl](https://github.com/kim-em/hex-dev/blob/044bfe7879/reports/data/hexcoverings-bench/run8-compare.jsonl),
[run8-compare.context.json](https://github.com/kim-em/hex-dev/blob/044bfe7879/reports/data/hexcoverings-bench/run8-compare.context.json)). All 32 rows have
status `ok`, the spawn floors were 44.4 and 44.7 ms, and lean-bench reports that all functions
agree on the common parameters 4, 8, 16 and 32: `allAgreed`.

The group's common domain is `degreeDrop k` on the `degreeDrop` schedule. Each registration
exports one search covering with its operator given directly to `Covering.refutation` (never
`refutationAuto`, so no fallback hides a McCallum decline) and replays it with
`Covering.checkRefutationWith` of the same operator. The result is `some` of the replay's
verdict, or `none` when the export declines, hashed with the refuted formula; the certificates
are not hashed, because they differ: Collins' carries no chain certificates and its products
are those of Collins' projection, McCallum's carries a subresultant-chain certificate for each
required family. The domain is well-oriented (choice (i)): McCallum's projection is complete
only there, and the code's criterion, `childOK` (`Covering.lean:488`), which
`checkRefutationWith .mcCallum` checks for every child, holds at every rung, because every
level-2 member has a nonzero constant coefficient (the argument is at the registration). The
schedule needs no cap for Collins: its projection of a required family is bounded by the
main-variable degrees, at most 3 here. At this head, McCallum's export of every rung is
accepted (`checked`, [run8-sizes-degreeDrop.jsonl](https://github.com/kim-em/hex-dev/blob/044bfe7879/reports/data/hexcoverings-bench/run8-sizes-degreeDrop.jsonl)),
so agreement means, up to a 64-bit hash collision, that Collins' replay accepts as well.

| Registration | Claim | Rungs | Largest | β | Local exponents | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| `refuteCollins` | model `k²` | 4–32 | 422 ms | −0.54 | 1.29 1.47 1.64 | finite range |
| `refuteMcCallum` | model `k²` | 4–32 | 413 ms | −0.52 | 1.28 1.51 1.65 | finite range |

Both verdicts are `inconclusive`, below the declared `Θ(k²)`, as for `exportDegreeDrop`. The
root-count facts, the model's dominant term, are below their quadratic leading term on this
range too: McCallum's certificate has 232, 556, 1492 and 4516 facts at this head (local
exponents 1.26 1.42 1.60), and its export and replay take 82–92 µs per fact. The two operators' medians
are within 6% of each other at every rung; this is one run of each in sequence, not a paired
AB/BA comparison, so no difference between them is claimed.

**Phase 4 deliverable 4.** The SPEC names one implemented alternative in the compiled
track, the projection operator of a covering certificate: Collins' or McCallum's, fixed per
certificate by `Covering.checkRefutationWith op` (hex-coverings § Covering characterization).
The `compare` group above registers both on an intentional common domain, stated in the bench
module docstring and at the registration, and reports `allAgreed` there. The SPEC's other
alternative, an LRAT propositional part in place of the covering tree, is deferred (#11383) and
has no compiled code to compare. The SPEC sets no performance target against an external
comparator: Z3 and cvc5 timings are orientation for a different, uncertified obligation
(hex-coverings § Performance evidence), and those tools are used as conformance oracles.

## Dispositions

The figures below are run 7's unless marked as run 6, which was measured on a different base
(§Run 6).

**(a) Endpoint and model evaluation, partly fixed.** Since #11551, `BPoly.evalAt` is
homogenized Horner and the cleared substitution shares one power table per coordinate.
`evalAt` agrees with `Θ(d)`: 0.244 ms at degree 1024, against 72.3 ms in run 1.
`checkAlgebraicModel` agrees with `Θ(d²)`: 12.8 ms at degree 512, against 735 ms. The
remaining term is `checkRationalModel`'s, below.

**`checkRationalModel`: source defect removed at `3e333ec052`; run 7 agrees with `Θ(d)`.**

1. The source defect. Before `3e333ec052`, `clearedSubst` built the power table once, but
   `termValue` (`HexCoverings/Sample.lean:181`) read each term's power with `List.getD`, which
   takes `O(e)` list steps for exponent `e`, so the `d + 1` terms took `d²/2` list steps. At
   `3e333ec052` compiled code runs `clearedSubstImpl` (`Sample.lean:200`) for `clearedSubst`
   and `specializeImpl` (`HexCoverings/RootCount.lean`) for `LiteralSample.specialize`, through
   `@[csimp]` (`clearedSubst_eq_impl`, `specialize_eq_impl`). Both convert the tables to arrays
   once and read them in constant time (`termValueArr`, `Sample.lean:187`, equal to `termValue`
   by `termValueArr_eq`). The kernel definitions and the theory are unchanged.
2. Run 7 at `3e333ec052` agrees with the declared `Θ(d)`: β −0.02, local exponents 0.91,
   0.96, 0.97 and 1.01, and 0.492 ms at `d = 1024`.
3. There is no isolated before/after measurement. Run 6, on a different base, was
   inconclusive (β +0.30 and +0.31, local exponents rising to 1.51). Main's changes to
   `Model.lean` and the sample evaluation (§Run 6) lie between the two runs, so their
   difference is not presented as the effect of the fix.

**(b) Projection, closed.** Since #11604, `collinsRawM` reads every principal subresultant
coefficient of a pair off one Brown run (`pscsM`). `projectDense` is polynomial on the
extended schedule 4–24: local exponents 5.0–5.5, and 4.40 s at `d = 24`, where `d = 6` took
over 10 s under Laplace expansion. The formula `d⁶` stays the operation count of normal
subresultant chains at unit cost, with a descriptive verdict and no timing claim. The bench
comment bounds chains with degree gaps by `O(d⁸)` integer products. Which steps of this
fixture's chains have gaps is not inventoried, so its cost between those two counts is not
bounded more tightly. The observed exponents lie below `d⁶`, although the operands grow: by
the row-norm bound, the discriminant minor's coefficients at `d = 24` are below `2^492`.

**(c) Coefficient ladder, closed.** Since #11590 and #12105, the rational path builds no
canonical number for a
specialization's coefficients (`rootsOverM`, `Lifting.lean:630`) or for a sign at a rational
sample (`Sample.signM`, `Lifting.lean:196`). The root of a linear factor is seeded from its
exact rational value (`Seed.linear?`, `HexRoots/IsolateAll.lean`).

| `b` | 256 | 1024 | 4096 | 16384 | 65536 |
| --- | --- | --- | --- | --- | --- |
| `liftCoefficient` | 0.357 ms | 0.423 ms | 1.11 ms | 13.5 ms | 125 ms |
| `searchCoefficient` | 1.19 ms | 1.69 ms | 3.80 ms | 26.5 ms | 206 ms |
| `liftCoefficient`, run 6 (different base) | 1.03 ms | 3.47 ms | 14.1 ms | 163 ms | 1.64 s |
| `searchCoefficient`, run 6 (different base) | 1.90 ms | 4.52 ms | 16.3 ms | 166 ms | 1.62 s |

- At 16384 bits the times were 16.7 and 17.6 s in run 4. Run 4's 65536-bit rung exceeded the
  120 s cap, and it now completes.
- Run 7 is faster than run 6 at every rung. The bench is the
  same and this change does not touch the path; the difference lies between the two bases
  (§Run 6) and is not attributed here.
- The local exponents are at most 1.80.
- The bench comments state the source operation bounds. Lifting performs a bounded number of
  gcds, products, roundings and linear Taylor shifts on `O(b)`-bit operands, which is
  `O(b²)` bit operations with schoolbook arithmetic. The canonical-number construction of
  each root (`AlgebraicRoot.exactM?` on the measured ticked path,
  `HexNumberField/Ticked.lean:49`) is not bounded term by term.
- The root comparison in the search (`realCompare`, `Interval.searchTo`) is at most
  `O(log b)` refinement rounds to `O(b)` bits. Each round is a Newton pass, or at most `O(b)`
  subdivision levels, so it is `O(b³ log b)` bit operations in the worst case. If the
  schedule reaches its cap without separating the roots, `realCompareExact`
  (`HexNumberField/Nearest.lean:49`) compares approximations at the separation precision;
  their cost is not bounded here.
- These are partial bounds on operations, not on time. The observations do not contradict
  them, and no model is declared.

A wall-clock phase split (`hexcoverings_bench splitSearch coefficient b` and `split b`, one
call each, on run 6's base, a different one; [g5/split-e0da2a4a13.txt](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/g5/split-e0da2a4a13.txt)) supports lifting as
the main cost. At `b = 16384`, `atomConflicts` takes 161 ms and a whole search 173 ms, and
the factorization takes 0.4 ms. Within one atom's lifting, `realRootsZ` takes 94 ms, of
which 30 ms is the factorization and 61 ms the isolation and exactification. Each phase is
timed in its own call, so the split gives no precise residual for the comparison of the two
roots, about `2^{-2b}` apart; the 12 ms difference between the two calls includes it.

**(d) Replay-checker lookups, closed.** `checkDegreeDrop` takes 48.8 ms at `k = 32`, against
554 ms in run 4 and 172 ms after the lookup replacement (§Historical runs). Its local
exponents 1.33, 1.50 and 1.72 lie below the declared `Θ(k²)`. That is nonnegative
lower-order work over a small range: the per-point sample checks and the `Θ(k)` conflict
signs. The export side is below the model too: `exportDegreeDrop` has local exponents up to
1.65. Its remaining quadratic terms are the `Θ(k²)` facts, the conflict nodes'
factorizations and `prodOfM`'s `findIdx?` scans (`RefuteExport.lean:299`); see the bench
comment. `searchDegreeDrop` has local exponents 0.88–0.98, as its derivation predicted. Over
these rungs the `Θ(k)` bounded projections and isolations dominate the `Θ(k²)` list steps of
the pair reads (`Search.lean:693`).

**(e) `produceWitness`, attributed in part to operand representation.** At `3e333ec052` the
declared formula is `d⁴ log d`: exact division is heap division (`HexMvGcd/Divide.lean:992`),
and the count includes its monomial comparisons (bench comment). Run 7's local exponents are
4.74, 4.11 and 4.04, and 4.76, 4.08 and 4.07 in the rerun (β −0.16 in both), where `d⁴ log d`
predicts 4.58, 4.42 and 4.32. Run 6, on a different base, gave 4.74, 4.14 and 4.04 against
the then declared `d⁴`. `d²(d² − 1)/12`, the exact sum of the model weights
`Σ_j j (d − j)²`, has local exponents 4.07, 4.02 and 4.00. The count takes integer
operations at unit cost, and the integers grow: the largest coefficient of the recorded
chain has 18, 40, 91 and 209 bits at `d = 4, 8, 16, 32`. The intermediates (the products
inside each multiplication, the pseudo-remainders before exact division and the heap
division's products) are not inventoried. Lean's scalar `Int` is signed 32-bit on 64-bit
platforms (`LEAN_MAX_SMALL_INT`, `lean.h:1923`), and larger values are GMP objects. Products
of the recorded coefficients can leave that range already at `d = 4`, so how much GMP work
each rung does is not known from the inventory.

Instruction counts and flat profiles of `once produceWitness d count` on leased CPUs
([g4/](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/g4/README.txt)) confirm the prediction.

| `d` | 4 | 8 | 16 | 32 |
| --- | --- | --- | --- | --- |
| user instructions per call | 1.32 · 10⁶ | 3.29 · 10⁷ | 5.84 · 10⁸ | 9.93 · 10⁹ |
| per unit of `d²(d² − 1)/12` | 66 k | 98 k | 107 k | 114 k |
| GMP and glibc malloc/free share of samples | 4.2% | 49.7% | 57.8% | 59.6% |

What the counts and profiles attribute (measured on run 6's base, a different one,
[g4/](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/g4/README.txt)):

- The instructions per unit of the model weights `d²(d² − 1)/12` rise by a factor of 1.48
  from `d = 4` to `d = 8`, which puts the first local exponent of the instruction counts
  0.57 above that reference (4.64, then 4.15 and 4.09). They then rise only by 1.09 and
  1.06.
- On the same segment, the share of samples in GMP, together with the glibc
  `malloc`/`free` calls that appear alongside it, jumps from 4.2% to 49.7%. Lean's own
  objects use mimalloc.
- Against `d⁴ log d`, the first local exponent of run 7's timings exceeds the prediction
  by 4.74 − 4.58 = 0.16 (0.18 in the rerun). The first local exponent of the instruction
  counts, measured on run 6's base, exceeds the same prediction by 4.64 − 4.58 = 0.06.
  Both excesses point the same way, toward more work per counted operation on the segment
  where GMP's share rises. The two figures come from different runs on different bases,
  so their difference does not measure a time-per-instruction contribution, and the
  timing excess is not attributed further.
- The second and third segments fall below the count (4.11 and 4.04 against 4.42 and 4.32),
  so the comparisons' `log d` factor is not visible on this range.

What they do not attribute:

- which operations cross into GMP;
- the effect of `mulFast`'s change of path with term count (products with fewer than 32
  term products go through `ofTerms`), which also varies across these rungs;
- how much of run 7's first-segment timing excess (0.16) comes from more instructions and
  how much from time per instruction. Flat profiles cannot assign it to allocator traffic
  or to any other cause.

**Finite-range dispositions.** In each of these rows the observed growth is below the
declared leading term, which nonnegative lower-order work explains:

- `searchAtoms`, `searchRepeatedRoots`: declared `Θ(k log k)` from the merge sorts and the
  binary search `endpointRank`. The comparator of the pruning sort recomputes two list
  lengths per comparison (`Search.lean:487`), which are bounded for these cells. They are
  linear on this range, at about 0.32 ms per atom of bounded lifting work.
- `searchChain`, `searchChainReversed`: their local exponents rise towards the cubic term.
  The reversed order costs 1.92 times as much at `n = 64` (97.0 against 50.5 ms), with local
  exponent 2.10 against 1.35 on the top segment. Both stay below `n³`, and the difference
  between orders is not attributed here.
- `exportChain`, `checkChain`: local exponents rise to 2.21 and 2.42, below `n³`. Export
  costs about 0.036 ms per fact at `n = 64` (16,388 facts).
- `checkCoefficient`: the cited bound `O(b²)` is satisfied. The check takes 0.53 ms at 4096
  bits with local exponents up to 0.84.

**Representative interleaved families.** These formulas are operation counts with
descriptive verdicts.

- Replay: at `3e333ec052` the `Θ(d³ log d)` source operation bounds of `checkInterleaved`
  and `checkInterleavedAlgebraic` are their declared formulas, and the cleared substitution
  reads arrays. Their local exponents are 1.97–2.23 (β −1.34 and −1.37), below those
  bounds, which are not tight on this range.
- Search: `searchInterleaved` rises to a local exponent of 2.84 in both runs, against a
  partial count of `Θ(d²)` that leaves out the two factorizations. The phase split
  on run 6's base, a different one
  ([g5/split-e0da2a4a13.txt](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/g5/split-e0da2a4a13.txt)) supports `prepare` as the
  main cost at `d = 32`. There `prepare` (factorization of two degree-32 products with
  `Θ(d log d)`-bit coefficients by `HexBerlekampZassenhaus`) takes 128 ms and a whole
  search 139 ms, and lifting takes 13 ms. For `interleavedAlgebraic` the figures are 288,
  332 and 55 ms. Each phase is timed in its own call, so the residuals are not precise.
- Factorization cost belongs to `HexBerlekampZassenhaus`'s own evidence and is not bounded
  here. Sector signs at rational samples no longer build canonical numbers.

**Known limits.** The compiled code is sound on every input and its main loops tick; these
sizes are far outside realistic goals.

- Export costs 0.123 ms per fact for `exportAtoms` at `k = 256`: 24.4 s for 198,404 facts,
  against 0.50 ms per fact in run 2. The cost is per-fact bracketing and is linear in the
  facts.
- `checkCoefficient`'s ladder ends at 4096 bits. Export's `bracket` starts at 8 bits and
  doubles under `exportFuel` 12, so its last try is 16,384 bits, and from `b = 16384` the two
  roots, about `2^{-2b}` apart, are not separated.

## Certify with roots sharing one minimal polynomial

The fixture is `∏_{i=1}^{D} (x − 2i) − 1 = 0 ∧ x > 2D + 2` in one variable. The polynomial is
irreducible, so its `D` real roots share one minimal polynomial, and the exporter looks each
of them up in the chain's endpoint table. `certify`, which exports and checks the search
outcome and is timed after the search, was measured on run 6's base (§Run 6). The harness was
`PrdTime.lean` of `reports/data/hexcoverings-pr-d`, applied as [g6-prdtime.patch](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/g6-prdtime.patch)
and built without committing it. It calls `certify` with the default options, whose tick is
trivial. The ladder was `D = 3..5`, with 4 trials, each process on a leased CPU
([g6-shared-e0da2a4a13.csv](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/g6-shared-e0da2a4a13.csv), `.meta`).

| `D` | 3 | 4 | 5 |
| --- | --- | --- | --- |
| `certify`, median of 4 (ms) | 2.95 | 8.68 | 15.49 |
| search and `certify`, median of the per-trial sums (ms) | 4.95 | 16.27 | 28.98 |

All 12 certifications succeed with McCallum's projection and a top chain of 2 points. The
factor from `D = 4` to `D = 5` is 1.8 for `certify`. As historical context rather than a
paired comparison: on `07d3a662db`, at another time on the shared host, the same harness
gave `certify` medians of 11.7, 112 and 3100 ms in one run (`cross-summary-2.txt`) and 81.8
and 1711 ms at `D = 4, 5` in another (`cross-summary-1.txt`). This supports closing the
observed slowdown for this fixture. These measurements say nothing about crashes or limits
past `D = 5`. For other inputs the evidence is the soundness theorem
(`HexCoveringsTheory/CoveringMcCallum.lean:516`), the ticked tactic path and the goal corpus
(`HexRealTactic/SPEC/hex-real-tactic.md`, §No size budgets).

## Verify budget

`scripts/ci/check_bench_verify_budget.sh HexCoverings=hexcoverings_bench` passes at
run 6's commit (§Run 6) in 18 s, including `lake exe` startup, against the 600 s hard cap
([verify-e0da2a4a13.txt](https://github.com/kim-em/hex-dev/blob/1d69e6f63b/reports/data/hexcoverings-bench/verify-e0da2a4a13.txt)). The in-process `verify` alone takes
0.15 s with `LEAN_ABORT_ON_PANIC=1`. `verify` runs parameters 0 and 1 only, so the longer
`projectDense` schedule does not change it. At `4581aaaf12`, whose code is `3e333ec052`'s,
`verify` passes all 27 registrations, and at `717ea0593d`, whose code is the code head
`8a8a9b6249`'s, all 29, with `LEAN_ABORT_ON_PANIC=1`; the budget script was not rerun there,
and CI's `Bench verify` is checked at merge.

## Historical runs

Runs 1–5 predate the source changes that closed findings (a)–(c), and their verdicts were
computed against the formulas in force at the time. Since run 5 the declared formulas of
`searchAtoms` and `searchRepeatedRoots` have changed from `k²` to `k log k`, rederived from
the current source (binary-search `endpointRank`, slot counts kept under deletions, no
sample), and the `projectDense` schedule has changed from 2–6 to 4–24.


Runs 1–5 used one leased CPU (AMD EPYC 9R14), pinned with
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
  6.0 s. Those caps were then raised to 900 s (`searchCoefficient`: 120 s) and
  lets the replay preparation reuse `refutationAuto`'s certificate instead of exporting
  twice. The timed operations, schedules and trial counts are unchanged. Run1's samples
  and verdicts are retained.
* [run3-produceWitness.jsonl](data/hexcoverings-bench/run3-produceWitness.jsonl) (log,
  [context](data/hexcoverings-bench/run3.context.json),
  [source](data/hexcoverings-bench/run3.source.patch)): `produceWitness` on a corrected
  family. The `sizes produce` inventory showed that run1's pair has a degenerate
  subresultant chain of 7 steps for every `d ≥ 8`, whereas the model counts `d` steps.
  The family was replaced by `densePair`, whose chain is normal.

Runs 4–5 were measured on the base `5b4e41d98`, which changes compiled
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
in runs 1 and 3, from tree-map insertion, which the compiled multiplication does not do. It
was `Θ(d⁴)` in runs 4–6, and at `3e333ec052` it is `Θ(d⁴ log d)` again, from the heap
division's comparisons. `searchCoefficient` was declared with
the cited bound `O(b²)` in runs 1, 2 and 4 and is now a representative observation (no
derived model). Their retained JSONL carries the verdicts computed against the formulas
in force at the time. The derivations for `projectDense` and the interleaved families were
rewritten without changing their formulas until `3e333ec052`, which declares `d³ log d` for the
two interleaved replay registrations; `projectDense`'s `d⁶` is now labelled an
operation count with no timing claim (finding (b)).

`verify` (CI settings) passes all 27 registrations, also with `LEAN_ABORT_ON_PANIC=1`,
in 0.6 s on a leased core.

### Verdicts of runs 1–5

The dispositions in this table are those recorded after run 5; §Dispositions gives the current ones.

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

### Replay-checker lookups (finding (d)), measured on earlier bases

Run 4's `checkDegreeDrop` exceeded `Θ(k²)` (local exponents to 3.22) through list lookups
of the `Θ(k²)`-member level-1 family. The compiled checker now runs `childOK`, `required` and `requiredMcProjection`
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

### Export root isolation (earlier base)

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

### Certificate bytes (earlier bases)

Certificate size is deterministic, so it is recorded by `lake exe hexcoverings_bench
sizes` ([sizes.jsonl](data/hexcoverings-bench/sizes.jsonl)) as exact byte counts of the
literal text `Literal.Covering.cover` (what the kernel replay elaborates), with cell,
chain-point, node and fact counts. It is not timed and carries no lean-bench verdict. The
families of runs 1–3 were sized on the historical base, and `repeated`, `repeatedRoots`,
`degreeDrop` and `produce` on `5b4e41d98`. The size model follows from the format:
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
the sample's own count certificate `s.count` (`Cert.valueWitness`, `filler`). That
certificate is 599 bytes at a rational sample (`count_certificate_bytes`), so the copies
account for up to 5.4 KB of the 7.2 KB. Writing a reference to the sample's certificate, or
leaving it empty for those witnesses, would remove most of it. Model certificates are
small: 2.3 KB at every rational-model degree and 4.2–25 KB for the algebraic model up to
degree 512.

### Profiles (earlier bases)

Flat user-space profiles (`perf record -e cpu-clock:u -F 499`, no call graphs, which the
host does not allow) of untimed calls through the bench's `once NAME PARAM` subcommand
on a leased core. `once` runs the registration's preparation inside the call, and for
`checkDegreeDrop` exports once and then checks 40 times. `once`, `split b` (the stage split
of (c)) and `literal FAMILY PARAM` (certificate text, for the literal diff above) are manual
diagnostics. The scientific timings in this report come only from lean-bench runs. They attribute the costs discussed
above and are not retained as data. In every profile, allocation and freeing (`mi_free`,
`lean_alloc_small_object_core`, `malloc`/`free`, `lean_dec_ref_cold`) take 25–40% of samples.
The first four were taken on `9486e4a75`, the last two on `5b4e41d98`.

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
comment. Integer growth is outside unit-cost counts, as `produceWitness` shows. The
coefficient ladder and the interleaved families are representative observations with
source operation bounds and no scaling claim. Timings describe one leased CPU of a shared
host whose 1-minute load average was 58–83 during run 7. Kernel replay time is the proof track and is not measured here.
