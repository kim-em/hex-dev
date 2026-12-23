# HexCoverings Phase-6 regression comparison

This directory holds the Phase-6 performance regression check for
`HexCoverings` ([PLAN/Phase6.md](../../../PLAN/Phase6.md)). It compares
builds of the source of the last committed benchmark measurements and of the
Phase-6 source, measured in adjacent arms on the shared host. The protocol is that of
[hex-rank-phase6-comparison](../hex-rank-phase6-comparison/), with the same
collector and verdict rule.

## Arms

- Baseline: `hexcoverings_bench` built from `a46356eb02`, the `main` commit on which
  the Phase-6 commits were made. Its `HexCoverings` sources, bench module and toolchain
  are those of `717ea0593d`, at which run 8 of
  [hex-coverings-performance.md](../../hex-coverings-performance.md) was built and measured,
  except for the SPEC.
- Candidate: `hexcoverings_bench` built from `beb453991b`, the first Phase-6 commit. Its
  `HexCoverings`, bench and conformance sources are those of `559f642442` on this branch.
  The generated C of the later Phase-6 commits is compared with the candidate's under
  [Generated C](#generated-c).

Each arm is identified by the SHA-256 of its frozen executable, recorded in
[binaries.json](binaries.json). The baseline executable was restored from Lake's artifact
cache, and the candidate was built by the gate of `beb453991b`.

## Selection

All 29 registrations of `hexcoverings_bench` are compared. They are listed in [names.txt](names.txt).

## Schedule

The collection ran [scripts/run.sh](scripts/run.sh), which calls
`scripts/bench/phase6_compare.py collect --blocks 2`. For each registration, the two arms
run adjacently in two blocks, AB then BA. Each arm is one ordinary `run` with its declared
configuration, pinned to one CPU that `scripts/bench/idle_core.py` selected and leased.
Every completed export, stdout and stderr is retained under [run/](run/), and the
unchanged rerun is under [rerun/](rerun/). Nothing was discarded or retried. The
one-minute load average at the start of the arms ranged from 32 to 82 during the
collection and from 66 to 72 during the rerun (192 CPUs).

## Verdict rule

The rule was fixed before any results were examined. For each parameter with a valid
per-call median in both arms of both blocks, the paired ratio is candidate/baseline:

- regression: both ratios exceed 1.10;
- inconclusive: exactly one ratio exceeds 1.10;
- pass: otherwise.

The registration verdict, the single unchanged rerun of an inconclusive registration and
the handling of result hashes are as in
[hex-rank-phase6-comparison](../hex-rank-phase6-comparison/).

## Results

The collection ([run/analysis.json](run/analysis.json)) gave 28 passes, 1 inconclusive,
0 regressions, 0 incomplete and 0 invalid. No result hash differs between the arms.
For each passing registration, take the median over its parameters of the per-parameter
median ratio. These medians lie between 0.978 and 1.030. The largest per-parameter median ratio
of a passing registration is 1.035, for `liftCoefficient` at 65536.

`liftAtomsRational` was inconclusive at parameter 256. It was rerun once, unchanged
([scripts/rerun.sh](scripts/rerun.sh), [rerun-names.txt](rerun-names.txt),
[rerun/analysis.json](rerun/analysis.json)), and was inconclusive again, at 256 and 512.
It is reported as inconclusive. Paired ratios (AB, BA), as recorded in the two
`analysis.json` files:

| Parameter | Collection | Verdict | Rerun | Verdict |
| ---: | --- | --- | --- | --- |
| 64 | 1.0007, 0.9270 | pass | 1.0578, 0.9461 | pass |
| 128 | 1.0644, 1.0158 | pass | 0.9019, 1.0895 | pass |
| 256 | 1.0591, 1.1603 | inconclusive | 0.8601, 1.1700 | inconclusive |
| 512 | 0.8645, 1.0777 | pass | 1.0815, 1.1256 | inconclusive |
| 1024 | 0.9824, 0.9359 | pass | 0.9178, 1.0331 | pass |

This registration's own spread is about ±15%. The direction of a ratio flips between
blocks and between the two collections. At 256 the AB ratio moves from 1.0591 to 0.8601,
and at 512 from 0.8645 to 1.0815. The host was busy during the rerun. The generated C
of the lifting path (`Lifting.c`) matches the baseline under the normalization described
below. That comparison does not prove that the compiled code is equivalent, but it shows
no change to that code beyond the order of lines, the order of declarations within a
declaration line, and the numbering of local variables.

## Generated C

[scripts/classify.py](scripts/classify.py) compares two directories of generated C
function by function. A function whose text differs is counted as permuted when its
lines form the same multiset once local-variable numbers are erased and declaration lines
are split. The check is a normalization. It does not verify that the renaming of locals
is consistent or that the control flow is preserved.

- Candidate against baseline, over the 20 library C files
  ([c-check/candidate-vs-baseline.json](c-check/candidate-vs-baseline.json)):
  - 284 functions in 13 files are permuted.
  - Nothing else changes outside `Sample.c`.
  - In `Sample.c`, [scripts/sample_match.py](scripts/sample_match.py)
    ([c-check/sample-match.txt](c-check/sample-match.txt)) applies the same normalization
    and also renames the specializations shared by `powZ.go` and `clearedPowers.go`. These
    carry `powZ.go`'s name at the baseline and `clearedPowers.go`'s name in the candidate.
  - Under that normalization, each of the 41 added items has a removed twin. Of these
    items, 18 are definitions and 23 are other top-level lines.
  - The removed items left unmatched are `powZ`, `powZ.go`, their boxed wrappers and the
    declarations of the runtime functions `lean_nat_mod` and `lean_nat_shiftr`.
  - All 55 changed items match except the declaration of `lean_nat_dec_eq`.
- Final head `95c9d5939c` against the candidate, over the 28 generated C files
  ([scripts/ccheck.sh](scripts/ccheck.sh); per-file `cmp` results in
  [c-check/final-vs-candidate-cmp.txt](c-check/final-vs-candidate-cmp.txt)):
  - 20 are byte-identical: `Bench`, `Chain`, `Conformance`, `Corpus`,
    `CoveringConformance`, `DegreeSort`, `Enclose`, the umbrella `HexCoverings`,
    `KernelModels`, `KernelRefutations`, `Kron`, `LaplaceWork`, `Lifting`, `Literal`,
    `McCallum`, `Model`, `Resultant`, `RootCount`, `RootCountConformance` and `Sample`.
  - 4 are byte-identical once the two instance symbols that the final head names
    explicitly are renamed. `instHashableMono__hexCoverings` becomes `instHashableMono`
    and `instInhabitedDensePolyRat__hexCoverings` becomes `instInhabitedDensePolyRat`.
    The renamed lines are `Basic` 34, `RefuteExport` 11, `CoveringExport` 2 and
    `Projection` 2.
  - 4 differ, after the same renaming (two lines of `Search`), only in permuted functions,
    with no function added, removed or otherwise changed
    ([c-check/final-vs-candidate.json](c-check/final-vs-candidate.json)):
    `Covering` (7 permuted), `Refute` (8), `Search` (41) and `Solve` (90). The other
    items of these files are identical: 1719, 1560, 5877 and 12976, counting
    declarations and other top-level lines as well as functions.
