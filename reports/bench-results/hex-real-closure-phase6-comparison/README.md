# HexRealClosure Phase-6 regression comparison

This directory holds the Phase-6 performance regression check for `HexRealClosure`
([PLAN/Phase6.md](../../../PLAN/Phase6.md)). It compares a build of the source before any
Phase-6 edit with a build of the Phase-6 source, measured in adjacent arms on the shared host.
The protocol is that of [hex-rank-phase6-comparison](../hex-rank-phase6-comparison/), with the
same collector and verdict rule.

## Arms

- Baseline: `hexrealclosure_bench` built from `dab03cf584`, the `main` commit before the first
  Phase-6 commit of `HexRealClosure`. There is no committed Phase-6 benchmark baseline for this
  library on this harness, so the comparison is pinned to that commit.
- Candidate: `hexrealclosure_bench` built from `1486aa01c1`, the Phase-6 source of this change
  before the docstrings of nine private helpers were added in `7419f591ab`. The generated code
  of `7419f591ab` is compared with the candidate's under [Generated code](#generated-code).

Both commits have the same `lean-toolchain` (`leanprover/lean4:v4.37.0`) and byte-identical
`lake-manifest.json`. Each arm is identified by the SHA-256 of its frozen executable, recorded
in [binaries.json](binaries.json). The baseline executable was restored from Lake's artifact
cache. The candidate was linked locally by a guarded build with the artifact cache off, which
built only `HexRealClosure.Bench` and restored every other module. Both arms ran in the same
working tree, checked out at the candidate commit, so the `git_commit` field of every export
reads `1486aa01c1` for both arms; the field records the working tree, not the executable.

## Selection

All 24 registrations of `hexrealclosure_bench` are compared: 2 with an expected complexity and
22 fixed benchmarks. Their `list` output is byte-identical between the arms. They are listed
in [names.txt](names.txt).

## Schedule

The collection ran [scripts/run.sh](scripts/run.sh), which calls
`scripts/bench/phase6_compare.py collect --blocks 2`. For each registration, the two arms run
adjacently in two blocks, AB then BA. Each arm is one ordinary `run` with its declared
configuration, pinned to one CPU that `scripts/bench/idle_core.py` selected and leased. Every
completed export, stdout and stderr is retained under [run/](run/), and the unchanged rerun is
under [rerun/](rerun/). Nothing was discarded or retried. As context only, the one-minute load
average was 72.76 at the start of the collection and 54.04 at its end, and 50.66 during the
rerun (192 CPUs).

## Verdict rule

The rule was fixed before any results were examined. For each parameter with a valid per-call
median in both arms of both blocks, the paired ratio is candidate/baseline:

- regression: both ratios exceed 1.10;
- inconclusive: exactly one ratio exceeds 1.10;
- pass: otherwise.

The registration verdict, the single unchanged rerun of an inconclusive registration and the
handling of result hashes are as in [hex-rank-phase6-comparison](../hex-rank-phase6-comparison/).

## Results

The collection ([run/analysis.json](run/analysis.json)) gave 23 passes, 1 inconclusive,
0 regressions, 0 incomplete and 0 invalid. No result hash differs between the arms. For each
passing registration, take the median over its parameters of the per-parameter median ratio.
These medians lie between 0.950 (`runPacked`) and 1.020 (`runPoly`).

`runYun` was inconclusive, with paired ratios 1.309 (AB) and 0.992 (BA). It was rerun once,
unchanged ([scripts/rerun.sh](scripts/rerun.sh), [rerun-names.txt](rerun-names.txt),
[rerun/analysis.json](rerun/analysis.json)), and passed, with ratios 1.009 and 0.752, so its
disposition is pass. Its per-call medians in nanoseconds, from the exports:

| Collection | Block | Baseline | Candidate |
| --- | --- | ---: | ---: |
| run | AB | 96724 | 126611 |
| run | BA | 128046 | 127037 |
| rerun | AB | 125301 | 126410 |
| rerun | BA | 126781 | 95395 |

Both arms move between two levels, about 95 µs and about 126 µs, independently of the arm and
the block, and their minima agree (about 94 µs for the baseline and 91.5 µs for the
candidate). The difference in the first block is a change of level, not of the code.

## Generated code

The docstring commit `7419f591ab` changes only docstrings of private helpers in six modules.
Its generated code was compared with the candidate's, using the classifiers of the
`HexRealClosure` Phase-6 stack: [scripts/cclass.py](scripts/cclass.py) for C and
[scripts/irclass2.py](scripts/irclass2.py), which loads [scripts/irclass.py](scripts/irclass.py),
for the IR. The results are in [c-check/](c-check/):

- Of the 157 generated C files under `HexRealClosure`, 156 are byte-identical. In
  `TowerCache.c`, the files are equal once local-variable numbers are erased.
- The compiler IR of the six changed modules (`lake lean <file> --
  -Dtrace.compiler.ir.result=true`) is identical for five. In `TowerCache`, 494 of 498
  declarations are identical; the other four differ by a reordering of lines (3) and by a
  permutation of join-point parameters (1), with nothing else changed.

The timings of the candidate therefore stand for `7419f591ab`.
