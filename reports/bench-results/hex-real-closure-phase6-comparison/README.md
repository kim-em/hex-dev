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
  before the later commits `7419f591ab` and `e2365989a4`. Their generated code is compared with
  the candidate's under [Generated code](#generated-code).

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
average recorded at the start of each of the 96 arms in [run/runs.json](run/runs.json) was
between 58.65 and 124.95, with 72.76 at the first and 62.34 at the last. The 4 arms of the
rerun ([rerun/runs.json](rerun/runs.json)) started at 50.66. The host has 192 CPUs.

[scripts/run.sh](scripts/run.sh) and [scripts/rerun.sh](scripts/rerun.sh) expect the two arm
executables at the scratch paths written in them, which are not part of this directory. To
reproduce the collection, rebuild `hexrealclosure_bench` at `dab03cf584` and at `1486aa01c1`,
check each executable against its SHA-256 in [binaries.json](binaries.json), and point the
scripts at the result.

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

Each of these medians lies near one of two levels, about 95 µs and about 126 µs.

## Generated code

Three commits after the candidate change Lean source. `7419f591ab` adds docstrings to private
helpers in six modules. `e2365989a4` removes `Conversion.extendBase` and
`Conversion.extendBase_context` from `TowerInclusion` and changes a docstring in `TowerCache`.
`e544674347` changes the docstring of the private `Tower.findCachedRoot` in `TowerCache`
again. The generated code of each commit was compared with that of the previous one. The C
classifiers replace every local-variable identifier `v_<name>_<n>_` by one token. For IR
declarations whose lines differ, the first normalization tested is renumbering variables and
join points (`x_N`, `block_N`) in order of first occurrence. Failing that, they erase those
numbers and compare the declaration's lines as a multiset; the join-point test also sorts each
join point's parameter list before sorting all lines, jump lines included. These multiset
tests do not check control flow or that the arguments of a jump correspond to the parameters
of its target. The results below are the classifiers' labels, that is, equality under these
normalizations.

`1486aa01c1` → `7419f591ab`, with [scripts/cclass.py](scripts/cclass.py) for C and
[scripts/irclass2.py](scripts/irclass2.py), which loads [scripts/irclass.py](scripts/irclass.py),
for the IR (results in [c-check/](c-check/)):

- Of the 157 generated C files under `HexRealClosure`, 156 are byte-identical. In
  `TowerCache.c`, the files are equal once local variables are erased.
- The compiler IR of the six changed modules (`lake lean <file> --
  -Dtrace.compiler.ir.result=true`) is identical for five. In `TowerCache`, 494 of 498
  declarations are identical; the other four are labelled line reordering (3) and join-point
  parameter permutation (1).

`7419f591ab` → `e2365989a4`, with [scripts/cfun.py](scripts/cfun.py)
(md5 `6511de60859fdceaf5340175684cdae9`) for C, which compares each top-level item of a file
separately, and [scripts/irrm.py](scripts/irrm.py) (md5 `7bb60e716e3ab4179cb048cacba53819`),
which lists removed declarations and then applies the tests of `irclass2.py` other than the
numeric-literal test, for the IR
(results in [c-check/e2365989a4/](c-check/e2365989a4/)):

- Of the 157 C files, 156 are byte-identical, `TowerCache.c` among them. In `TowerInclusion.c`
  the four functions compiled from `Conversion.extendBase` (`extendBase`, `extendBase___boxed`,
  `extendBase___lam__0` and `extendBase___lam__0___boxed`) and their prototypes are removed.
  The other 24 function definitions are equal once local variables are erased, and in the
  same order. Five external prototypes, for `OrderedFn.Infinitesimal.signImpl`,
  `Tower.Context.ofBase`, `Tower.Conversion.infinitesimal`, `RationalFn.instField` and
  `RationalFn.instDecidableEq`, are removed with the removed functions, their only callers.
  The 70 common non-definition items match after local identifiers are normalized; external
  prototypes occupy the 12 positions at which their order differs. A prototype is a declaration
  only, and the order of C prototype declarations has no effect on the compiled code.
- The IR of `TowerCache` is identical in all 498 declarations. In `TowerInclusion` the four
  declarations `Conversion.extendBase`, `Conversion.extendBase._boxed`,
  `Conversion.extendBase._lam_0` and `Conversion.extendBase._lam_0._boxed` are removed, and the
  other 21 are identical and in the same order.

`e2365989a4` → `e544674347`: all 157 C files are byte-identical
([c-check/e544674347/c-cmp.txt](c-check/e544674347/c-cmp.txt)), and so is the IR of
`TowerCache` ([c-check/e544674347/ir-cmp.txt](c-check/e544674347/ir-cmp.txt)). The edited
docstring is on a private definition, so the build of `e544674347` recompiled only
`TowerCache` and the lint target
([c-check/e544674347/built.txt](c-check/e544674347/built.txt)).

No benchmark or conformance driver refers to `extendBase`. The timings are those of
`1486aa01c1`. In the modules checked at each step, every common IR declaration was identical
or matched under one of the reported normalizations.
