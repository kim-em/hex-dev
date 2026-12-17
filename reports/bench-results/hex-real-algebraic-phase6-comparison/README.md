# HexRealAlgebraic Phase-6 regression comparison

This directory holds the Phase-6 performance regression check for
`HexRealAlgebraic` ([PLAN/Phase6.md](../../../PLAN/Phase6.md)): fresh builds of
the most recent committed benchmark baseline and of the current source,
measured in adjacent arms on the shared host. The protocol is the one of
[hex-rank-phase6-comparison](../hex-rank-phase6-comparison/), with the same
collector and verdict rule.

## Arms

- Baseline: `hexrealalgebraic_bench` built from `db8fb8ade` (#11297), the
  source of the last committed HexRealAlgebraic measurements
  ([real-algebraic-cancelling-sum](../real-algebraic-cancelling-sum/)). No tagged
  baseline exists, and the 45-anchor canonical capture
  ([real-algebraic-readiness-canonical-baseline](../real-algebraic-readiness-canonical-baseline/))
  predates the optimized executable
  ([performance history](../../hex-real-algebraic-performance-history.md)).
- Candidate: `hexrealalgebraic_bench` built from `04d851bef`, which
  contains #11558 (seeded local refinement in HexRoots).

Both arms use Lean 4.37.0-rc2. Each arm is identified by the SHA-256 of its
frozen executable, recorded in `binaries.json`. The `env.git_commit` field of
a lean-bench export is the commit of the run's working directory, not of the
executable.

## Selection

Every registration of `hexrealalgebraic_bench` except the external-comparator
anchors (bodies calling the FLINT, Z3 or Qqbar drivers): 106 of 205, listed in
[names.txt](names.txt). No registration is excluded for cost.

## Schedule

`scripts/bench/phase6_compare.py collect --blocks 2`. For each registration
the two arms run adjacently in two blocks, AB then BA; each arm is one
ordinary `run` with its declared configuration, pinned with `taskset` to one
leased CPU on NUMA node 1. The registrations whose fixture setup runs for tens
of minutes per arm (`runRationalCeil`, `runRationalQuotient`,
`runRationalRecognition`) each get their own shard; the others are split
round-robin into the remaining shards, one shard per leased CPU. The shard
files and the CPU list are retained with the results. Every completed export,
stdout and stderr is retained, with the host name and home directories
scrubbed. Nothing is discarded or retried by the collector. An earlier
four-block collection against a candidate built before #11558 was stopped for
cost; its completed runs are retained under `stopped-four-block/`.

## Verdict rule

Fixed before the results were examined. Per parameter, with a valid
per-call median in both arms of both blocks, the paired ratio is
candidate/baseline:

- regression: both ratios exceed 1.10 (lean-bench's ten-percent threshold);
- inconclusive: exactly one ratio exceeds 1.10;
- pass: otherwise.

A registration takes its worst parameter verdict. It is `invalid` when an arm
exits nonzero, has a failed or budget-truncated row, fails its declared
expected hash, lacks the registration, or has no row for a parameter its
declared schedule lists, and `incomplete` when a parameter lacks a pair in
either block. Parameters measured but excluded from lean-bench's verdict in
every run (below the signal floor or warm-up) are listed per registration as
`excluded_params`; they are not compared.

An inconclusive registration gets one unchanged rerun, a fresh two-block
collection of that registration alone. Its final disposition is the rerun's
verdict when the rerun passes or regresses; a registration inconclusive in both
collections is reported as inconclusive and attributed like a regression. Both
collections are retained and reported. Result-hash differences are reported
per parameter and each is explained; they do not change the timing verdict.
Root-isolation registrations are expected to differ in result hash after
#11353, which changes isolating squares. Every regression is attributed before
Phase 6 is claimed.

## Accepted cost

Two HexRoots changes after the baseline make `approx` slower and are accepted
costs of root isolation, recorded with their benefit in
[reports/hex-roots-performance.md](../../hex-roots-performance.md):

- #11327, [§Integer-scaled Taylor shift and coarse k = 0 discard](../../hex-roots-performance.md#integer-scaled-taylor-shift-and-coarse-k--0-discard)
  ([hex-roots-taylor-int](../hex-roots-taylor-int/));
- #11353, [§Floating-point seeding](../../hex-roots-performance.md#floating-point-seeding),
  which refines approximations from a coarser isolation;
  [§Local refinement start](../../hex-roots-performance.md#local-refinement-start)
  (#11558) recovers part of it.

A regression in an approximation registration attributed to these changes is
reported as an accepted cost, not as a new regression.

## Results

Campaign ([campaign/ra-merged.json](campaign/ra-merged.json)):
93 pass, 4 inconclusive, 9 regressions, 0 incomplete, 0 invalid. The unchanged
rerun of the four inconclusive registrations ([rerun/merged.json](rerun/merged.json))
passed `runFloor4`, `runEquality` and `runConj` and regressed `runFloor256`.
Final dispositions: 96 pass, 10 regressions, none inconclusive.

| registration | campaign ratios (AB, BA) | rerun ratios | disposition |
|---|---|---|---|
| runRounding | 2.02, 2.63 | | #11353 |
| runCompare64 | 1.38, 1.49 | | #11353 |
| runApprox | 1.29, 1.30 | | #11327 and #11353, accepted cost |
| runCompare256 | 1.72, 1.73 | | #11353 and #11558 |
| runCloseCompare | 1.23, 1.60 | | #11558 |
| runSign | 1.50, 1.55 | | #11558 |
| runCeil16 | 1.39, 1.43 | | not attributable to a change |
| runFloor16 | 1.11, 1.12 | | not attributable to a change |
| runFloor64 | 1.10, 1.10 | | not attributable to a change |
| runFloor256 | 0.87, 1.28 | 1.35, 1.33 | not attributed |

Result hashes differ in 36 registrations, listed under `hash_differences`.
They are the expected consequence of #11353: each of them hashes `checksum` of
its results, which includes the stored isolating square of every atom, and
seeding coarsens those squares (see [#11353](#11353-floating-point-seeding)). The
comparison, sign and rounding registrations hash only their decisions and
agree.

## Attribution

Every regression was attributed with four-block AB/BA pairs on frozen
executables built at the merge commits between the arms, one leased CPU per
registration ([scripts/bisect.sh](scripts/bisect.sh), `BLOCKS=4`). The
executables and their SHA-256 are in [binaries.json](binaries.json). Per-block ratios
(AB, BA, AB, BA), worst parameter:

| registration | full pair | #11327 | #11353 | rest after #11353 |
|---|---|---|---|---|
| runRounding | 2.04 2.29 2.55 2.17 | 1.00 1.33 1.03 1.01 | 2.32 2.23 3.06 2.35 | 0.96 0.76 0.87 0.92 |
| runCompare64 | 1.37 1.61 1.31 1.60 | 1.07 1.09 1.09 1.10 | 1.49 1.46 1.61 1.60 | 0.89 0.89 0.84 0.88 |
| runApprox | 1.31 1.32 1.32 1.31 | 1.20 1.12 1.18 1.14 | 1.29 1.30 1.16 1.32 | 0.95 0.90 0.91 0.92 |
| runCompare256 | 1.65 1.76 1.64 1.86 | 1.14 1.10 1.12 1.05 | 1.19 1.20 1.20 1.20 | 1.27 1.30 1.33 1.35 |
| runCloseCompare | 1.46 1.42 1.41 1.43 | 1.20 1.00 1.19 1.08 | 1.11 0.97 0.93 0.94 | 1.29 1.44 1.30 1.32 |
| runSign | 1.48 1.31 1.46 1.48 | 1.02 1.27 0.86 1.03 | 0.96 1.01 1.17 0.98 | 1.34 1.43 1.51 1.52 |
| runCeil16 | 1.33 0.81 0.97 1.04 | 1.02 1.01 0.78 1.30 | 0.99 1.00 1.27 1.27 | 1.06 0.84 1.08 1.08 |
| runFloor16 | 0.92 1.09 1.09 1.12 | 1.18 1.01 1.02 1.08 | 1.04 1.01 0.94 0.99 | 1.12 0.84 1.14 0.85 |
| runFloor64 | 0.91 1.03 0.85 0.87 | 1.03 1.03 0.85 1.01 | 0.92 1.00 0.99 0.90 | 1.08 0.98 1.33 0.87 |
| runFloor256 | 1.35 1.07 1.36 1.10 | 1.24 0.87 1.24 0.98 | 1.00 1.00 1.00 1.08 | 1.29 1.09 0.85 1.01 |

The step after #11353 was split further for the six registrations that still
regress ([attribution/after-11353](attribution/after-11353/),
[attribution/after-11544](attribution/after-11544/)):

| registration | #11408 | #11428 | #11515 | #11531 | #11546 | #11558 |
|---|---|---|---|---|---|---|
| runCloseCompare | 1.04 0.93 1.09 0.99 | 0.94 0.99 1.01 1.01 | 0.99 1.11 1.11 0.93 | 0.98 0.97 0.98 1.08 | 0.97 0.99 0.99 0.99 | 1.39 1.42 1.31 1.30 |
| runSign | 1.00 0.99 1.23 1.20 | 0.95 1.15 1.01 1.00 | 1.20 1.00 1.02 1.00 | 1.00 1.01 1.01 1.00 | 1.03 1.19 1.20 1.06 | 1.38 1.54 1.47 1.63 |
| runCompare256 | 1.00 1.01 1.06 1.09 | 1.00 1.04 1.02 1.01 | 1.01 0.97 0.97 1.08 | 0.98 0.92 1.09 0.92 | 0.99 1.01 1.02 0.96 | 1.28 1.36 1.31 1.29 |
| runCompare64 | 0.98 0.99 1.00 1.00 | 0.94 0.99 1.00 1.05 | 0.95 1.03 0.94 1.02 | 0.98 0.98 0.98 0.98 | 1.11 1.06 1.04 1.07 | 0.80 0.89 0.89 0.85 |
| runRounding | 1.11 1.10 1.09 1.01 | 0.83 0.92 0.90 1.09 | 1.11 1.06 1.03 0.91 | 1.00 0.98 1.04 1.10 | 1.02 1.05 1.14 1.05 | 0.84 0.85 0.73 0.90 |
| runApprox | 0.99 1.03 1.01 1.04 | 1.00 0.99 1.00 1.00 | 1.06 1.03 1.02 1.01 | 0.99 0.87 1.02 0.97 | 0.98 0.99 1.01 1.01 | 0.91 0.88 0.91 0.90 |

#11547 and #11544 leave the executable byte-identical to the one after
#11531, and #11563 to the one after #11546; #11558 and the candidate
`04d851bef` build the same executable. The three pairs of byte-identical
executables were measured too and are retained (`r1-11544`, `r3-n2n3`,
`r5-n4cand`); they read 0.81–1.17, the spread of this schedule on the shared
host. An earlier two-block split
([attribution/two-block](attribution/two-block/)) is superseded by the
four-block one.

### #11353, floating-point seeding

Per-call medians, executable before → after #11353:

| registration | median (µs) | per-block ratios |
|---|---|---|
| runRounding | 15.7 → 36.8 | 2.32 2.23 3.06 2.35 |
| runCompare64 | 33.6 → 51.3 | 1.49 1.46 1.61 1.60 |
| runApprox | 84.8 → 110.5 | 1.29 1.30 1.16 1.32 |
| runCompare256 | 74.9 → 90.0 | 1.19 1.20 1.20 1.20 |

Cause: #11353 stores coarser isolating squares (√2 at 17 bits instead of 21),
so every operation on an already-built atom refines further before it can
decide. The same coarser squares account for the 36 result-hash differences
under [Results](#results). Construction is where #11353 is faster; the net effect on workloads
that build atoms is below.

### #11558, local refinement start

`runCloseCompare`, `runSign` and `runCompare256` regress at #11558 (table
above); the same change improves `runCompare64` (0.80–0.89), `runRounding`
(0.73–0.90) and `runApprox` (0.88–0.91). Since #11558, `refineTo?` lands at
about its target precision instead of past it, so `realCompare`'s doubling
schedule takes one more step on `runCloseCompare` (1 → 2) and on the sign of
√2·2⁻⁵⁰ (2 → 3), and on `runCompare256` each step after the first takes two
Newton rounds instead of one (31–33 µs instead of 15–17 µs per step). The
regression is in the caller's schedule, not in `refineTo?`; it is addressed
in `realCompare`, separately from this comparison.

### #11327

`runApprox` regresses at #11327 (1.12–1.20), the accepted cost recorded in
[hex-roots-performance.md](../../hex-roots-performance.md).

### Not attributed to a change

`runCeil16`, `runFloor16` and `runFloor64` regress in the two-block campaign
but pass in the four-block pair of the same executables, and no step of the
split regresses them. Their four-block ratios lie within the 0.81–1.17 spread
of the pairs of byte-identical executables. They are not attributable to a
change.

`runFloor256` regresses in its rerun (1.35, 1.33) and is inconclusive in the
four-block pair. It is not attributed: the excess appears only in the AB-order
blocks (1.35, 1.07, 1.36, 1.10), and its cause was not identified.

## End-to-end net effect of #11353

Adjacent arms built at `211f42abb6` (the sole parent of #11353) and
`55f8e919a1` (#11353), AB/BA on leased CPUs ([scripts/e2e.sh](scripts/e2e.sh),
data in [end-to-end/](end-to-end/)). Ratios are B/A.

| workload | B/A |
|---|---|
| CAD QE, 7 registrations, 4 blocks | 0.36–0.43 in every block |
| RealClosure towers and transport (runPoly 0.28, runPacked 0.30, runTransport 0.32, runCanonical 0.34, runPolyCached 0.34, runPackedCached 0.35, runTransportCached 0.38), 4 blocks | 0.28–0.38 |
| RealClosure, the 9 other registrations, 4 blocks | 0.96–1.06 |
| RealClosure runYun | inconclusive, below |
| `HexRealTactic/Tests.lean` under `lake lean`, 4 trials | 1.00 |
| nra sweep, 103 instances, 2 trials AB/BA, timeout 300 s | 0.937 total over the 176 pairs where neither arm timed out (4286 → 4016 s); geometric mean 0.994; elaboration 0.890 |

- The nra sweep has identical outcomes in every pair: 146 proved, 28
  declined, 2 counterexample, 30 timeout. Per family: hycomp 0.877, zankl
  0.859, kissing 0.979, meti-tarski 1.054, corpus 1.053.
- Arm order matters on the sweep: the AB trial reads 0.854 and the BA trial
  1.045. This is host context for the per-family figures, which carry that
  spread; the two orders are not averaged into one number.
- `HexRealTactic/Tests.lean`: A ran 20.39, 20.42, 20.39 s after a cold first
  run of 24.4 s; B ran 20.91, 20.15, 20.42, 20.46 s.
- `runYun` stayed inconclusive after its one unchanged rerun
  ([end-to-end/rc-yun-rerun](end-to-end/rc-yun-rerun/)): 1.36, 0.99, 0.98, 1.33,
  then 1.29, 1.36, 1.02, 1.01. Its per-block medians are bimodal, at about
  93 µs and about 125 µs, in both arms. It times the Yun recurrence alone
  (`Yun.decomposeRaw`), polynomial arithmetic with no root isolation, which
  #11353 does not touch: #11353 changes only HexRoots.

The SMT-LIB instances of the sweep are not retained; the sweep records only
their names, outcomes and times ([end-to-end/sweep.jsonl](end-to-end/sweep.jsonl),
selection in [scripts/sweep-names.txt](scripts/sweep-names.txt)).

## Disposition

The per-operation slowdowns of #11353 on already-built atoms are a few tens
of microseconds. Its construction gain dominates every workload measured that
builds atoms: CAD QE 2.3–2.8× faster, RealClosure towers 2.6–3.6× faster, the
nra sweep neutral to faster, RealTactic elaboration neutral. They are accepted
together with #11327's `approx` cost. #11558's caller-side cost in
`realCompare` gets a schedule fix in `realCompare` itself.
`runCeil16`, `runFloor16` and `runFloor64` are not attributable to a change,
and `runFloor256` is not attributed.

## Data

- [binaries.json](binaries.json): every executable measured, with commit and SHA-256.
- [campaign/](campaign/), [rerun/](rerun/): the two-block collection and its rerun.
- [stopped-four-block/](stopped-four-block/): the stopped earlier collection.
- [attribution/](attribution/): the four-block split (`four-block`,
  `after-11353`, `after-11544`) and the superseded two-block split.
- [end-to-end/](end-to-end/): CAD and RealClosure exports, the RealTactic
  trials (`tactic.jsonl`) and the sweep records.
- [scripts/](scripts/): the drivers and name lists that produced them.
