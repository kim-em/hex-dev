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
  The comparison is evidence for this commit; later changes to the
  benchmark's inputs are not covered by it.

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

A registration's verdict is the first that applies of: `invalid`, when an
arm exits nonzero, has a failed or budget-truncated row, fails its declared
expected hash, lacks the registration, has no row for a parameter its
declared schedule lists, or (for a fixed-input registration) reports repeat
runs whose result hashes disagree; `regression`, when any compared parameter regresses;
`incomplete`, when a parameter lacks a pair in either block or no parameter is
compared; `inconclusive`, when any compared parameter is inconclusive; and
`pass`. Parameters measured but excluded from lean-bench's verdict in
every run (below the signal floor or warm-up) are listed per registration as
`excluded_params`; they are not compared.

An inconclusive registration gets one unchanged rerun, a fresh two-block
collection of that registration alone. Its final disposition is the rerun's
verdict when the rerun passes or regresses; a registration inconclusive in both
collections is reported as inconclusive and attributed like a regression. Both
collections are retained and reported. Result-hash differences between the two arms are
reported per parameter and each is explained; they do not change the timing verdict.
Root-isolation registrations are expected to differ in result hash after
#11353, which changes isolating squares. Every regression is attributed before
Phase 6 is claimed.

## Accepted cost

#11353 records, with its benefit, that operations on already-built atoms
are slower because its atoms are coarser and are refined more often
([§Floating-point seeding](../../hex-roots-performance.md#floating-point-seeding));
[§Local refinement start](../../hex-roots-performance.md#local-refinement-start)
(#11558) recovers part of the `approx` cost. A regression attributed to
#11353 on already-built atoms is reported as that accepted cost, not as a new
regression. #11327's `approx` cost is accepted on net effect by coordinator
ruling (see [#11327](#11327)).

## Results

Campaign ([campaign/ra-merged.json](campaign/ra-merged.json)): 93 pass,
4 inconclusive, 9 regressions, 0 incomplete, 0 invalid. The unchanged rerun of
the four inconclusive registrations ([rerun/merged.json](rerun/merged.json))
passed `runFloor4`, `runEquality` and `runConj` and regressed `runFloor256`.
Final dispositions: 96 pass, 10 regressions, none inconclusive.

| registration | campaign ratios (AB, BA) | rerun ratios | attribution |
|---|---|---|---|
| runRounding | 2.0243, 2.6266 | | #11353 |
| runCompare64 | 1.3841, 1.4872 | | #11353 |
| runApprox | 1.2891, 1.3049 | | #11353 and #11327, accepted cost |
| runCompare256 | 1.7226, 1.7258 | | #11353 and #11558 |
| runCloseCompare | 1.2337, 1.5963 | | #11558 |
| runSign | 1.5048, 1.5469 | | #11558 |
| runCeil16 | 1.3938, 1.4267 | | not attributed |
| runFloor16 | 1.1109, 1.1217 | | not attributed |
| runFloor64 | 1.1001, 1.1012 | | not attributed |
| runFloor256 | 0.8702, 1.2845 | 1.3470, 1.3334 | not attributed |

Four regressions are not attributed (below), so this comparison does not
meet the Phase-6 performance exit criterion for HexRealAlgebraic, and
Phase 6 is not claimed on it; the [post-fix comparison](#post-fix-comparison) is the one recorded for Phase 6.

Result hashes differ between the campaign arms in 36 registrations, listed
under `hash_differences`. They are the expected consequence of #11353: each of
them hashes `checksum` of its results, which includes the stored isolating
square of every atom, and seeding coarsens those squares (see
[#11353](#11353-floating-point-seeding)). `runOrder` is among them because it
hashes the `min` and `max` it returns along with its decisions. The other
comparison, sign and rounding registrations hash only decisions and agree.
The attribution pairs also show a change the campaign pair hides:
`runApprox` changes from `0x49e27486baec8d51` to `0x35a0118447329ee5` at #11353
and back at #11558. It hashes the approximation's coordinates and radius;
#11353 changes the radius returned for √2 and #11558's refinement start
restores it ([hex-roots-performance.md](../../hex-roots-performance.md)).

## Attribution

Every regression was investigated with four-block AB/BA pairs on frozen
executables built at the merge commits between the arms, one leased CPU per
registration ([scripts/bisect.sh](scripts/bisect.sh), `BLOCKS=4`). The
executables and their SHA-256 are in [binaries.json](binaries.json). The
four-block rule, also fixed in advance and recorded in each `analysis.json`,
is: regression when the median of the four paired ratios exceeds 1.10 and at
least three of them do; inconclusive when the median exceeds 1.10 otherwise;
pass otherwise. Per-block ratios (AB, BA, AB, BA), worst parameter:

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

The step after #11353, where `runCloseCompare`, `runSign` and `runCompare256`
regress, was split further for those three and for `runCompare64`,
`runRounding` and `runApprox`, which pass there ([attribution/after-11353](attribution/after-11353/),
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
`r5-n4cand`); they read 0.81–1.17. `runSign` is inconclusive at #11408 and at
#11546 (two of four blocks above 1.10, median just above it), and regresses only at
#11558. An earlier two-block split ([attribution/two-block](attribution/two-block/))
is superseded by the four-block one.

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
under [Results](#results). Construction is where #11353 is faster; its effect
on workloads that build atoms is below.

### #11558, local refinement start

`runCloseCompare`, `runSign` and `runCompare256` regress at #11558 (table
above); the same change improves `runCompare64` (0.80–0.89), `runRounding`
(0.73–0.90) and `runApprox` (0.88–0.91). The explanation, from the source:
since #11558, `refineTo?` lands at about its target precision instead of past
it, and `realCompare` (`HexNumberField/Nearest.lean`) refines both atoms along
a doubling schedule of targets, so a comparison whose inputs used to overshoot
into a deciding precision can now need further schedule steps, each a Newton
round or more. The step counts are not part of this record; a change to
`realCompare`'s schedule that addresses this needs its own measurement.

### #11327

`runApprox` regresses at #11327: 1.20, 1.12, 1.18, 1.14, about 74.7 → 86.6 µs
per call (+12 µs). In exchange #11327 makes isolation 1.2–1.8× faster across
the degree 20–32 families, inputs below 21 coefficients 1.4–1.9× faster and the
Taylor shift 1.2–2.4× faster
([hex-roots-performance.md](../../hex-roots-performance.md#integer-scaled-taylor-shift-and-coarse-k--0-discard)).
The cost is accepted on net effect (coordinator ruling, 2026-12-17). Its cause
is inferred, not measured: `approx` shifts at the centres of an already-built
atom, and the integer-scaled shift's `2^{e(n−1−j)}` scalings may outweigh its
saving at large-exponent centres. Recovering it is #11689.

### Not attributed

- `runCeil16`, `runFloor16` and `runFloor64` regress in the two-block campaign
  and pass in the four-block pair of the same executables. No step of the
  split regresses them. Single blocks still exceed the 0.81–1.17 spread of the
  byte-identical pairs (`runCeil16` 1.33 in the full pair, 1.30 at #11327;
  `runFloor64` 1.33 after #11353), and the superseded two-block split records
  `runFloor16` regressing after #11353 (1.1364, 1.1193). Their cause was not
  identified.
- `runFloor256` regresses in its rerun (1.35, 1.33) and is inconclusive in the
  four-block pair. The excess appears only in the AB-order blocks (1.35, 1.07,
  1.36, 1.10); its cause was not identified.

## End-to-end net effect of #11353

Adjacent arms built at `211f42abb6` (the sole parent of #11353) and
`55f8e919a1` (#11353), AB/BA on leased CPUs ([scripts/e2e.sh](scripts/e2e.sh),
data in [end-to-end/](end-to-end/)). The lean-bench ratios are B/A ratios of
arm medians per block.

| workload | B/A |
|---|---|
| CAD QE, 7 registrations, 4 blocks | 0.36–0.43 in every block |
| RealClosure towers and transport (runPoly 0.28, runPacked 0.30, runTransport 0.32, runCanonical 0.34, runPolyCached 0.34, runPackedCached 0.35, runTransportCached 0.38), 4 blocks | 0.28–0.38 |
| RealClosure, the 9 other registrations, 4 blocks | 0.96–1.06 |
| RealClosure runYun | inconclusive, below |
| `HexRealTactic/Tests.lean` under `lake lean`, 4 trials | 1.00 (ratio of arm medians) |
| nra sweep, 103 instances, 2 trials, timeout 300 s | mixed: trial 0 (AB) 0.854, trial 1 (BA) 1.045 |

- The nra sweep has identical outcomes in every pair: 146 proved, 28
  declined, 2 counterexample, 30 timeout. Each order ran in a different trial,
  so the 0.854 / 1.045 split is not separable from trial conditions. Pooled
  over both trials, the 176 pairs where neither arm timed out total 4286 s for
  A and 4016 s for B (ratio of totals 0.937); the geometric mean of paired
  ratios is 0.994 and the elaboration-time ratio of totals 0.890. Per family,
  pooled: hycomp 0.877, zankl 0.859, kissing 0.979, meti-tarski 1.054,
  corpus 1.053. These pooled figures carry the trial spread and are not
  reported as a gain.
- `HexRealTactic/Tests.lean`, in trial order: A 24.39 (cold), 20.42, 20.40,
  20.39 s; B 20.91, 20.15, 20.42, 20.46 s.
- `runYun` stayed inconclusive after its one unchanged rerun
  ([end-to-end/rc-yun-rerun](end-to-end/rc-yun-rerun/)): 1.36, 0.99, 0.98, 1.33,
  then 1.29, 1.36, 1.02, 1.01. Its per-block medians are bimodal, at about
  93 µs and about 125 µs, in both arms. It times the Yun recurrence alone
  (`Yun.decomposeRaw`), polynomial arithmetic with no root isolation, which
  #11353 does not touch: #11353 changes only HexRoots.

Sweep inputs: the 83 SMT-LIB instances are identified by path and SHA-256 in
[end-to-end/sweep-inputs.sha256](end-to-end/sweep-inputs.sha256); the 20
`corpus` instances are generated by `scripts/bench/coverings_sweep.py` at
`55f8e919a1`. The instance files are not retained; the sweep records hold
their names, outcomes and times ([end-to-end/sweep.jsonl](end-to-end/sweep.jsonl),
selection in [scripts/sweep-names.txt](scripts/sweep-names.txt)).

## Post-fix comparison

After #11735 (the `realCompare` schedule change for #11558), the comparison
was repeated with the same selection, schedule and verdict rule:

- Baseline: `hexrealalgebraic_bench` at `db8fb8ade` (#11297), as above.
- Candidate: `hexrealalgebraic_bench` at `c6ba99ee7` (the #11735 merge
  commit). Both arms use Lean 4.37.0-rc2.

Both executables were rebuilt on the measurement host; their SHA-256 values
(`post-fix-baseline`, `post-fix-candidate` in [binaries.json](binaries.json))
differ from the earlier builds of the same commits, so every number in this
section compares the two rebuilt executables. Both are statically linked to
the Lean runtime ([post-fix/ldd.txt](post-fix/ldd.txt)). The 106 registrations ran in eight shards, the three
long-setup registrations in their own shards as before. Each shard ran on one
CPU chosen as the least busy of CPUs 96–191 at its start, with both arms of
every pair on that CPU; the CPU and the host load at the start and end of each
shard are in its `.log`, and the load at the start of every run in
`runs.json`. The one-minute load at the start of each run was 56–130.

Campaign ([post-fix/campaign/ra-merged.json](post-fix/campaign/ra-merged.json)):
94 pass, 7 regressions, 4 inconclusive, 1 invalid, 0 incomplete. The
unchanged rerun of the four inconclusive registrations
([post-fix/rerun/merged.json](post-fix/rerun/merged.json)) passed `runFloor64`
(1.0916, 1.0749), `runCeil256` (0.8357, 0.9787) and `runCeil4` (0.9570,
0.7042); `runFloor4` was inconclusive again (1.2409, 0.9843 in the campaign;
1.1650, 1.0044 in the rerun). Final dispositions: 97 pass, 7 regressions,
1 inconclusive, 1 invalid.

| registration | campaign ratios (AB, BA) | disposition |
|---|---|---|
| runRounding | 2.0567, 2.5070 | #11353, accepted cost |
| runCompare64 | 1.3700, 1.5622 | #11353, accepted cost |
| runApprox | 1.3776, 1.2685 | #11353 and #11327, accepted cost |
| runCompare256 | 1.2748, 1.3433 | #11353 accepted cost; #11558 part reduced by #11735 |
| runCloseCompare | 1.3775, 1.4171 | #11558, schedule trade accepted with #11735 |
| runSign | 1.1537, 1.2091 | #11558, reduced by #11735 |
| runFloor256 | 1.2211, 1.2312 | no single arm; accepted constant factor (below) |
| runFloor4 | 1.2409, 0.9843; rerun 1.1650, 1.0044 | inconclusive in both collections; cause unknown |
| runRationalCeil | 2097152: 1.0585, 1.0545 | invalid: the baseline row at 2097152 hit its cap in block 1 |

- #11353: the coordinator accepted it on its end-to-end result (2026-12-17
  01:27Z): CAD QE 0.36–0.43, RealClosure towers and transport 0.28–0.38, nra
  sweep geometric mean 0.994 with identical outcomes; see
  [End-to-end net effect of #11353](#end-to-end-net-effect-of-11353). It
  covers `runRounding`, `runCompare64`, `runApprox` and its part of
  `runCompare256`.
- #11558 and #11735: #11735 keeps every #11558 gain and reduces `runSign`
  and `runCompare256`. The remaining `runCloseCompare` cost is the
  constant-factor schedule trade ruled with #11735 (coordinator ruling,
  2026-12-17 07:20Z); the measured alternative, a band schedule that recovers
  `runCloseCompare` (−23.5%) at a cost to `runCompare64` (+16.2%), is recorded
  in #11735.
- `runFloor256` now regresses in both orders (1.22, 1.23). In the earlier
  four-block comparison the excess was in the AB-order blocks only; the
  original two-block campaign exceeded the threshold in BA, and its rerun in
  both orders. Its attribution is
  below. `runFloor4` is inconclusive in both collections; its cause is not
  known.
- `runRationalCeil` is invalid because one baseline row was cut at its cap;
  its ratios at that parameter, 1.0585 and 1.0545 (median 1.0565), are below
  the threshold, and its other parameters read 0.99–1.03. An invalid verdict is
  not an inconclusive one, so it gets no rerun.

Result hashes differ between the arms in 38 registrations: the 36 of the
first campaign, explained under [Results](#results), and `runHardIntPow` and
`runHardBareIntPow`, whose declared expected hashes changed with #11720
(Newton target fix) between the two candidates.

### `runFloor256` attribution

Four-block AB/BA pairs of `runFloor256` alone on frozen executables at the
merge commits of the span, each pair on its own CPU, with the collection
under a 32 GiB memory limit (`systemd-run --user --scope -p MemoryMax=32G
-p MemorySwapMax=0` around `phase6_compare.py collect`); the one-minute host
load at the start of each run (`runs.json`) was 80–84
([post-fix/floor256-attribution/](post-fix/floor256-attribution/)). The new
arms are `post-fix-11327`, `post-fix-11353`, `post-fix-11558` and
`post-fix-head` in [binaries.json](binaries.json). `cfb52f57b` builds the
same executable as `211f42abb`, the sole parent of #11353 (`after-11327`
above), so the second step is exactly #11353.

| step | per-block ratios (AB, BA, AB, BA) | median | verdict |
|---|---|---|---|
| `db8fb8ade` → `c6ba99ee7` (full pair) | 1.29 1.14 1.26 1.33 | 1.274 | regression |
| `db8fb8ade` → `cfb52f57b` (#11297..#11327) | 0.94 1.27 0.81 1.24 | 1.090 | pass |
| `cfb52f57b` → `55f8e919a` (#11353) | 1.03 1.31 0.79 1.22 | 1.126 | inconclusive |
| the same, unchanged rerun | 0.82 1.03 0.85 1.06 | 0.939 | pass |
| `55f8e919a` → `a8b319e28` (through #11558) | 1.07 0.85 0.99 0.85 | 0.920 | pass |
| `a8b319e28` → `c6ba99ee7` (through #11735) | 0.81 1.02 1.27 1.01 | 1.018 | pass |
| `c6ba99ee7` → `d93071d21` (HEAD) | 1.28 1.00 0.99 1.00 | 0.997 | pass |

The full-pair regression reproduces, and no individual step meets the
four-block regression rule: the #11353 step was inconclusive (1.126) and
passed on its one rerun. The per-run medians of every executable fall
mostly in two clusters about 25% apart, a fast and a slow one, with some
intermediate values (for example 4.18 µs at `55f8e919a` and 4.40 µs at
`a8b319e28`; per-call medians in the exports). The fast cluster drifts
up by about 10% across #11297..#11735, from 3.92 µs at `db8fb8ade` through
3.93–4.10 µs (`cfb52f57b`, `55f8e919a`) and 4.07–4.13 µs (`a8b319e28`) to
4.20–4.38 µs at `c6ba99ee7` and 4.35 µs at HEAD; the slow cluster moves from
4.80–4.96 µs to 5.32–5.62 µs. Which cluster each run lands in dominates the paired
ratios: in the full pair the `c6ba99ee7` runs read 4.47–6.08 µs and the
`db8fb8ade` runs 3.92–4.83 µs. The bimodality resembles the
[layout-dependent slow mode](../hex-rank-phase6-comparison/README.md#lean-v4360-a-layout-dependent-slow-mode)
of the Rank comparison; it was not profiled here, so the mechanism is not
established. The coordinator accepted `runFloor256` as a constant factor in
compiled code, under 10% per arm, with no fix and no finer split
(coordinator ruling, 2026-12-18 00:22Z).

### Head check

The post-fix candidate `c6ba99ee7` is built with Lean 4.37.0-rc2; the Phase 6
head `d93071d21` is on Lean 4.37.0 with updated package pins and a changed
`HexBasic/Sort.lean`, while the HexRealAlgebraic sources and the bench driver
are unchanged. The two were compared on the same selection, schedule and
verdict rule ([post-fix/head-check/](post-fix/head-check/); arms
`post-fix-candidate` and `post-fix-head` in [binaries.json](binaries.json)),
in eight shards on one CPU each (105, 119, 128, 129, 132, 135, 178, 184),
each collection under the same 32 GiB memory limit. The one-minute host load
at the start of each run (`runs.json`) was 62–331, and 182–220 in the rerun;
each shard's `.log` records it at the shard's start and end.

Campaign ([post-fix/head-check/rh-merged.json](post-fix/head-check/rh-merged.json)):
94 pass, 12 inconclusive, no regression, no hash difference. The median of
the 142 rung medians is 0.999. The unchanged rerun of the twelve
([post-fix/head-check/re-merged.json](post-fix/head-check/re-merged.json))
passed eleven; `runCompare16` was inconclusive again, with the excess in the
AB-order block both times (1.5248, 0.9934; rerun 1.3939, 1.0066). Final:
105 pass, 1 inconclusive, no regression. `runFloor256` passes here
(0.8992, 1.0678), as in its four-block step above (median 0.997).

## Disposition

From the post-fix comparison, for `HexRealAlgebraic` at `c6ba99ee7`:

- #11353: per-operation costs on already-built atoms, accepted on net effect
  (coordinator, 2026-12-17 01:27Z): `runRounding`, `runCompare64`,
  `runApprox` and part of `runCompare256`.
- #11327: `runApprox` +12 µs per call, accepted on net effect (coordinator
  ruling, 2026-12-17); follow-up #11689.
- #11558 with #11735: `runCloseCompare`, and the remaining part of
  `runSign` and `runCompare256`, accepted as the schedule trade
  (coordinator, 2026-12-17 07:20Z).
- `runFloor256` (regression in both orders): no single arm; a cumulative
  drift of about 10% over #11297..#11735 with run-to-run bimodality, accepted
  as a constant factor (coordinator, 2026-12-18 00:22Z); see
  [`runFloor256` attribution](#runfloor256-attribution).
- `runFloor4` (inconclusive twice): cause unknown, recorded as such.
- `runRationalCeil`: invalid at its largest parameter (baseline cap hit).
- Head check, `c6ba99ee7` → `d93071d21`: no regression; `runCompare16`
  inconclusive twice with the excess in the AB-order block only, recorded as
  such. The dispositions above therefore stand for `HexRealAlgebraic` at
  `d93071d21`.

`HexRealAlgebraicTheory` has no computational benchmark
([SPEC/benchmarking.md §Mathlib-free benches](../../../SPEC/benchmarking.md#mathlib-free-benches)).

## Data

- [binaries.json](binaries.json): every executable measured, with commit and SHA-256.
- [post-fix/](post-fix/): the campaign and rerun after #11735 and the
  `runFloor256` attribution (`floor256-attribution`) and the head check
  (`head-check`), with a `.log` per shard
  giving its CPU and the host load at start and end.
- [campaign/](campaign/), [rerun/](rerun/): the two-block collection and its rerun.
- [stopped-four-block/](stopped-four-block/): the stopped earlier collection.
- [attribution/](attribution/): the four-block split (`four-block`,
  `after-11353`, `after-11544`) and the superseded two-block split.
- [end-to-end/](end-to-end/): CAD and RealClosure exports, the RealTactic
  trials (`tactic.jsonl`), the sweep records and input checksums.
- [scripts/](scripts/): the drivers and name lists that produced them.
