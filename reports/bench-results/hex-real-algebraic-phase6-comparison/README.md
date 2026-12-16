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
