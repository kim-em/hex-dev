# HexRank Phase-6 regression comparison

This directory holds the Phase-6 performance regression check for `HexRank`
([PLAN/Phase6.md](../../../PLAN/Phase6.md)): fresh builds of the most recent
committed benchmark baseline and of the current source, measured in adjacent
arms on the shared host.

## Arms

- Baseline: `hexrank_bench` built from `8b129a0ff` (#10584), the source of the
  last committed HexRank measurements
  ([hex-rank-10352](../hex-rank-10352/)), with its own pinned toolchain
  (Lean 4.35.0-rc3). That source's `HexLLL/ffi/lean_hexlll_provider.c` needs
  the five-line `_GNU_SOURCE` guard from `78e6fdbab` (#11061) to compile on
  this host; it was added, uncommitted, to the baseline build only.
- Candidate: `hexrank_bench` built from `9486e4a75` (Lean 4.37.0-rc2).

Each arm is identified by the SHA-256 of its frozen executable, recorded in
`binaries.json`. The `env.git_commit` field of a lean-bench export is the
commit of the run's working directory, not of the executable.

## Selection

Every registration of `hexrank_bench` except the external-comparator anchors
(tag `external`): 266 of 447, listed in [names.txt](names.txt). No
registration is excluded for cost.

## Schedule

`scripts/bench/phase6_compare.py collect --blocks 2`. For each registration
the two arms run adjacently in two blocks, AB then BA; each arm is one
ordinary `run` with its declared configuration, pinned with `taskset` to one
leased CPU on NUMA node 1. The registrations are split round-robin into
shards, one shard per leased CPU; the shard files and the CPU list are
retained with the results. Both arms run the lean-bench revision pinned by
their own source, recorded per export as `lean_bench_version`. Every completed export, stdout and stderr
is retained, with the host name and home directories scrubbed. Nothing is
discarded or retried by the collector. An earlier four-block collection was
stopped for cost; its completed runs are retained under `stopped-four-block/`.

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
collections are retained and reported. Result-hash differences between
the two arms are reported per parameter and each is explained; they do not change the
timing verdict. Every regression is attributed before Phase 6 is claimed.
