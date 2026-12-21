# `ℚ(ε)` base: generic `RationalFn` field against the `RationalFn Rat` operations

**Claim.** Building the `ℚ(ε)` base of the five-stage tower and the T1/T2
nested-radical towers with `Context.infinitesimalRat` makes their field
operations use the `RationalFn Rat` instance, whose gcd is the modular
`ℤ[x]` gcd (#11687). Every completed run returns the same result in both
arms. The prefix and every nested point are faster in the `RationalFn Rat`
arm. The full five-stage tower is still killed at 900 s in both arms, after
`r₁` isolation and before any `r₂` marker.

**Arms.**
- *Before* is main at `15b9e6f76e`. Its base is `Context.infinitesimal`
  over `BaseContext.rational`, which fixes the generic `RationalFn` field
  instance in the context's type.
- *After* is `a94f6c16a9`. It adds `HexRealClosure/RatBase.lean`, where
  `Context.infinitesimalRat` is the same context typed with
  `RationalFn.instFieldRat` and `Element.infinitesimalRat` is its generator
  `ε`. `bench/HexRealClosure/TowerMeasurements.lean` and
  `bench/HexRealClosure/NestedNormalization.lean` use them.
- `RationalFn.instFieldRat_eq` states that the two instances are equal, so
  the arms compute the same values. They differ only in which compiled
  operations run.

Frozen executables `hexrealclosure_tower` and
`hexrealclosure_nested_normalization` were copied out of each build. Their
SHA-256 digests are in [capture/manifest.json](capture/manifest.json).

**Protocol.** `scripts/bench/real_closure_rat_base.py` (its docstring fixes
the schedule) ran from 00:24 to 01:54 UTC on 2026-12-21. It used one
automatically leased CPU (63) under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`:

```sh
python3 scripts/bench/real_closure_rat_base.py --before <Before dir> --after <After dir> \
  --before-commit 15b9e6f76e0962de09cd51722d76219ee1224a90 \
  --after-commit a94f6c16a92219677456e5188d59f453f36e6eea --cap 900 --output capture
```

1. *Prefix.* Six trial-major trials over the fixed registrations `clean1`,
   `eager1`, `clean2` and `eager2` (tower stages through `r₀` or `r₁`).
   Each registration ran Before and After adjacently, AB in even trials and
   BA in odd ones, each as one lean-bench `run --repeats 1` invocation with a
   0.5 s floor, which runs a warmup child and then one measured child; the
   export holds the measured child. (The runner's docstring mentions only
   the measured child.)
2. *Nested points.* Each point ran per storage arm as an AB pair, then a BA
   pair, each run a fresh `tower <family> <d> <m> <workload> <arm> plain
   nocert` process with a 900 s cap. The timer is the executable's `run_ns`:
   the workload plus encoding and hashing its raw result.
3. *Full tower.* `functional <arm> 5` once per base and storage arm, with a
   900 s cap. The order was Before, After for clean, and After, Before for
   eager.

The manifest records each command's exit status, wall time and load average.
All 48 prefix runs and all 40 nested runs completed; none was censored and
none was rerun. Each lean-bench export's `git_commit` and `git_dirty`
describe the runner's working tree, which held the uncommitted runner; the
manifest names the commit and digest of each executable.

The manifest's `peak_rss_kib` is `ru_maxrss` from `wait4`, and it is
158,372 KiB for every run. The capture does not establish where that common
value comes from, so it supports no memory comparison. The prefix runs'
lean-bench exports separately report fixed-child peaks of 75,180–76,364 KiB.

Four properties of the runner bound what the manifest shows; none affects
this capture:
- It polls `wait4`, then checks the cap, then sleeps 50 ms. A process whose
  exit `wait4` observes before the cap check is recorded as completed, even
  if it exited after the cap. Conversely, a process that exits between the
  `wait4` poll and the kill is recorded as censored with its own exit status.
  If that status is 0, a censored prefix run still supplies a per-call time
  when its export has one fixed point with status `ok` and a matching
  expected hash (`prefix_ms`), and a censored nested run still supplies a
  record when its last standard-output line parses. Either then enters its arm's median and, when the other arm of its pair
  also has data, a paired ratio; a nested record also enters the agreement
  check. A censored run in a nested point's first pair also skips that
  point's second pair for its storage arm. No completed run here took longer
  than 385 s, and every censored run has exit status −9 and no record.
- It appends a command's manifest entry after parsing its export or
  standard output, so an exit-zero command whose output failed to parse
  would have no entry. All 92 commands here have entries.
- `results_agree` is true when the runs of a point that supplied a record,
  completed or censored, show at most one distinct result, including when
  only one arm or no arm supplied one. Every summarized point here has two
  completed runs in each arm and no censored run.
- A full-tower run can be killed after a stage's isolation finishes but
  before its `STAGE` line is printed (`bench/HexRealClosure/TowerMeasurements.lean:143`
  onwards), so a missing marker does not show that the stage's isolation
  was unfinished. Here every censored tower run logged its `r₀` and `r₁`
  markers.

The runner's docstring overstates two of these: it says a censored run's
`STAGE` markers list each stage whose isolation finished, and that every
completed or censored command is retained, although a parse error drops the
command's manifest entry. The capture does not record the runner's digest.
The committed runner (blob 6ad0e5e4) matches the capture working tree's file,
which was last modified before the capture started.
The docstring will be corrected the next time the runner changes for a new
capture.

**Five-stage prefix**, per-call milliseconds, medians of six:

| Registration | Before | After | After/Before, median (range) of six pairs |
| --- | --- | --- | --- |
| `clean1` | 331.6 | 170.0 | 0.513 (0.493–0.529) |
| `eager1` | 310.6 | 167.5 | 0.535 (0.486–0.593) |
| `clean2` | 1373.0 | 385.5 | 0.282 (0.265–0.288) |
| `eager2` | 1377.2 | 390.6 | 0.281 (0.276–0.298) |

Every run's `expected_hash_check` is `match`, with the same pinned hash in
both arms.

**Nested points**, `run_ns` in milliseconds, medians of the two runs per
arm, and the two paired After/Before ratios. Both arms printed the same
normal-form hash and sign at every point:

| Point | Storage | Before | After | Paired ratios |
| --- | --- | --- | --- | --- |
| T1 inversion, `d = 2, m = 16` | clean | 2312.4 | 103.7 | 0.044, 0.046 |
| | eager | 633.5 | 16.9 | 0.026, 0.027 |
| T1 inversion, `d = 3, m = 4` | clean | 9094.9 | 351.3 | 0.039, 0.038 |
| | eager | 110.8 | 37.5 | 0.329, 0.349 |
| T1 main, `d = 5, m = 16` | clean | 92,897.1 | 69,676.7 | 0.721, 0.781 |
| | eager | 1082.6 | 817.0 | 0.772, 0.738 |
| T2 main, `d = 4, m = 16` | clean | 239,042.1 | 26,630.1 | 0.109, 0.113 |
| | eager | 3791.4 | 544.2 | 0.147, 0.140 |
| T2 inversion, `d = 2, m = 16` | clean | 58,662.0 | 164.3 | 0.0028, 0.0029 |
| | eager | 14,008.1 | 37.6 | 0.0027, 0.0026 |

The `summary` field of the manifest holds these figures.

**Full tower.** All four runs were killed at the 900 s cap. Each logged
`STAGE` markers for `r₀` and `r₁` and none for `r₂`; the `r₁` marker
precedes that stage's equation check:

| Arm | `r₀` isolation | `r₁` isolation |
| --- | --- | --- |
| Before, clean | 32.3 ms | 1161.7 ms |
| Before, eager | 36.1 ms | 1299.4 ms |
| After, clean | 22.0 ms | 233.0 ms |
| After, eager | 21.7 ms | 214.3 ms |

The `r₂` disposition is in the
[Phase 4 report](../../real-closure-phase4.md#known-limits).

**Scope.** This capture times the base change; it records no operation
counters and does not attribute the nested ratios to particular operations.
Stage `r₂` was sampled in the After clean arm in a separate run
([attribution](attribution/README.md)).
