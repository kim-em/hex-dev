# Grouped known-pivot reduction of delayed prime-field frames

Delayed prime-field frames with at least 32 nonempty targets reduce their
targets by the known reducers in jobs of sixteen consecutive targets
(`HexGroebner/ffi/matrix_group.h`), following msolve's
`reduce_dense_rows_by_known_pivots` (`src/neogb/la_ff_common.c`). A job keeps
its targets in one interleaved UInt32 accumulator; every known pivot whose
leading column is nonzero in some lane updates all sixteen lanes with one
AVX-512F (two AVX2, or scalar) Shoup multiply-subtract per pivot entry. The
calling thread then finishes each remainder against earlier target pivots with
the existing delayed scan. Bases, statistics and every counter equal the
sequential frame's. `Limits.delayedReduction` now defaults to `true`, gated by
the reducer-shape dispatch `Elimination.prefersDelayed` of #11076 (re-derived
below), so the deterministic driver uses this route without flags. The
whole-process arms below were measured before the gate was added; on these
seven inputs the gate selects the delayed route for the same matrices that
dominate their time (per-input matrix-time ratios with and without the gate agree
to three decimals).

## Procedure

`scripts/bench/groebner_group.py` ran the seven inputs, three at a time, each
on one CPU leased with `scripts/bench/cpu_lease.py` and shared by all of that
input's arms. Two trials are trial-major, with arm order forward then
reversed. Every sample is retained in
[`hexgroebner-group-samples.jsonl`](hexgroebner-group-samples.jsonl) with the
host load before and after it; none failed or timed out. All five arms
produced the same reduced basis for every input, and the three Hex arms the
same statistics ([`hexgroebner-group-summary.json`](hexgroebner-group-summary.json)).

Host: AMD EPYC 9R14, 192 CPUs, shared, load average 55 to 135 during the runs.
Arms (all single-threaded, complete reduced output, resource limits 2^50):

- `base_default`: #11075 head `8a4f6a30b` (binary sha256 `01bcfc5c854f5a19…`), default flags.
- `base_delayed`: the same binary with `--delayed-reduction true`.
- `grouped`: this branch (binary sha256 `d40e8d7df91cc6ac…`), default flags.
- `msolve_f4`: msolve `037477e36e26` (`-O3 -march=native`, AVX-512) with
  `--signature-f4 0 -g 2 -t 1 -l 2`.
- `msolve_default`: the same msolve with `-g 2 -t 1`.

## Whole-process wall time

Geometric means of the two trials (s):

| Case | base_default | base_delayed | grouped | msolve_f4 | msolve_default |
|---|---:|---:|---:|---:|---:|
| cyclic7-31 | 0.316 | 0.316 | 0.266 | 0.065 | 0.115 |
| eco11-31 | 1.318 | 1.067 | 0.667 | 0.265 | 0.266 |
| dense-quadratic10-31 | 3.371 | 2.098 | 1.218 | 1.419 | 0.189 |
| kat11-31 | 5.873 | 4.148 | 1.819 | 0.766 | 0.215 |
| kat12-31 | 60.880 | 39.300 | 11.574 | 5.062 | 1.117 |
| KLYZ13-31 | 94.206 | 67.707 | 26.781 | 19.415 | 19.752 |
| reimer8-31 | 66.302 | 53.210 | 30.721 | 13.137 | 13.175 |

Per-trial samples (s):

- cyclic7-31: base_default 0.316, 0.316; base_delayed 0.316, 0.316; grouped 0.265, 0.266; msolve_f4 0.065, 0.065; msolve_default 0.115, 0.115
- eco11-31: base_default 1.317, 1.318; base_delayed 1.067, 1.068; grouped 0.666, 0.667; msolve_f4 0.265, 0.265; msolve_default 0.265, 0.266
- dense-quadratic10-31: base_default 3.371, 3.372; base_delayed 2.077, 2.120; grouped 1.217, 1.219; msolve_f4 3.560, 0.566; msolve_default 0.215, 0.165
- kat11-31: base_default 5.971, 5.777; base_delayed 4.122, 4.175; grouped 1.818, 1.821; msolve_f4 0.766, 0.766; msolve_default 0.215, 0.215
- kat12-31: base_default 61.523, 60.244; base_delayed 39.946, 38.666; grouped 11.736, 11.413; msolve_f4 5.050, 5.074; msolve_default 1.117, 1.117
- KLYZ13-31: base_default 95.973, 92.473; base_delayed 67.071, 68.349; grouped 26.625, 26.938; msolve_f4 20.092, 18.761; msolve_default 18.867, 20.678
- reimer8-31: base_default 67.098, 65.515; base_delayed 54.404, 52.041; grouped 30.508, 30.936; msolve_f4 13.034, 13.241; msolve_default 13.099, 13.251

Geometric mean over the seven inputs: `base_default`/`msolve_f4` 5.37,
`grouped`/`msolve_f4` 2.05; `base_default`/`msolve_default` 9.80,
`grouped`/`msolve_default` 3.75. The dense-quadratic10 `msolve_f4` pair
(3.560 s, 0.566 s) is retained as observed.

## Elimination cost per update

One further `perf record -e cycles:u` run per Hex arm and input, on a leased
CPU, attributes self samples to elimination: the native symbols of
`matrix_eliminate.o`, `matrix_state.o`, `matrix_scan.o` and `row_update.o`
plus Lean `MatrixState`/`Elimination` symbols. The elimination time is that
share of the arm's mean wall time, divided by the number of exact row updates
(identical for every arm). The `base_default` and msolve columns are the
measurements recorded for issue #10987 before this change (call-graph phase
attribution of the same inputs and the same msolve build, default Hex flags),
so they are context rather than adjacent samples.

| Case | updates | base_default | base_delayed | grouped | msolve_f4 |
|---|---:|---:|---:|---:|---:|
| cyclic7-31 | 7.31e7 | 1.56 | 1.66 | 0.90 | 0.34 |
| eco11-31 | 3.94e8 | 2.03 | 1.70 | 0.68 | 0.29 |
| dense-quadratic10-31 | 2.59e9 | 1.05 | 0.62 | 0.27 | 0.18 |
| kat11-31 | 2.79e9 | 1.78 | 1.21 | 0.37 | 0.19 |
| kat12-31 | 2.54e10 | 2.18 | 1.37 | 0.28 | 0.17 |
| KLYZ13-31 | 4.84e10 | 1.62 | 1.16 | 0.31 | 0.24 |
| reimer8-31 | 2.07e10 | 2.08 | 1.62 | 0.54 | 0.34 |

(ns per update.) Elimination shares of the grouped arm: cyclic7 25%, eco11
40%, dense-quadratic10 57%, kat11 57%, kat12 62%, KLYZ13 57%, reimer8 36%. On
reimer8 the symbolic preprocessing (`products_hits`) is now the largest single
cost. On kat12 the remaining gap to default msolve is mostly msolve's
algorithmic choice (its default run is 4.5 times faster than its own plain
F4), not per-update cost.

## Delayed dispatch with grouping

`Elimination.prefersDelayed` (#11076) sends a candidate matrix to the delayed
route only when its known reducer rows have mean length at least 20 and the
reducer block has at least six entries per column. Grouping changes the delayed
route's cost, so the per-matrix crossover was re-measured with this change
applied: a local instrumented build (`instrumentation.diff` in the capsule)
ran every untraced candidate matrix of the fifteen development inputs of #11076
and five of the inputs above four times (delayed, immediate, immediate,
delayed), one process per input on its own leased CPU of the shared host. The
immediate arm is the ordinary route, including the bounded continuation for
matrices the ordinary frame does not admit. Ratios are total matrix time
against immediate reduction, per family (equal-weight geometric mean):

| Rule | KLYZ | cyclic | dense-quadratic | eco | kat | minrank | noon | reimer | geomean |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| always delayed | 0.169 | 0.325 | 0.227 | 0.237 | 0.220 | 0.965 | 1.445 | 0.356 | 0.366 |
| `prefersDelayed` (20, 6) | 0.169 | 0.325 | 0.227 | 0.237 | 0.226 | 0.908 | 1.000 | 0.358 | 0.348 |
| length ≥ 16, ≥ 6 per column | 0.169 | 0.325 | 0.227 | 0.237 | 0.223 | 0.908 | 1.064 | 0.358 | 0.350 |
| length ≥ 20, ≥ 4 per column | 0.169 | 0.325 | 0.227 | 0.237 | 0.224 | 0.908 | 1.042 | 0.357 | 0.350 |

Always-delayed still makes Noon 1.31–1.58 times slower per input: its
pair-batch matrices have mean reducer row length 8–17, and grouped delayed
reduction takes 1.3–2.4 times as long on each of them. Every other family
gains. Over the grid of length thresholds 0–20 and per-column thresholds 0–6,
`prefersDelayed` has the lowest geometric mean and the only worst family at
1.000, so this change keeps it unchanged as the default gate. The full grid is
`xover-analysis.txt` in the capsule.

## Native frame latency

A delayed frame is one uninterrupted native call. Cancellation is observed only
between calls, and a frame may charge up to `2^34` work units. The same
instrumented build logged each native call's wall time. One process per input
ran on its own leased CPU (1-minute load 64–106), two trials each:

| Case | Longest frame (ms) | Its work | Wall, `2^34` cap (s) | Longest call, `2^29` cap (ms) | Wall, `2^29` cap (s) | Ratio |
|---|---:|---:|---:|---:|---:|---:|
| eco11-31 | 62 | 1.6e8 | 0.65, 0.66 | 62 | 0.66, 0.65 | 1.00 |
| dense-quadratic10-31 | 147 | 6.7e8 | 1.18, 1.18 | 126 (declined) | 3.05, 3.10 | 2.61 |
| kat11-31 | 229 | 8.4e8 | 1.77, 1.76 | 171 | 4.33, 4.39 | 2.47 |
| kat12-31 | 1097, 1257 | 5.3e9 | 11.42, 12.32 | 230 | 60.50, 63.43 | 5.22 |
| KLYZ13-31 | 2026, 2006 | 6.2e9 | 27.22, 26.84 | 490 (declined) | 94.77, 95.69 | 3.52 |
| reimer8-31 | 1667, 1612 | 5.2e9 | 31.24, 31.71 | 859 (declined) | 70.13, 72.26 | 2.26 |

In the crossover run (twenty processes at once), the longest frames were
KLYZ12-31 3.8 s, KLYZ13-31 2.2 s, reimer8-31 1.6 s and kat12-31 1.3 s. These
frames charge about a third of the `2^34` cap, so a frame at the cap would run
for several seconds. Grouping shortens every frame relative to the ungrouped
delayed route, which had the same cap.

Lowering the delayed frame cap to `2^29` (a build-time constant, both arms
otherwise identical) does not fix this. Any frame above the cap declines and
reruns through the bounded immediate continuation, which made the large
inputs 2.3–5.2 times slower, losing more than grouping gains. A declined call
also still runs for up to 0.86 s, because it spends the charged prefix plus
the speculative grouped work leased from the same allowance before it
declines. Bounding a frame near 250 ms without that cost needs a resumable
delayed frame that returns to Lean between bounded slices of targets. This
change does not implement that.

## Remaining elimination work

The second phase (target pivots applied to a remainder) still uses the UInt64
delayed accumulator with gathered pivot entries. The bounded `MatrixState`
continuation, used for frames the delayed frame declines and for
`delayedReduction := false`, is unchanged. Issue #10987 remains open.

Raw records of the dispatch and latency measurements, with the instrumentation
patch, runner and analysis scripts, are in
[raw/group-dispatch-latency.tar.gz](raw/group-dispatch-latency.tar.gz).
