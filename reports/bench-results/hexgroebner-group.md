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
sequential frame's. `Limits.delayedReduction` now defaults to `true`, so the
deterministic driver uses this route without flags.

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

## Remaining elimination work

The second phase (target pivots applied to a remainder) still uses the UInt64
delayed accumulator with gathered pivot entries. The bounded `MatrixState`
continuation, used for frames the delayed frame declines and for
`delayedReduction := false`, is unchanged. Issue #10987 remains open.
