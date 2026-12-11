# Resumable delayed prime-field frames

Delayed prime-field elimination frames (`HexGroebner/EliminationFrame.lean`)
run as a sequence of bounded native calls:

- `Frame.start` admits the matrix. It reads only row sizes and reducer heads.
- Each `Frame.resume` continues from the saved cursors. It validates rows,
  pausing after any row once the call's charged work reaches the slice. It
  then charges the workspace and eliminates rows, pausing at a boundary.
  - Reducer phase: every row is a boundary.
  - Target phase: boundaries come every sixteen targets (the grouped job size)
    in frames with at least 32 nonempty targets, and every row otherwise.
  - At a boundary the call pauses once the work charged since it began, plus
    the work since the previous boundary, reaches the slice.

The slice is 2^27 work units for frames with at least 32 nonempty targets and
2^25 for the others.

The saved validation count, slot map, pivots, remainders, rank and counters
are the complete state. Each call rebuilds its private accumulator and pivot
descriptors from them. Grouped and multithreaded target reduction start at the
first target of each call, with every pivot installed before it treated as a
known pivot. Bases, statistics and every counter equal those of the
uninterrupted frame.

## Procedure

Arms (single-threaded, complete reduced output, limits `--work 1e12
--packed-bytes 2^36 --monomials 1e8 --pairs 1e8 --matrix-entries 1e10
--matrix-rows 1e9`):

- `base`: #11087 head `c0ee45b64`, whole-frame delayed calls.
- `new`: this branch.

Binary checksums are in the latency capsule (`binaries.sha256`).

Overhead. `scripts/bench/groebner_group.py` ran kat12, KLYZ13 and reimer8, three
at a time. Each input ran on one CPU leased with `scripts/bench/cpu_lease.py`,
shared by both of its arms. Ten trials ran trial-major, alternating the arm
order (AB, BA, ...). Every sample is retained in
[`hexgroebner-resumable-samples.jsonl`](hexgroebner-resumable-samples.jsonl) with the
host load before and after it. None failed or timed out. Both arms produced the
same basis and the same statistics for every input
([`hexgroebner-resumable-summary.json`](hexgroebner-resumable-summary.json)).

An earlier campaign of the same shape ran against a revision that still
validated the whole frame in `Frame.start`. Its samples are retained under
`overhead-first/` in the latency capsule. Its ratios were 0.931 for kat12,
0.893 for KLYZ13 and 0.997 for reimer8.

Latency. Local, uncommitted instrumentation (`lat_tail.c`) wraps the native
entry points: `lean_hex_groebner_eliminate_matrix`, and on this branch
`frame_start` and `frame_resume`. When `HEX_FRAME_LOG` is set it logs the
monotonic nanoseconds and the shape of every call. Each run used one leased
CPU, with both arms of all eight inputs running concurrently. The capsule
[`hexgroebner-resumable-latency.tar.gz`](hexgroebner-resumable-latency.tar.gz) holds
the patch, the drivers and every log of the tuning sequence:

| run | pause rule | slices (batched, other) | arms | notes |
|---|---|---|---|---|
| `q0` | fixed | 2^28, 2^26 | both | |
| `q1` | predictive | 2^28, 2^26 | both | |
| `q2` | predictive | 2^27, 2^25 | new | test-only `HEX_FRAME_SHIFT` |
| `q3` | predictive | 2^27, 2^25 | both | validation still inside `Frame.start` |
| `q4` | predictive | 2^27, 2^25 | both | committed configuration |
| `q5` | predictive | 2^26, 2^24 | new | test-only `HEX_FRAME_SHIFT` |

The tables report `q4`.

Host: AMD EPYC 9R14, 192 CPUs, shared. The load average was 5 to 11 during the
reported overhead campaign and about 35 to 55 during the latency runs.

## Overhead

Whole-process wall time in seconds over ten trials. The ratio is the median of
the per-trial `new/base` ratios.

| input | base median | new median | new/base | range |
|---|---:|---:|---:|---|
| kat12-31 | 9.47 | 8.86 | 0.938 | 0.916-0.958 |
| KLYZ13-31 | 20.46 | 18.03 | 0.880 | 0.802-0.949 |
| reimer8-31 | 24.82 | 25.03 | 1.003 | 0.972-1.013 |

The resumable route stays within 0.3% on reimer8 and is faster on kat12 and
KLYZ13. This is consistent with the grouped kernel applying more pivots per
call:

- In a whole-frame call, the pivots installed by targets are applied only by the
  scalar delayed scan.
- A resumed call treats them as known pivots and applies them in the
  sixteen-lane blocked phase.

Counters are identical either way, because the charged work does not depend on
which kernel applies a pivot.

## Maximum native call latency

The largest single native elimination call per process, in milliseconds, and
the number of calls over 100 ms.

| input | base max | base >100 ms | new max | new >100 ms | new calls (start/resume/whole) |
|---|---:|---:|---:|---:|---|
| kat12-31 | 1139.0 | 11 | 65.7 | 0 | 17/252/15 |
| KLYZ13-31 | 1937.3 | 21 | 90.9 | 0 | 62/442/70 |
| KLYZ12-31 | 3444.8 | 21 | 79.2 | 0 | 53/472/59 |
| reimer8-31 | 1703.1 | 10 | 165.7 | 17 | 22/155/57 |
| kat11-31 | 230.7 | 3 | 63.2 | 0 | 11/30/14 |
| dense-quadratic10-31 | 141.7 | 3 | 36.3 | 0 | 10/24/11 |
| eco11-31 | 64.8 | 0 | 49.9 | 0 | 15/16/23 |
| cyclic7-31 | 6.0 | 0 | 5.9 | 0 | 21/21/30 |

`Frame.start` calls now take at most 5.6 ms. In `q3`, where `Frame.start` still
validated every row, they reached 142 ms on reimer8.

The 17 reimer8 calls over 100 ms fall into three groups:

- Eleven cover exactly one sixteen-target grouped job, or a frame's final
  partial job.
- Two cover a single target row of the 109324-column frame with 15 targets.
- Four are a frame's first call. Each validates and installs every reducer,
  then crosses into the target phase and runs one or two grouped jobs; the
  last segment before the first target predicts nothing about a job's cost.
  This group includes the single-target frame with 110777 columns.

A segment of this kind costs 330 to 540 million work units for a job and about
70 million for a row. Calls cannot be shorter without pausing inside a row or
inside a grouped job. Halving the slices again (`q5`) leaves the reimer8
maximum unchanged.

Native time summed over all calls is unchanged or lower. For example, KLYZ13
takes 12.7 s with `base` and 10.5 s with `new`, and reimer8 takes 8.5 s and
8.7 s.
