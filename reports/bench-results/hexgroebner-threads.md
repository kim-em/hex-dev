# Multithreaded delayed and sparse F2 elimination

`Limits.threads` (default 1) parallelizes untraced delayed prime-field and
sparse F2 matrix frames inside the existing bounded native call
`lean_hex_groebner_eliminate_matrix`. With one thread, or with fewer than eight
targets, the frame runs the unchanged sequential code, so existing measurements
are unaffected.

## Design

Helper pthreads reduce each target independently by the known reducer pivots
alone, each into its own private UInt64 accumulator. The calling thread then
takes the targets in input order and finishes each one with the ordinary scan,
which can now apply only pivots installed by earlier targets. The ordinary
gather and installation follow. This is msolve's split (independent reduction
of the non-pivot rows, then elimination among the new rows), except that the
second phase stays sequential, so results are deterministic.

The output is identical, not merely of equal row space. Pivots have distinct
leading columns and are monic, so a row reduced to zero at every pivot column
is unique. Target pivots are zero at every known pivot column. Finishing the
partially reduced row with the earlier target pivots therefore yields the same
remainder, leading column, applied pivot set, reductions and sugar. The
sequential scan charges `last+1-first` however its 64-column blocks fall, plus
each applied pivot's size. The calling thread charges both totals for a target
before that target's gather and installation, so every installation, every
optional dense preparation and every later target sees the sequential counters.
Each charge is a monotone increment against a fixed cap. A parallel failure
restores the counters from before the current target, joins the helpers and
redoes that target sequentially. Declines and their counters therefore match the
sequential frame too, and the Lean body (`attemptPortable`) ignores the thread
count. With `T = min(threads, targets)`, the private payload is
`(8*T+4+12*min(4*T,targets))*columns` bytes. It is reserved against
the packed-byte allowance on top of the frame's existing scratch, and a frame
it does not fit runs sequentially.

**Native, not Lean `Task`s.** The parallel work is the inner loop of one bounded
native frame. That frame owns private accumulators, borrowed pivot descriptors
and a packed slot table, and its per-target work takes microseconds. A
Lean-level split would need one extern call per target chunk, and each call
would rebuild the descriptors and copy remainders through Lean objects. The
pthread version keeps the existing bound and ownership. Helpers read borrowed
immutable rows and a private copy of the known slots. They write only their own
accumulators, which the calling thread allocates, and malloc'd remainder slots.
They never allocate or reference-count Lean objects. Publication uses
release/acquire atomics. Helpers stay at most `4*threads` targets ahead, and
each helper reduction runs under a lease from the work allowance remaining when
the helpers start. A reduction that outgrows its lease restarts that target
sequentially, so unreported speculative work never exceeds that allowance, even
when the frame declines. Charged work, admission bounds and the `2^34` cap are
unchanged, and cancellation is still observed between calls. Windows and
`HEX_GROEBNER_NO_THREADS` builds keep the sequential route. No Lean `Task`
prototype was measured; this choice follows from the frame's structure.

The following stay sequential:

- packed F2 frames (bit-matrix pivots and XOR tables);
- ordinary small frames and continuation phases;
- traced and certificate routes;
- symbolic preprocessing and row formation (see the Amdahl section below).

## Verification

- `conformance/HexGroebner/ParallelConformance.lean` runs through
  `scripts/ci/check_groebner_matrix.py` in every native variant. It covers
  delayed frames at all fixture coefficient widths and sparse F2 frames above
  the packed dimension, in joint and independent modes, at 0, 1, 2, 3, 4, 8, 16
  and 255 threads. Each result is compared against `attemptPortable` and the
  sequential frame, including tight work, entry and packed-byte allowances. It
  also checks that complete F4 candidates and statistics for cyclic-6 over 65521
  and 2³¹−1 match at 2, 4, 7 and 300 threads.
- `HexGroebner/ffi/matrix_parallel_selftest.c` runs through
  `scripts/ci/check_groebner_rows.sh`: scalar and native builds always,
  ASan/UBSan with `HEX_GROEBNER_SANITIZE=1`, and ThreadSanitizer with
  `HEX_GROEBNER_TSAN=1`. It makes 1672 exact comparisons, which include 729
  parallel starts and 153 forced sequential restarts. It passed under Clang 15
  TSan (`halt_on_error=1`), Clang 15 ASan/UBSan, and GCC 11 scalar and AVX2-only
  builds.
- In every sample below, all thread counts give identical complete reduced
  bases and identical Hex statistics, and the Hex bases equal msolve's.

## Measurements

| Item | Setting |
|---|---|
| Host | AMD EPYC 9R14, 192 logical CPUs, shared and busy; one-minute load average recorded before and after every sample |
| CPU pinning | Each case leased 16 CPUs through `scripts/bench/cpu_lease.py`; an N-thread arm is pinned to the first N of them |
| Hex | `hexgroebner_compute --threads N` (SHA-256 `b589dfca5fc10b34fae806ee53cf8790abbee7092d3c9c3b5b35131be1c824f0`), built from source commit `318d7d081` with Lean `v4.35.0-rc3` and Clang 15.0.7 native code |
| Hex options | Corpus protocol: 2⁵⁰ allowances, batch 1024, delayed reduction and binary pivots |
| msolve | 0.11.0 at `037477e3`, GCC `-O3 -march=native` with OpenMP, run as `-g 2 -t N -l 2` |
| Schedule | Two trial-major trials, the second in reversed arm order; three cases ran concurrently on disjoint leases |
| Reported value | Whole-process wall clock, including parsing and output; each cell is the geometric mean of both trials |

Fields are 2³¹−1 (`-31`) and 32003 (`-15`). Cyclic-9/10, Katsura-14/15 and
Eco-14/15 do not finish within 300 s single-threaded, so they are not included.
Every completed sample is retained:

- [samples](hexgroebner-threads-samples.jsonl), SHA-256
  `2f05f5c0db668fd4580d5323789a51f867e080ca3296cc08c9cdef57330b8d15`
- [summary](hexgroebner-threads-summary.json)

The tables are produced by `scripts/bench/groebner_threads_report.py`.

Hex speedup over its own one-thread time:

| Case | Hex 1-thread s | 1 thr | 2 thr | 4 thr | 8 thr | 16 thr |
|---|---:|---:|---:|---:|---:|---:|
| KLYZ12-31 | 96.222 | 1.00 | 1.66 | 2.44 | 3.03 | 3.36 |
| KLYZ13-31 | 64.888 | 1.00 | 1.65 | 2.44 | 3.02 | 3.39 |
| reimer8-31 | 47.772 | 1.00 | 1.33 | 1.58 | 1.77 | 1.93 |
| eco11-31 | 1.052 | 1.00 | 1.20 | 1.48 | 1.58 | 1.66 |
| eco11-15 | 1.065 | 1.00 | 0.74 | 1.37 | 0.55 | 1.72 |
| dense-quadratic10-31 | 2.116 | 1.00 | 1.46 | 1.94 | 2.31 | 2.51 |
| dense-quadratic10-15 | 2.350 | 1.00 | 1.48 | 2.06 | 2.56 | 2.68 |
| reimer7-31 | 1.321 | 1.00 | 1.22 | 1.36 | 1.36 | 1.35 |
| reimer7-15 | 1.432 | 1.00 | 1.23 | 1.45 | 1.54 | 1.36 |
| KLYZ22-31 | 2.406 | 1.00 | 1.35 | 1.61 | 1.68 | 1.58 |
| KLYZ22-15 | 2.485 | 1.00 | 1.35 | 1.61 | 1.73 | 1.58 |
| noon7-31 | 0.424 | 1.00 | 1.03 | 0.75 | 0.92 | 0.98 |

msolve speedup over its own one-thread time:

| Case | msolve 1-thread s | 1 thr | 2 thr | 4 thr | 8 thr | 16 thr |
|---|---:|---:|---:|---:|---:|---:|
| KLYZ12-31 | 31.904 | 1.00 | 1.97 | 3.34 | 6.17 | 4.46 |
| KLYZ13-31 | 18.667 | 1.00 | 1.79 | 3.24 | 5.04 | 3.75 |
| reimer8-31 | 12.764 | 1.00 | 1.67 | 2.59 | 3.45 | 2.94 |
| eco11-31 | 0.290 | 1.00 | 1.17 | 1.25 | 1.25 | 1.41 |
| eco11-15 | 0.245 | 1.00 | 1.13 | 1.34 | 1.44 | 0.92 |
| dense-quadratic10-31 | 0.236 | 1.00 | 1.04 | 1.32 | 1.38 | 0.83 |
| dense-quadratic10-15 | 0.209 | 1.00 | 0.60 | 1.32 | 1.10 | 1.15 |
| reimer7-31 | 1.024 | 1.00 | 1.23 | 1.71 | 1.52 | 2.65 |
| reimer7-15 | 0.560 | 1.00 | 1.42 | 1.51 | 2.03 | 1.97 |
| KLYZ22-31 | 0.687 | 1.00 | 2.01 | 1.62 | 1.54 | 2.13 |
| KLYZ22-15 | 0.494 | 1.00 | 1.50 | 1.57 | 2.01 | 1.89 |
| noon7-31 | 0.078 | 1.00 | 0.95 | 0.81 | 0.93 | 0.61 |

Hex/msolve process-time ratio at equal thread counts (above one is a Hex loss):

| Case | 1 thr | 2 thr | 4 thr | 8 thr | 16 thr |
|---|---:|---:|---:|---:|---:|
| KLYZ12-31 | 3.02 | 3.57 | 4.13 | 6.15 | 4.01 |
| KLYZ13-31 | 3.48 | 3.77 | 4.63 | 5.81 | 3.85 |
| reimer8-31 | 3.74 | 4.68 | 6.13 | 7.27 | 5.72 |
| eco11-31 | 3.63 | 3.54 | 3.07 | 2.86 | 3.07 |
| eco11-15 | 4.34 | 6.67 | 4.24 | 11.45 | 2.32 |
| dense-quadratic10-31 | 8.98 | 6.41 | 6.13 | 5.37 | 2.96 |
| dense-quadratic10-15 | 11.27 | 4.60 | 7.21 | 4.84 | 4.84 |
| reimer7-31 | 1.29 | 1.30 | 1.62 | 1.44 | 2.53 |
| reimer7-15 | 2.56 | 2.97 | 2.67 | 3.37 | 3.71 |
| KLYZ22-31 | 3.50 | 5.23 | 3.52 | 3.22 | 4.73 |
| KLYZ22-15 | 5.03 | 5.59 | 4.92 | 5.83 | 6.02 |
| noon7-31 | 5.44 | 5.03 | 5.91 | 5.52 | 3.36 |

The campaign has 240 samples and no failures or timeouts. The one-minute load
average ranged from 28.2 to 230.2. Small cases, under about 2 s, are noisy on
this host. Single observations such as eco11-15 at 8 threads are retained as
observed.

### Elimination alone, and the Amdahl limit

A diagnostic build of the same algorithm, instrumented only with clock reads
around the matrix frame, timed KLYZ13-31 once per thread count, pinned to 16
leased CPUs:

| Threads | 1 | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|
| Matrix frames, s | 48.97 | 24.85 | 13.02 | 7.77 | 6.08 |
| Frame speedup | 1.00 | 1.97 | 3.76 | 6.30 | 8.05 |

Inside the frame, two parts remain sequential: known-reducer installation
(0.42 s) and the in-order completion phase on the calling thread (about 3.6 s
here). The larger limit lies outside elimination. Symbolic preprocessing,
reducer multiplication, monomial interning and row translation are all
single-threaded. They take about 15 s of KLYZ13-31's 64 s and about 21 s of
reimer8-31's 48 s, so the whole-process speedup levels off near 3.4× and 1.9×
respectively. msolve also parallelizes its symbolic preprocessing. Parallel
symbolic preprocessing and a deterministic parallel second elimination phase
are the next steps toward equal-thread parity.

## Comparison with msolve

At equal thread counts, Hex is slower than msolve on every measured input. On
the large cases the Hex/msolve process ratio is 3.0–3.7× single-threaded and
3.9–5.7× at 16 threads. Parallel elimination roughly halves Hex's wall time on
the large KLYZ systems at 4 threads. msolve scales further on them, up to 6.2×
at 8 threads, because its symbolic phase is also parallel.

This report establishes deterministic thread scaling only, not leadership. It
excludes certificate generation, independent certification and kernel
checking. Issue #10987 remains open.
