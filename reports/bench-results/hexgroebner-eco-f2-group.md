# HexGroebner eco: grouped known-pivot reduction of packed F2 frames

Base `314ef1b4d` (driver binary sha256 `3251a216bc28…`) against this change
on the same base (binary sha256 `0be88b7334ae…`). Raw samples, metadata, the
msolve timings for the generated eco12 and eco13 inputs and those inputs are in
[`raw/hexgroebner-eco-f2-group.tar.xz`](raw/hexgroebner-eco-f2-group.tar.xz)
(sha256 `f5193ab133b7a6359e295330ae01a8c6fdb75a68110b3ebaa81a34f9b0481746`).

## Diagnosis

msolve's GF(2) linear algebra (`reduce_dense_rows_by_known_pivots_gf2` in
neogb's `la_gf2.c`) stores up to 512 rows bit-sliced, so one vector XOR per
pivot column applies the pivot to every row that needs it. #11227 brought this
layout to sparse F2 frames (above 131072 columns), but packed F2 frames, which
hold every eco and cyclic matrix over GF(2) in the corpus, still reduced each
target by the known pivots one at a time. On eco12 and eco13 over GF(2) that
per-target known-pivot pass was most of the elimination time.

## Change

Packed F2 frames now take the same grouped path as sparse F2 frames
(`matrix_group.h`): one bit-sliced GF(2) implementation for both. The calling
thread moves each job remainder into the packed bit accumulator and finishes it
with the packed scan, gather and installation. A packed frame groups only when
its physical bound holds without the known-pivot projection's table savings,
and then skips the projection. Each target is charged exactly what the
sequential frame charges it, so rows, sugars, counters and declines are those
of `Elimination.attemptPortable`. Helper budgets across a packed attempt and
its sparse retry share the first attempt's allowance.

## Results

`scripts/bench/groebner_ab.py`, adjacent AB/BA pairs on one automatically
leased CPU, `--variables 1000000 --batch-size 1024 --scheduling degree` on both
arms, every completed sample kept. Two sessions ran concurrently on different
CPUs:

- `abK`: base run with `--binary-pivots true` (the default that #11169 has since
  made standard) against the change, isolating the kernel. Bases and all
  statistics are equal in every pair.
- `abL`: the base as built (`binaryPivots` off by default at `314ef1b4d`)
  against the change, both with default flags. Bases are equal in every pair;
  the work counters differ because the F2 route differs.

Columns give medians; ratios are geometric means of the paired ratios, with the
pair count in parentheses. msolve times are the default msolve arm of the
cactus frame at `4c5777c05` (a different session), except eco12 and eco13,
which are not in the corpus: these were generated with `scripts/eco.py` and
msolve 037477e3 was run three times on a leased CPU. Load is the 1-minute load
average on 192 CPUs during `abK`.

| input | base (s) | base, binary pivots (s) | new (s) | new/base | new/base+flag | new/msolve | load |
|---|---:|---:|---:|---:|---:|---:|---|
| eco11-2 | 0.095 | 0.077 | 0.070 | 0.719 (4) | 0.913 (6) | 0.68 | 78–78 |
| eco12-2 | 2.15 | 1.19 | 0.734 | 0.344 (4) | 0.627 (6) | 2.97 | 78–80 |
| eco13-2 | 2.18 | 1.23 | 0.750 | 0.342 (4) | 0.612 (6) | 3.10 | 76–79 |
| eco14-2 | 167.52 | 16.80 | 14.91 | 0.090 (4) | 0.885 (6) | 3.86 | 64–79 |
| eco15-2 | 174.52 | 16.92 | 15.23 | 0.091 (4) | 0.903 (6) | 4.06 | 49–72 |
| cyclic9-2 | 72.54 | 16.99 | 15.25 | 0.215 (4) | 0.891 (6) | 3.05 | 56–95 |
| kat14-2 | 0.71 ms | 0.63 ms | 0.64 ms | 0.965 (4) | 1.007 (6) | — | 80–80 |
| noon7-2 | 0.20 ms | 0.15 ms | 0.15 ms | 0.957 (4) | 0.988 (6) | — | 80–80 |
| reimer8-2 | 0.09 ms | 0.06 ms | 0.06 ms | 0.950 (4) | 1.032 (6) | — | 80–80 |
| minrank_d_2_p_2_q_7_r_2-2 | 0.145 | 0.066 | 0.064 | 0.449 (4) | 0.972 (6) | 1.22 | 80–80 |
| KLYZ13-2 | 0.09 ms | 0.08 ms | 0.08 ms | 0.918 (4) | 1.015 (6) | — | 80–80 |
| dense-quadratic10-2 | 1.27 | 0.378 | 0.341 | 0.276 (4) | 0.904 (6) | 1.68 | 75–80 |
| triangular10-2 | 2.32 ms | 2.24 ms | 2.24 ms | 0.983 (4) | 0.998 (6) | — | 75–75 |
| positive-dimensional10-2 | 0.62 ms | 0.59 ms | 0.59 ms | 0.972 (4) | 1.000 (6) | — | 75–75 |
| eco11-15 | — | 0.381 | 0.374 | — | 0.978 (6) | 2.00 | 73–75 |
| eco11-31 | — | 0.444 | 0.454 | — | 0.999 (6) | 1.97 | 73–118 |
| eco13-15 | — | 8.36 | 8.08 | — | 0.966 (6) | 1.73 | 57–118 |
| eco13-31 | — | 11.23 | 11.15 | — | 0.970 (6) | 1.52 | 44–80 |
| eco14-15 | — | 59.08 | 58.57 | — | 0.995 (6) | 1.58 | 70–98 |

Kernel effect over GF(2), against the base with binary pivots: eco12 and eco13
−38%, eco14, eco15 and cyclic9 −10 to −12%, dense-quadratic10 −10%. The
other families' GF(2) inputs are their largest over GF(2) in the corpus; most
finish in under a millisecond and are unchanged within the noise of such short
runs. The prime fields, whose frames this change does not alter, are within
0.97–1.00.

## What still loses

- **GF(2) eco and cyclic are 3–4× msolve**, and elimination is no longer the
  main cost: on eco14 over GF(2) symbolic preprocessing (`products_hits`,
  `trie_lookup`) dominates.
- **Prime-field eco is 1.5–2× msolve.** The extra matrix entries come from the
  1024-pair batch cap; uncapped frames above 4096 targets fall outside the
  native frame today.
