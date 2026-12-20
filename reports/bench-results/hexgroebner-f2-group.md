# Grouped bit-sliced reduction of sparse F2 frames

Sparse F2 frames with at least four nonempty targets reduce their targets by the
known reducers in jobs of up to 512 consecutive targets
(`HexGroebner/ffi/matrix_group.h`), following msolve's GF(2) linear algebra
(`src/neogb/la_gf2.c`). A job stores one bit per target in each column's cell of
one to eight UInt64 words; a known pivot whose head cell is nonzero applies to
every target of the job with one XOR of that cell into each tail cell. The
calling thread finishes each remainder on a bit vector over the frame's free
columns against the earlier target pivots, stored as bit vectors over the same
columns. Bases, statistics and every counter equal the sequential frame's.

Raw samples, the measurement scripts, the msolve logs and the profiles are in
[`raw/hexgroebner-f2-group.tar.xz`](raw/hexgroebner-f2-group.tar.xz)
(sha256 `6769fb3cf3c765b4063f336145fb4c756e7be0084097912a95a77fa6f7ee7cf5`).

## msolve and Hex on cyclic10 over GF(2)

msolve 0.11.0, `-v 2 -g 2 -t 1`, one CPU, one run: 120.9 s, of which symbolic
preprocessing 61.0 s, linear algebra 34.5 s and pair selection 16.1 s. It runs
61 rounds over 155402 selected pairs (4.76 million matrix rows, about
`4.4*10^9` entries), with 132325 zero reductions and 313177 reduced rows. It
selects every pair of the minimal degree in each round; its largest matrix is
438408 x 455503 at density 0.10%, and the degree-16 round selects 13668 pairs
into a 272632 x 354788 matrix. Densities in the large rounds are 0.1% to 1.7%.

Its GF(2) elimination reduces up to 512 rows at once by the known pivots, one
row bit per lane of an AVX-512 vector, then echelonizes the remaining
non-pivot part as dense bit vectors and interreduces it.

Hex (`--route f4 --binary-pivots true --batch-size 1024`) runs 177 rounds,
11.76 million matrix rows and `2.57*10^10` matrix entries, with 164460 targets
and 115947 zero rows, for the same 2271-element reduced basis. The batch of
1024 pairs splits each degree into several rounds, each of which rebuilds its
roughly 250000 reducers: 2.5 times msolve's rows and 5.9 times its entries.
Before this change, each sparse F2 frame applied every pivot to each target
separately, about `3*10^10` pivot entry visits per 1024-target frame and 35 to
51 s per frame.

With the grouped known-pivot reduction alone, before the dense finishing, a
frame-timing trace put all elimination frames of the cyclic10 run at 131 s
(28 s in the grouped jobs, 29 s in the sparse scans that finish the
remainders). A sampled profile of the full change (74271 samples of the
computing thread) attributes 42% to `products_hits`
(monomial product lookup) and 25% to `ReducerIndex.findPortable` (reducer
lookup during symbolic preprocessing); `matrix_eliminate_frame`,
`group_xor_pivot_avx512`, `sparse_scan` and the other frame kernels together
are below 6%.

## eco14 over GF(2)

msolve (same build and flags, one run): 3.73 s, with symbolic preprocessing
1.53 s and linear algebra 1.08 s. It uses 25 rounds, 31859 reduced pairs and
973754 matrix rows; its largest matrix is 159425 x 162215 at 0.069% density.
Hex runs 44 rounds and 1.75 million matrix rows. With
`--binary-pivots true` it takes 20.0 s after this change (100.3 s before).
A sampled profile of that run attributes 24% to `products_hits` and 7% to
`trie_lookup`; the elimination frames (projection, scans, grouped jobs,
installation) are about 17%. The remaining factor of about 5.4 over msolve
is symbolic preprocessing and the 1.8 times larger matrix volume from the
1024-pair batches, not elimination kernel speed.

The deterministic driver's default (`Limits.binaryPivots = false`) does not
use the F2 frames at all: over GF(2) it eliminates with the immediate
prime-field scan, unchanged here. eco14-2 then takes 148.3 s before and
145.9 s after (two trials each, same basis and statistics), against 20.0 s
with `--binary-pivots true` on the same build.

## Procedure

`ab.py` ran each input on one CPU leased with `scripts/bench/cpu_lease.py`,
trial-major, alternating `AB` and `BA` order. Every sample is retained with the
host load average before it. Arms, both single-threaded, every resource limit
`2^50`, `--route f4 --binary-pivots true --batch-size 1024`:

- `A`: the `groebner-signature-slice6` driver (sha256 `8fb5ca4e7833…`).
- `B`: this branch's driver (sha256 `0fd68de3b367…`).

The default-flag eco14 runs drop `--binary-pivots true`.

Host: AMD EPYC 9R14, 192 CPUs, shared, load average 35 to 173 during the runs.
Both arms produced the same reduced basis and the same statistics on every
input and every trial. Times are `basisNanos`.

## cyclic10 over GF(2)

Two trials each (s), `AB` then `BA`:

| Arm | Trial 0 | Trial 1 | Median |
|---|---:|---:|---:|
| A (before) | 2932.7 | 2713.0 | 2822.8 |
| B (after) | 1346.3 | 1355.4 | 1350.9 |

B/A is 0.479. Both arms return the same 2271-element basis with the same
statistics (11763447 matrix rows, work 2389293676805). A separate single run of
`A` on the same host gave 3081.6 s. msolve takes 120.9 s on this input, so the
remaining ratio is about 11. Most of it lies outside elimination (see above).

## The GF(2) corpus inputs

Inputs over 1 s, median of every trial (s):

| Case | Trials | A | B | B/A |
|---|---:|---:|---:|---:|
| cyclic9-2 | 4 | 31.017 | 20.671 | 0.666 |
| eco14-2 | 4 | 100.263 | 20.047 | 0.200 |
| eco15-2 | 4 | 105.743 | 20.347 | 0.192 |
| dense-quadratic12-2-heldout | 4 | 85.397 | 26.204 | 0.307 |

The other 37 GF(2) inputs take under 0.41 s and never start a grouped frame:
every one of their frames is a packed F2 frame, whose code is unchanged.
Median of ten trials (ms):

| Case | A | B | B/A |
|---|---:|---:|---:|
| cyclic7-2 | 83.8 | 84.5 | 1.008 |
| eco11-2 | 78.9 | 79.3 | 1.005 |
| minrank_d_2_p_2_q_6_r_2-2 | 12.2 | 12.2 | 1.001 |
| minrank_d_2_p_2_q_7_r_2-2 | 69.6 | 70.0 | 1.007 |
| dense-quadratic6-2 | 4.3 | 4.3 | 1.002 |
| dense-quadratic8-2 | 24.8 | 24.6 | 0.990 |
| dense-quadratic10-2 | 409.7 | 409.8 | 1.000 |
| dense-quadratic8-2-heldout | 26.5 | 26.8 | 1.014 |
| dense-quadratic10-2-heldout | 368.1 | 366.9 | 0.997 |

The remaining 28 inputs take 0.1 to 2.4 ms, where `B` medians are 1% to 39%
above `A` in these runs. A separate interleaved run of KLYZ12-2, reimer8-2 and
noon5-2 on one CPU (20 runs per arm, starting with `B`) gave the opposite sign,
`B` 18% to 22% below `A`; KLYZ12-2 makes one two-row matrix call. These
sub-millisecond differences follow the harness, not the elimination code.
