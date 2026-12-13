# HexGroebner: whole-degree delayed frames

One driver binary (sha256 `9732b0144ed9…`) built from this change, run with
`--batch-size 1024` (arm A) and with an uncapped batch, `--batch-size
1073741824` (arm B). Raw samples and metadata are in
[`raw/hexgroebner-large-frames.tar.xz`](raw/hexgroebner-large-frames.tar.xz)
(sha256 `add92f0ab2c57d70ae25f2f8dfec667fd63a781ae6ac60d1ed21df76c6150252`).

## Diagnosis

On the prime fields, Hex's extra matrix entries relative to msolve come from
the 1024-pair batch cap. Without the cap, two kernel limits made Hex slower:

- Delayed frames with more than 4096 targets declined to the portable
  reference. Uncapped eco14-15 took 440 s.
- Frame time grew faster than the target count. The grouped known-pivot pass
  reduced each target by the frame's original reducers only, so every target
  then applied each earlier target pivot on its own.

## Change

- Every `ring` jobs, delayed frames add the target pivots installed so far to
  the grouped known pivots, so later jobs reduce by them in the vectorized
  lanes. A new pivot was reduced by every pivot present at its installation, so
  it vanishes at every earlier known head, and the exactness argument for known
  pivots covers the extended set. Rows, sugars, counters and declines equal
  `Elimination.attemptPortable`'s.
- An extension can move every current head, so it waits until the work charged
  since the previous one covers that.
- Delayed frames admit up to `2^20` targets, with a `2^48` shape bound and a
  `2^40` charged-work cap, in both C and `EliminationKernel.lean`. The
  uncapped eco14-15, kat14-15 and cyclic9-15 frames, up to 10758 targets and
  191127 columns, now run natively.

## Results

These were collected with `scripts/bench/groebner_ab.py`: adjacent AB/BA pairs
on one automatically leased CPU, with `--work 1125899906842624 --variables 1000000
--scheduling degree` on both arms. Every completed sample is kept. Two
sessions ran concurrently on different CPUs:

- `abM`: 6 pairs of the cases other than kat14-15.
- `abN`: 2 pairs of kat14-15.

Bases are equal in every pair.

The columns are as follows:

- Times are medians.
- Ratios are geometric means of the paired ratios, with the pair count and range.
- Entries and zero rows are the `matrixEntries` and `matrixZeroRows` counters.
- msolve times are from the earlier eco measurements: eco13 from
  `raw/hexgroebner-eco-f2-group.tar.xz`, eco14-15 from the corpus default
  msolve arm.
- Load is the 1-minute load average on 192 CPUs.

| input | 1024 (s) | uncapped (s) | uncapped/1024 | entries 1024 → uncapped | zero rows 1024 → uncapped | uncapped/msolve | load |
|---|---:|---:|---:|---:|---:|---:|---|
| eco13-15 | 8.89 | 7.93 | 0.918 (6; 0.866–0.962) | 224.6M → 172.9M | 13354 → 13354 | 1.70 | 75–104 |
| eco13-31 | 11.82 | 11.11 | 0.935 (6; 0.914–0.962) | 224.6M → 172.9M | 13354 → 13354 | 1.51 | 78–92 |
| eco14-15 | 53.99 | 48.10 | 0.890 (6; 0.876–0.908) | 1140.3M → 705.8M | 28976 → 28969 | 1.29 | 50–89 |
| eco14-31 | 86.51 | 79.92 | 0.926 (6; 0.859–0.978) | 1140.3M → 705.8M | 28976 → 28969 | — | 63–189 |
| cyclic9-15 | 41.30 | 40.81 | 0.983 (6; 0.969–1.000) | 1295.6M → 859.4M | 32784 → 34057 | — | 93–175 |
| KLYZ13-15 | 12.10 | 14.07 | 1.166 (6; 1.150–1.173) | 456.9M → 454.2M | 13172 → 17196 | — | 70–82 |
| reimer8-15 | 13.85 | 13.74 | 0.990 (6; 0.968–1.003) | 815.8M → 815.8M | 3849 → 3849 | — | 55–73 |
| dense-quadratic10-15 | 0.490 | 0.489 | 0.983 (6; 0.919–1.010) | 17.5M → 17.5M | 3055 → 3055 | — | 60–65 |
| noon7-15 | 0.230 | 0.229 | 0.995 (6; 0.985–1.000) | 2.5M → 2.5M | 2397 → 2397 | — | 65–65 |
| minrank_d_2_p_2_q_7_r_2-15 | 0.061 | 0.061 | 1.001 (6; 0.989–1.028) | 2.5M → 2.5M | 721 → 721 | — | 65–65 |
| triangular10-15 | 0.002 | 0.002 | 0.991 (6; 0.920–1.022) | 0.0M → 0.0M | 45 → 45 | — | 65–65 |
| positive-dimensional10-15 | 0.001 | 0.001 | 1.008 (6; 0.946–1.094) | 0.0M → 0.0M | 13 → 13 | — | 65–65 |
| kat14-15 | 237.87 | 194.83 | 0.819 (2; 0.812–0.826) | 6195.5M → 1888.9M | 43250 → 43250 | — | 60–92 |

Uncapped batches are faster on eco (0.89 to 0.94), kat14-15 (0.82) and
cyclic9-15 (0.98). They are neutral on reimer, dense-quadratic, noon, minrank,
triangular and positive-dimensional.

They do not win family-wide, because KLYZ13-15 is 1.17× slower uncapped. Its
matrix entries are equal, but uncapped selection reduces 4040 more targets,
4024 of which reduce to zero: 17196 zero rows against 13172. Charged work rises
from 5.06e10 to 7.10e10. With 1024-pair batches, the basis elements found in a
batch let the pair criteria discard pairs that an uncapped degree class
selects anyway. That difference is in pair selection, not in the elimination
kernel.
