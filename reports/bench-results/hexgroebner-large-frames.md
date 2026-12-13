# HexGroebner: whole-degree delayed frames

One driver binary (sha256 `9732b0144ed9…`) built from this change, run with
`--batch-size 1024` (arm A) and with an uncapped batch, `--batch-size
1073741824` (arm B). Raw samples and metadata are in
[`raw/hexgroebner-large-frames.tar.xz`](raw/hexgroebner-large-frames.tar.xz)
(sha256 `4e90bdce6691c3fd36ead4e4cf3ee3dc38554bc715e84272716a7c9dec7dd9ee`).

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

## Against #11261 at the default batch size

Here #11261's head `6050b486b` (binary sha256 `cc51afe7e696…`) is arm A and
this change is arm B. Both use default flags, so the batch size is 1024, plus
`--work 1125899906842624 --variables 1000000 --scheduling degree`.

The sessions:
- `abP`: 6 pairs of the prime-field cases.
- `abQ`: 2 pairs of kat14-15.
- `abR`: 4 pairs of the GF(2) cases.
- `abR2`: one unchanged rerun of cyclic9-2, made after `abR` came out
  inconclusive.

These sessions ran concurrently with the sweep below, so load was higher.
Bases and every counter other than `allocatedBytes` are equal in every pair.

| input | #11261 (s) | #11267 (s) | #11267/#11261 | statistics | load |
|---|---:|---:|---:|---|---|
| eco13-15 | 8.87 | 8.35 | 0.929 (6; 0.849–0.967) | bases equal, counters equal | 65–121 |
| eco14-15 | 56.49 | 53.88 | 0.955 (6; 0.903–1.017) | bases equal, counters equal | 57–94 |
| cyclic9-15 | 55.60 | 41.36 | 0.751 (6; 0.692–0.812) | bases equal, counters equal | 53–187 |
| KLYZ13-15 | 21.89 | 17.47 | 0.845 (6; 0.777–1.006) | bases equal, counters equal | 170–279 |
| reimer8-15 | 17.51 | 17.37 | 0.980 (6; 0.926–1.019) | bases equal, counters equal | 225–269 |
| dense-quadratic10-15 | 0.714 | 0.568 | 0.803 (6; 0.776–0.849) | bases equal, counters equal | 232–235 |
| noon7-15 | 0.307 | 0.278 | 0.934 (6; 0.893–1.031) | bases equal, counters equal | 235–237 |
| minrank_d_2_p_2_q_7_r_2-15 | 0.079 | 0.070 | 0.890 (6; 0.848–0.976) | bases equal, counters equal | 237–237 |
| triangular10-15 | 0.003 | 0.003 | 0.991 (6; 0.923–1.047) | bases equal, counters equal | 237–237 |
| positive-dimensional10-15 | 0.001 | 0.001 | 0.986 (6; 0.793–1.241) | bases equal, counters equal | 237–237 |
| kat14-15 | 1585.07 | 302.52 | 0.190 (2; 0.175–0.206) | bases equal, counters equal | 65–236 |
| eco13-2 | 0.842 | 0.817 | 0.969 (4; 0.950–0.986) | bases equal, counters equal | 65–65 |
| eco14-2 | 15.88 | 15.85 | 0.973 (4; 0.880–1.023) | bases equal, counters equal | 65–121 |
| cyclic9-2 | 15.66 | 16.04 | 1.021 (4; 0.999–1.036) | bases equal, counters equal | 74–88 |
| KLYZ13-2 | 0.000 | 0.000 | 0.848 (4; 0.569–1.835) | bases equal, counters equal | 77–77 |
| dense-quadratic10-2 | 0.382 | 0.386 | 1.012 (4; 0.999–1.035) | bases equal, counters equal | 76–77 |
| noon7-2 | 0.000 | 0.000 | 0.921 (4; 0.696–1.412) | bases equal, counters equal | 76–76 |
| cyclic9-2 | 15.53 | 15.88 | 1.006 (4; 0.987–1.040) | bases equal, counters equal | 68–75 |

This change is neutral or faster on every input. Across both sessions, cyclic9-2
comes to 1.013 over 8 pairs, with the second session at 1.006.

The largest gains come from frames that #11261 sends to the portable
reference. kat14-15 at 1024 is 5.3× faster, which fits #11261's `2^36`
delayed work cap declining its larger frames. cyclic9-15, dense-quadratic10-15
and KLYZ13-15 are 15–25% faster.

## Batch-size sweep

This change's binary at `--batch-size 1024` (arm A) is run against 2048, 4096,
8192 and uncapped (arm B):
- 2048, 4096 and 8192: 4 pairs per case (`abS*`), and 2 pairs for kat14-15 (`abT*`).
- Uncapped: `abM` and `abN` above.

Ratios are B/A. The family mean averages eco13 and eco14 into one eco value
before taking the geometric mean over families.

| input | 1024 (s) | 2048/1024 | 4096/1024 | 8192/1024 | uncapped/1024 |
|---|---:|---:|---:|---:|---:|
| eco13-15 | 9.27 | 0.916 (4) | 0.904 (4) | 0.895 (4) | 0.918 (6) |
| eco14-15 | 57.62 | 0.910 (4) | 0.881 (4) | 0.887 (4) | 0.890 (6) |
| cyclic9-15 | 41.53 | 0.918 (4) | 0.958 (4) | 0.976 (4) | 0.983 (6) |
| KLYZ13-15 | 12.43 | 1.078 (4) | 1.147 (4) | 1.157 (4) | 1.166 (6) |
| reimer8-15 | 13.91 | 1.017 (4) | 0.998 (4) | 0.998 (4) | 0.990 (6) |
| dense-quadratic10-15 | 0.479 | 1.000 (4) | 1.001 (4) | 0.999 (4) | 0.983 (6) |
| noon7-15 | 0.229 | 1.018 (4) | 1.002 (4) | 1.008 (4) | 0.995 (6) |
| minrank_d_2_p_2_q_7_r_2-15 | 0.060 | 1.003 (4) | 0.980 (4) | 1.004 (4) | 1.001 (6) |
| triangular10-15 | 0.002 | 0.974 (4) | 1.004 (4) | 0.979 (4) | 0.991 (6) |
| positive-dimensional10-15 | 0.001 | 0.997 (4) | 0.972 (4) | 0.978 (4) | 1.008 (6) |
| kat14-15 | 247.43 | 0.906 (2) | 0.842 (2) | 0.821 (2) | 0.819 (2) |
| family geometric mean | | 0.981 | 0.977 | 0.978 | 0.981 |
| worst family | | KLYZ 1.078 | KLYZ 1.147 | KLYZ 1.157 | KLYZ 1.166 |

No fixed batch size beats 1024 family-wide. Every larger size helps eco and
kat14. 2048 is best for cyclic9, at 0.918. KLYZ13-15 slows steadily as the
batch grows: 1.078 at 2048, 1.147 at 4096 and 1.166 uncapped. The family means
lie between 0.977 and 0.981 for every size.
