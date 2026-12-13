# HexGroebner: probe-capped degree classes

These runs compare #11267's driver at default limits (binary sha256 `9732b0144ed9…`,
1024-pair batches) with this change at its defaults: `batchSize` 1024 and
`batchProbe` 500. Raw samples, metadata and the exploratory single runs are in
[`raw/hexgroebner-probe-batch.tar.xz`](raw/hexgroebner-probe-batch.tar.xz)
(sha256 `a3edcf48ce69f158bc37c98703d98c114c09022b1ed603fdb06729f5d308cc53`).

## Rule

A priority class's first batch stops at `batchSize` pairs. The next batch of the
same priority is selected after that batch's basis elements were installed, so
the chain criteria already test it against them. That batch does not stop at
`batchSize` while at most `batchProbe` thousandths of the pairs it has popped
were pruned. It stops at the end of the class, or as soon as more pairs were
pruned.

- On KLYZ13-15, the new elements prune the rest of each capped class, so the
  next batch never reaches 1024 pairs. Every counter equals #11267's.
- On eco, kat and cyclic, the new elements prune almost nothing, so a class
  takes one batch of 1024 and one batch of the rest. Without the probe it takes
  one batch per 1024 pairs.

Continuing over GF(2) produced frames with 6185 to 6590 targets on eco14-2.
Sparse F2 frames capped at 4096 targets and sent those to the portable
reference, which made eco14-2 9× slower (`abW`). Sparse F2 frames now admit
whole degree classes, as delayed prime frames do since #11267:
- up to `2^20` targets;
- a `2^48` shape bound;
- a `2^40` charged-work cap.

## Results

Every sample was collected with `scripts/bench/groebner_ab.py`, in adjacent
AB/BA pairs on one automatically leased CPU, with `--work 1125899906842624
--variables 1000000 --scheduling degree` on both arms. Every completed sample
is kept, and bases are equal in every pair. Times are medians. Ratios are
geometric means of the paired ratios, with the pair count and range. The
uncapped column is from `abM` and `abN` in
[hexgroebner-large-frames.md](hexgroebner-large-frames.md). Load is the
1-minute load average on 192 CPUs.

### Prime fields

`abU` has 6 pairs and `abV` (kat14-15) has 2. The binary (sha256 `444ab26a6807…`)
has the probe without the sparse F2 change, which does not touch prime frames.

| input | #11267 (s) | probe (s) | probe/#11267 | uncapped/#11267 | entries #11267 → probe | load |
|---|---:|---:|---:|---:|---:|---|
| eco13-15 | 9.35 | 8.96 | 0.960 (6; 0.941–0.979) | 0.918 | 224.6M → 195.6M | 55–154 |
| eco14-15 | 54.63 | 53.34 | 0.979 (6; 0.955–0.999) | 0.890 | 1140.3M → 864.2M | 47–156 |
| cyclic9-15 | 40.03 | 38.72 | 0.969 (6; 0.964–0.975) | 0.983 | 1295.6M → 1094.0M | 37–61 |
| KLYZ13-15 | 11.68 | 11.71 | 1.005 (6; 0.999–1.013) | 1.166 | 456.9M → 456.9M | 35–46 |
| reimer8-15 | 13.60 | 13.69 | 1.006 (6; 0.994–1.020) | 0.990 | 815.8M → 815.8M | 35–42 |
| dense-quadratic10-15 | 0.477 | 0.475 | 0.997 (6; 0.987–1.003) | 0.983 | 17.5M → 17.5M | 41–42 |
| noon7-15 | 0.229 | 0.230 | 1.002 (6; 0.989–1.014) | 0.995 | 2.5M → 2.5M | 41–43 |
| minrank_d_2_p_2_q_7_r_2-15 | 0.061 | 0.060 | 0.997 (6; 0.992–1.006) | 1.001 | 2.5M → 2.5M | 43–43 |
| triangular10-15 | 2.32 ms | 2.27 ms | 0.978 (6; 0.956–1.010) | 0.991 | 0.0M → 0.0M | 43–43 |
| positive-dimensional10-15 | 0.64 ms | 0.61 ms | 0.958 (6; 0.890–1.044) | 1.008 | 0.0M → 0.0M | 43–43 |
| kat14-15 | 248.74 | 213.52 | 0.859 (2; 0.848–0.870) | 0.819 | 6195.5M → 2759.7M | 55–141 |

### GF(2), before the sparse F2 change

`abW` has 4 pairs and uses the same binary as `abU`.

| input | #11267 (s) | probe (s) | probe/#11267 | uncapped/#11267 | entries #11267 → probe | load |
|---|---:|---:|---:|---:|---:|---|
| eco13-2 | 0.825 | 0.825 | 0.997 (4; 0.962–1.021) | — | 15.7M → 15.7M | 55–55 |
| eco14-2 | 16.96 | 151.01 | 9.007 (4; 7.948–9.899) | — | 445.9M → 309.9M | 50–147 |
| cyclic9-2 | 15.48 | 14.78 | 0.951 (4; 0.926–0.970) | — | 560.6M → 496.9M | 43–50 |
| KLYZ13-2 | 0.13 ms | 0.10 ms | 0.858 (4; 0.668–1.189) | — | 0.0M → 0.0M | 57–57 |
| dense-quadratic10-2 | 0.368 | 0.367 | 0.999 (4; 0.996–1.003) | — | 16.3M → 16.3M | 56–57 |
| noon7-2 | 0.24 ms | 0.19 ms | 0.859 (4; 0.696–1.241) | — | 0.0M → 0.0M | 56–56 |

### GF(2), with the sparse F2 change

`abW2` has 4 pairs, with binary sha256 `4535e9d2de8c…`. `abW3` is one
unchanged rerun of KLYZ13-2 and noon7-2. Both take about 0.1 to 0.2 ms, their
first session was inconclusive, and their counters are identical across arms.

| input | #11267 (s) | probe (s) | probe/#11267 | uncapped/#11267 | entries #11267 → probe | load |
|---|---:|---:|---:|---:|---:|---|
| eco13-2 | 0.769 | 0.763 | 1.010 (4; 0.988–1.074) | — | 15.7M → 15.7M | 39–40 |
| eco14-2 | 14.78 | 12.24 | 0.827 (4; 0.815–0.840) | — | 445.9M → 309.9M | 39–54 |
| eco15-2 | 14.89 | 12.59 | 0.840 (4; 0.818–0.858) | — | 446.0M → 309.9M | 46–57 |
| cyclic9-2 | 14.91 | 14.36 | 0.961 (4; 0.956–0.967) | — | 560.6M → 496.9M | 52–54 |
| KLYZ13-2 | 0.11 ms | 0.14 ms | 1.179 (4; 0.975–1.587) | — | 0.0M → 0.0M | 53–53 |
| dense-quadratic10-2 | 0.348 | 0.351 | 1.008 (4; 1.002–1.014) | — | 16.3M → 16.3M | 52–53 |
| noon7-2 | 0.19 ms | 0.24 ms | 1.171 (4; 0.966–1.287) | — | 0.0M → 0.0M | 52–52 |
| kat14-2 | 0.67 ms | 0.67 ms | 0.989 (4; 0.911–1.050) | — | 0.0M → 0.0M | 52–52 |
| KLYZ13-2 | 0.12 ms | 0.08 ms | 0.778 (4; 0.668–1.049) | — | 0.0M → 0.0M | 50–50 |
| noon7-2 | 0.21 ms | 0.18 ms | 0.881 (4; 0.745–1.005) | — | 0.0M → 0.0M | 50–50 |

### Summary

The equal-family geometric mean over every family above uses `abU`, `abV`,
`abW2` and `abW3`, averaging cases within a family first. It is 0.972: 0.973
over the prime fields and 0.969 over GF(2).

- KLYZ13-15 is 1.005 (range 0.999 to 1.013). Its counters are identical.
- kat14-15 keeps most of the uncapped gain, 0.859 against 0.819 uncapped.
- cyclic9-15 does better than uncapped, 0.969 against 0.983.
- eco13-15 keeps about half of it, 0.960 against 0.918.
- eco14-15 keeps about a fifth, 0.979 against 0.890. Each of its large classes
  still takes two frames instead of one.

## Sensitivity

The table below gives B/A against #11267 at 1024 pairs on the prime-field cases
other than kat14-15. `abU` is the default (`N = 1024`, `f = 500`). Each `abX`
session changes one parameter and has 3 pairs.

| input | abU | abXf250 | abXf750 | abXn512 | abXn2048 |
|---|---:|---:|---:|---:|---:|
| eco13-15 | 0.960 (6) | 0.942 (3) | 0.929 (3) | 1.145 (3) | 0.944 (3) |
| eco14-15 | 0.979 (6) | 0.965 (3) | 0.968 (3) | 1.006 (3) | 0.874 (3) |
| cyclic9-15 | 0.969 (6) | 0.975 (3) | 0.960 (3) | 1.012 (3) | 0.913 (3) |
| KLYZ13-15 | 1.005 (6) | 1.012 (3) | 1.012 (3) | 0.961 (3) | 1.076 (3) |
| reimer8-15 | 1.006 (6) | 0.974 (3) | 0.982 (3) | 1.100 (3) | 1.000 (3) |
| dense-quadratic10-15 | 0.997 (6) | 0.994 (3) | 0.992 (3) | 1.128 (3) | 1.001 (3) |
| noon7-15 | 1.002 (6) | 1.000 (3) | 1.019 (3) | 1.059 (3) | 1.007 (3) |
| minrank_d_2_p_2_q_7_r_2-15 | 0.997 (6) | 1.000 (3) | 0.993 (3) | 0.998 (3) | 1.002 (3) |
| triangular10-15 | 0.978 (6) | 0.992 (3) | 0.986 (3) | 0.982 (3) | 0.975 (3) |
| positive-dimensional10-15 | 0.958 (6) | 0.937 (3) | 0.948 (3) | 0.963 (3) | 0.973 (3) |
| equal-family mean | 0.987 | 0.982 | 0.982 | 1.029 | 0.983 |

- The threshold barely matters at `N = 1024`: `f = 250` and `f = 750` both give
  0.982, against 0.987 at 500.
- `N = 512` makes eco13, reimer and dense-quadratic 6–15% slower.
- `N = 2048` gives eco14 and cyclic most of the uncapped gain, but its first
  batches already include KLYZ pairs that 1024 would have pruned, so KLYZ13-15
  is 1.076.
- Single exploratory runs (`pb-explore.jsonl`) agree. At `N = 256`, KLYZ13-15's
  continuation batches survive the probe, so it takes 27 s against 12 s.

`N = 1024`, `f = 500` is the only setting tried that keeps KLYZ neutral.

