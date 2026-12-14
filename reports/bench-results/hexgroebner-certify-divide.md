# HexGroebner certification with checker-performed S-pair divisions

Raw samples are in `hexgroebner-certify-divide.jsonl`. Arm A is main at
`c70be9583`, arm B this branch; both certify the same fixed `.auto`
candidate of each primary F4-corpus input with one end-to-end `certifyWith`
call in its own process. U is the unchecked `.auto` run (`hexgroebner_compute
--route auto`, main), whole-process wall time. The ratio is
`(U + certifyWith) / U`, the cost of certified over unchecked computation,
per repeat and then as the geometric mean of the two repeats.

One worker per family, each pinned to one automatically leased CPU. For each
input and repeat, U runs first, then A and B adjacently, in AB or BA order
alternating by repeat and input. Every run is retained (132 per campaign, none
failed). Campaign `pre-review` measured the branch before the review fixes to
refused-step and setup charges; campaign `final` measured the branch head.
The shared host had a one-minute load of 79-133 during `final`. Wall-clock
values are host-specific observations. Work is `Usage.work`.

| input | unchecked s | certify s (main) | certify s (branch) | ratio main | ratio branch | work main | work branch |
|---|---|---|---|---|---|---|---|
| positive-dimensional10-31 | 0.012 / 0.011 | 0.002 / 0.002 | 0.002 / 0.001 | 1.15 | 1.13 | 8.68e+05 | 7.81e+05 |
| triangular10-31 | 0.014 / 0.013 | 0.003 / 0.003 | 0.003 / 0.003 | 1.20 | 1.19 | 8.53e+05 | 8.57e+05 |
| dense-quadratic6-31 | 0.015 / 0.014 | 0.052 / 0.052 | 0.028 / 0.030 | 4.58 | 3.01 | 1.27e+08 | 1.15e+08 |
| kat8-31 | 0.027 / 0.023 | 0.364 / 0.366 | 0.176 / 0.178 | 15.67 | 8.11 | 1.03e+09 | 1.01e+09 |
| minrank_d_2_p_2_q_6_r_2-31 | 0.036 / 0.032 | 0.431 / 0.415 | 0.255 / 0.253 | 13.43 | 8.47 | 1.36e+09 | 1.11e+09 |
| noon6-31 | 0.047 / 0.047 | 0.432 / 0.425 | 0.261 / 0.261 | 10.12 | 6.55 | 1.03e+09 | 1.35e+09 |
| eco11-2 | 0.090 / 0.089 | 1.766 / 1.773 | 0.754 / 0.787 | 20.86 | 9.65 | 5.21e+09 | 8.69e+09 |
| reimer6-31 | 0.095 / 0.081 | 1.176 / 1.203 | 0.627 / 0.640 | 14.53 | 8.21 | 3.18e+09 | 2.92e+09 |
| cyclic7-31 | 0.171 / 0.175 | 1.634 / 1.621 | 1.200 / 1.216 | 10.40 | 7.98 | 6.74e+09 | 6.55e+09 |
| dense-quadratic8-31 | 0.040 / 0.040 | 1.556 / 1.606 | 0.710 / 0.689 | 40.86 | 18.63 | 6.66e+09 | 5.78e+09 |
| KLYZ22-15 | 0.904 / 0.812 | 21.004 / 22.056 | 19.418 / 20.897 | 26.14 | 24.53 | 1.61e+11 | 1.61e+11 |
| minrank_d_2_p_2_q_7_r_2-15 | 0.112 / 0.103 | 4.120 / 4.107 | 2.535 / 2.455 | 39.33 | 24.25 | 1.94e+10 | 1.51e+10 |
| noon7-31 | 0.191 / 0.200 | 4.037 / 4.162 | 2.547 / 2.563 | 21.94 | 14.05 | 1.5e+10 | 2.19e+10 |
| reimer7-15 | 0.889 / 0.837 | 29.136 / 33.951 | 12.924 / 13.627 | 37.45 | 16.38 | 1.14e+11 | 9.51e+10 |
| dense-quadratic10-2 | 0.450 / 0.435 | 24.758 / 28.530 | 10.684 / 11.331 | 61.08 | 25.87 | 1.49e+11 | 1.64e+11 |
| eco11-15 | 0.444 / 0.413 | 26.984 / 30.993 | 10.326 / 10.852 | 68.56 | 25.73 | 1.52e+11 | 2.12e+11 |
| minrank_d_2_p_2_q_7_r_2-31 | 0.110 / 0.103 | 4.073 / 4.023 | 2.418 / 2.423 | 39.18 | 23.82 | 1.94e+10 | 1.51e+10 |
| dense-quadratic10-15 | 0.359 / 0.347 | 51.202 / 49.698 | 25.839 / 22.934 | 143.93 | 69.98 | 3.91e+11 | 3.25e+11 |
| KLYZ22-31 | 1.069 / 1.061 | 21.514 / 21.288 | 22.015 / 21.521 | 21.09 | 21.43 | 1.61e+11 | 1.6e+11 |
| eco11-31 | 0.554 / 0.526 | 33.705 / 31.422 | 11.156 / 11.150 | 61.28 | 21.66 | 1.52e+11 | 2.12e+11 |
| reimer7-31 | 0.986 / 0.935 | 34.198 / 32.932 | 14.012 / 13.505 | 35.95 | 15.32 | 1.14e+11 | 9.51e+10 |
| dense-quadratic10-31 | 0.340 / 0.332 | 47.765 / 46.453 | 23.770 / 23.603 | 141.22 | 71.51 | 3.91e+11 | 3.25e+11 |

| family | inputs | gm ratio main | gm ratio branch |
|---|---|---|---|
| positive-dimensional | 1 | 1.15 | 1.13 |
| triangular | 1 | 1.20 | 1.19 |
| dense-quadratic | 5 | 47.13 | 23.57 |
| kat | 1 | 15.67 | 8.11 |
| minrank | 3 | 27.45 | 16.98 |
| noon | 2 | 14.90 | 9.60 |
| eco | 3 | 44.42 | 17.52 |
| reimer | 3 | 26.95 | 12.73 |
| cyclic | 1 | 10.40 | 7.98 |
| KLYZ | 2 | 23.48 | 22.93 |
