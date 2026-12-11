# Back-substitution among new pivots

Each deterministic F4 round's new monic pivots are put into reduced echelon form among themselves before they enter the basis (skipped when one is the unit, which ends the computation): they re-enter elimination as targets in descending leading column, with no known reducers. Leading columns, monic scalars and pivot order are unchanged, and the certified producer mirrors the step with provenance. Complete reduced bases are unchanged; matrix work and the matrix counters differ.

A is the frozen main build `2c9954dcc45d` and B the frozen candidate `0f99045dd026`. Both arms run identical CLI options with `MIMALLOC_ALLOW_THP=0` on one leased CPU, trial-major: every case AB, then every case BA. The shared AMD EPYC 9R14 host (192 CPUs) runs other work concurrently. Predeclared from a one-run unpinned 12-way screen of frozen main over all 90 primary cases (120 s cap): every case that completed, plus Eco-14/Eco-15 over F2 as in the preceding campaigns. 77 cases, 2 adjacent pairs each.

| Campaign | Pairs | 1-min load range | Candidate B/A | Process B/A | Work B/A |
|---|---:|---:|---:|---:|---:|
| first | 154 | 22–157 | 0.9097 | 0.9340 | 0.9562 |

Ratios are geometric means within each family, then over families with equal weight. Per family, pooled over campaigns:

| Family | Cases | Pairs | Candidate B/A | Process B/A | Work B/A | Candidate pair range |
|---|---:|---:|---:|---:|---:|---:|
| cyclic | 4 | 8 | 0.9410 | 0.9559 | 0.9009 | 0.884–0.986 |
| dense-quadratic | 9 | 18 | 0.8839 | 0.8905 | 0.8714 | 0.716–0.983 |
| eco | 5 | 10 | 0.8941 | 0.8912 | 0.8857 | 0.704–1.090 |
| kat | 5 | 10 | 0.9430 | 0.9438 | 1.0069 | 0.858–1.002 |
| minrank | 9 | 18 | 0.9103 | 0.9397 | 0.8998 | 0.878–0.961 |
| noon | 9 | 18 | 0.9474 | 0.9806 | 1.0402 | 0.777–1.041 |
| positive-dimensional | 9 | 18 | 0.8935 | 0.9413 | 1.0166 | 0.856–0.938 |
| reimer | 9 | 18 | 0.8930 | 0.9752 | 1.0060 | 0.618–1.028 |
| sparse-structured | 9 | 18 | 0.8377 | 0.8831 | 0.9406 | 0.724–0.988 |
| triangular | 9 | 18 | 0.9603 | 0.9448 | 1.0133 | 0.913–1.001 |

Candidate B/A by field (2 / 32003 / 2³¹−1, pairs pooled across families): 0.8559 / 0.9362 / 0.9419.

Most kat, noon, triangular and positive-dimensional cases finish in milliseconds with unchanged work, so their ratios reflect fixed costs and host noise rather than the change. Cases whose candidate time exceeds one second carry the signal:

| Case | Pairs | Candidate A, s | Candidate B/A | Work B/A |
|---|---:|---:|---:|---:|
| cyclic9-2 | 2 | 50.74 | 0.8921 | 0.8964 |
| dense-quadratic10-15 | 2 | 2.39 | 0.8324 | 0.8631 |
| dense-quadratic10-31 | 2 | 1.99 | 0.8451 | 0.8635 |
| eco14-2 | 2 | 137.61 | 0.7243 | 0.6986 |
| eco15-2 | 2 | 132.49 | 0.7372 | 0.6974 |
| reimer7-15 | 2 | 1.38 | 1.0022 | 1.0020 |
| reimer7-31 | 2 | 1.24 | 1.0109 | 1.0020 |
| reimer8-15 | 2 | 66.30 | 1.0110 | 1.0158 |
| reimer8-31 | 2 | 48.84 | 1.0211 | 1.0159 |
| KLYZ12-15 | 2 | 101.47 | 0.7866 | 0.8252 |
| KLYZ12-31 | 2 | 99.65 | 0.8085 | 0.8156 |
| KLYZ13-15 | 2 | 67.50 | 0.8990 | 0.9376 |
| KLYZ13-31 | 2 | 65.41 | 0.9319 | 0.9372 |
| KLYZ22-15 | 2 | 2.50 | 0.8528 | 0.8564 |
| KLYZ22-31 | 2 | 2.46 | 0.8543 | 0.8556 |

Every pair has identical complete reduced bases. These are descriptive observations on a shared host with every completed sample retained. Peak RSS comes from `wait4` resource usage. The local C compiler wrapper adds `-D_GNU_SOURCE` for both arms (this host's glibc hides `RTLD_DEFAULT` otherwise). Certificate generation, independent certification and kernel checking are excluded. The fastest-open-source milestone remains open under issue #10987.
