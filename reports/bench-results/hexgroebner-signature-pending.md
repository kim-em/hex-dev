# HexGroebner signature F4: pending signatures interned only when selected

Source `d1b116158bff` (`hexgroebner_compute`, binary sha256 `0b06fd9cd2f5…`)
against main `318e0d5bc` (`5ef7819a99be…`). The profiles and the
step-by-step ablation were taken on the earlier main `c70be9583`
(`e0ae89a83e06…`), before #11271 and #11237, which do not touch the code
this change replaces. The raw samples, profile summaries, basis checks,
sweeps and scripts are in
[`raw/hexgroebner-signature-pending-d1b116158bff.tar.xz`](raw/hexgroebner-signature-pending-d1b116158bff.tar.xz)
(sha256 `c960fa8f2cdef83b41df257645e99b9decf3f68ad41b23cdc127c20dc925f259`).

## Where `.auto` spends time on main

Self-time shares of whole-process samples on main `c70be9583` (`perf`, user and kernel
symbols, the process running in a loop), grouped by component. The route is
`.auto`; minrank q6 and q7 and noon7 run the labelled phase to completion.

| component | minrank q6-31 | minrank q7-31 | noon7-31 |
|---|---:|---:|---:|
| signature elimination (`signature_step`, bands) | 5.0% | 16.8% | 4.5% |
| native pair installation (`signature_install`) | 0.4% | 0.5% | 2.0% |
| Lean side of pair installation | 0.4% | 0.4% | 0.5% |
| syzygy tests and insertions (`is_syzygy`, `add_syzygy`) | 0.05% | 0.06% | 0.07% |
| `select` | 0.2% | 0.2% | 0.3% |
| reducer lookup (`signature_reducers`) | 0.7% | 1.2% | 4.3% |
| interning (`internOwned` and the arena index) | 1.7% | 1.9% | 2.0% |

The scans, the per-pair allocation and the select sort that dominated before
main's native signature layer are now each below half a percent. What remains
is interning: every pending signature was interned when its pair was installed,
and on minrank q6 1091 of its 1268 pending copies were then dropped at
selection, 353 by the syzygy criterion and 738 as repeats.

## Change

A pending signature stays the packed exponent vector the native installation
returns until it is selected. A degree class of at most `batchSize` copies is
screened by one native call (`Native.Signature.screen`) for the syzygy
criterion and for exact repeats, and only the first copy of each signature the
criterion keeps is interned. Classes the batch cap splits take the previous
path. Bases, selected signatures, rows and handover decisions are unchanged;
`syzygySignatures` and `rewritten` now count pending copies.

## Steps on main `c70be9583`, each against its predecessor

Adjacent `AB`/`BA` pairs on one leased CPU, 8 pairs per input, every sample
kept. Ratios are geometric means of per-pair `candidateNanos` ratios (B/A),
with the pair range.

| input | Lean screen vs main | native screen vs main | amortised class appends vs main | repeats screened vs previous |
|---|---:|---:|---:|---:|
| minrank q6-15 | 0.970 | 0.954 | 0.927 | 0.980 |
| minrank q6-31 | 0.966 | 0.959 | 0.939 | 0.980 |
| minrank q7-31 | 0.991 | 0.987 | 0.962 | 0.988 |
| noon5-31 | 0.967 | 0.946 | 0.937 | 0.969 |
| noon6-31 | 0.993 | 0.958 | 0.937 | 0.944 |
| noon7-31 | 1.058 | 1.057 | 0.994 | 1.002 |
| kat8-31 | 0.987 | 0.986 | 0.961 | 0.978 |
| cyclic7-31 | 0.992 | 1.000 | 1.000 | 0.991 |
| reimer6-31 | 0.989 | 1.000 | 0.998 | 1.006 |
| minrank q4-31 | 0.982 | 1.006 | 0.991 | |

The first two steps lost 6% on noon7: appending to a class with exact
`copySlice` reallocated it on every pending copy. Amortised growth removed
that loss. Host load was 50–95 during these runs.

After review the screen gained an admission bound and charges its admission
test, and interned repeats share one syzygy test. Against the previous step at
host load about 490 the comparison was inconclusive (q6-31 0.891, range
0.359–1.096; noon7 0.839, range 0.486–1.340; noon6 0.982; kat8 1.020). Its one
unchanged rerun, at load about 72, was neutral: q6-31 0.993, noon6 0.994, kat8
0.997, noon7 0.986.

## Final against main `318e0d5bc` (`.auto`)

| input | main ms | final / main | pair range |
|---|---:|---:|---:|
| minrank q6-15 | 14.1 | 0.924 | 0.916–0.943 |
| minrank q6-31 | 14.1 | 0.931 | 0.920–0.954 |
| minrank q7-31 | 72.1 | 0.953 | 0.915–0.973 |
| minrank q4-31 | 1.55 | 0.952 | 0.802–1.066 |
| noon5-31 | 7.9 | 0.924 | 0.884–0.976 |
| noon6-31 | 33.1 | 0.894 | 0.877–0.922 |
| noon7-31 | 168.1 | 0.959 | 0.864–1.061 |
| kat8-31 | 11.1 | 0.948 | 0.897–0.989 |
| cyclic7-31 (hands over at round 11) | 163.2 | 0.978 | 0.939–1.030 |
| reimer6-31 (hands over at round 9) | 65.0 | 0.998 | 0.985–1.028 |
| eco11-31 (hands over at round 2) | 519.0 | 1.005 | 0.986–1.064 |
| KLYZ22-31 (hands over at round 2) | 1071.4 | 1.004 | 0.980–1.023 |

Host load about 170. eco11 and KLYZ22 hand over before any class large enough
to matter. On `c70be9583` the same comparison before the review fixes gave
q6 0.926/0.912, noon6 0.889, kat8 0.947 and cyclic7 0.989 (`final-ab`).

## `.auto` / plain F4

Same binary, adjacent `--route f4` (A) and `--route auto` (B) pairs. Family
rows are geometric means within a family; the mean weights the eight families
equally. Each column is a separate run (host load about 200 for main, 240 for
the change), so the family ratios carry host noise between columns; the direct
comparison above is the measurement of the change.

| family | main `318e0d5bc` | final |
|---|---:|---:|
| cyclic (7) | 1.068 | 1.090 |
| kat (8) | 0.576 | 0.552 |
| noon (5, 6, 7) | 0.612 | 0.565 |
| eco (11) | 0.994 | 1.024 |
| minrank q4 | 1.331 | 1.389 |
| minrank q6 (15, 31) | 0.982 | 0.918 |
| reimer (6) | 1.028 | 1.054 |
| KLYZ (22) | 1.020 | 1.015 |
| **equal-family mean** | **0.920** | **0.911** |
| minrank q7 (not in the mean) | 0.847 | 0.810 |

On `c70be9583` the equal-family mean was 0.936 on main and 0.904 with the
change before review (`ratio-main`, `final-ratio`).

cyclic7 and reimer6 still lose 3–9%. Their labelled rounds before the
handover are discarded, and the bookkeeping this change touches is a small part
of those rounds. minrank q4 still loses 33–39%; that comes from the signature
algorithm's own row count, which matches msolve's.

## Equivalence

- Bases and handover reason and round are identical to main's on every input
  above, for `.auto` and, where it completes within ten minutes, `.signature`
  (`basis-eq-p9.txt`; also `basis-eq.txt` and `basis-eq-p8.txt` on
  `c70be9583`).
- Both 126-input equivalence sweeps (`groebner_signature_check.py`, ten-minute
  cap) have 0 mismatches. `--route-under-test auto`: 121 ok, 4 timeouts
  (cyclic10-31, cyclic10-15, eco15-31, kat15-31) and kat15-15 incomplete.
  `--route-under-test signature`: 64 ok, 48 ok with `invalid_input` (the p = 2
  inputs), 13 timeouts and 1 incomplete. On `c70be9583` the same sweeps also
  had 0 mismatches, and the three auto timeouts rerun with a 30-minute cap
  (kat14-31, cyclic10-2, eco15-15) completed (`sweeps/`).
