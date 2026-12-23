# HexCAD Phase 6 regression check: paired AB/BA

A is `1121e8374c`, current main without the Phase 6 changes. B is `5ec3fb9a3f`, the Phase 6 head as measured; it was later rebased onto main as `c2f9d31d06`, with no change to `HexCAD/`, `bench/HexCAD/`, `lean-toolchain` or `lake-manifest.json` (`git diff --quiet 5ec3fb9a3f c2f9d31d06 -- HexCAD bench/HexCAD lean-toolchain lake-manifest.json` exits 0). `HexCAD` imports `HexCoverings` and `HexRealFormula`, whose Lean files are also unchanged; between the two commits every changed Lean file is outside `HexCAD`'s import closure, apart from `lakefile.lean`, which gains the `HexCADTheoryLintTests` library. HexCAD is not released, so the baseline is the most recent committed one, run 4 of [`reports/data/hexcad-bench`](../../data/hexcad-bench) (commit `6d93c3dfac`).

The Phase 6 commits add docstrings, delete the unused `nonzeroSign`, `Problem.holds`, `Problem.fixed?`, `generatorOf`, `linkOf`, `generatorOfM_id` and `linkOfM_id`, and make three proof-only theorems private. None of the deleted definitions is reached by a benchmark registration.

Arm B's `hexcad_bench` was built under a module-count guard with cap 59. Six modules were rebuilt, so the guard did not trip. Arm A's binary was already up to date.

[`abba.py.txt`](abba.py.txt) leased one CPU (CPU 10, recorded in [`abba.context.json`](abba.context.json) with the start time, load and commit of each process). Each arm ran three `hexcad_bench` processes in turn, each in its own 32G memory scope without swap:

- `run` of the parametric `liftLines` with 4 outer trials;
- `run` of the 12 fixed registrations;
- `compare` of `answersCollins`, `answersMcCallum` and `answersLazard`.

The blocks ran in the order AB, BA, AB, BA. All 24 processes exited 0, nothing was rerun, and every export and log is kept. In each log, the directory of the export path on the line reporting the export is removed. [`summary.py.txt`](summary.py.txt) (`python3 summary.py.txt DIR BASELINE_DIR`) produces [the table](table.md):

| Registration | Params | B/A per block | Median B/A, all blocks | Largest spread | Hashes agree | B / baseline (unpaired) |
|---|---|---|---:|---:|---|---:|
| `answersCollins` | — | 0.998 1.001 0.984 1.008 | 1.000 | 0.06 | yes | 0.998 |
| `answersLazard` | — | 0.988 0.989 0.986 0.998 | 0.988 | 0.04 | yes | 1.008 |
| `answersMcCallum` | — | 1.001 0.997 0.985 0.991 | 0.994 | 0.03 | yes | 1.001 |
| `boundedAboveQE` | — | 0.980 1.000 0.988 0.997 | 0.992 | 0.04 | yes | 1.010 |
| `certifyKahanCentre` | — | 0.998 0.999 0.998 1.000 | 0.998 | 0.02 | yes | 0.993 |
| `certifyPhi2` | — | 0.997 0.993 0.995 0.995 | 0.995 | 0.02 | yes | 0.994 |
| `circleParabolaQE` | — | 0.998 0.992 1.000 1.003 | 0.999 | 0.02 | yes | 1.004 |
| `davenportHeintzQE` | — | 0.987 0.970 0.978 1.016 | 0.982 | 0.07 | yes | 0.984 |
| `kahanAxisLazardQE` | — | 0.996 0.998 1.001 0.993 | 0.997 | 0.04 | yes | 1.008 |
| `kahanAxisMcCallumQE` | — | 0.993 0.989 0.997 0.993 | 0.993 | 0.02 | yes | 0.996 |
| `kahanCentreLazardQE` | — | 0.995 0.997 1.000 0.990 | 0.996 | 0.02 | yes | 0.994 |
| `kahanCentreMcCallumQE` | — | 0.987 0.992 0.996 1.006 | 0.994 | 0.02 | yes | 1.000 |
| `kahanCentreQE` | — | 0.996 1.000 0.985 0.990 | 0.993 | 0.03 | yes | 0.984 |
| `liftLines` | 12–32 | 1.005 0.990 0.993 0.985 | 0.993 | 0.04 | yes | 0.974 |
| `phi2LazardQE` | — | 0.989 1.005 1.001 0.993 | 0.997 | 0.05 | yes | 1.010 |
| `quadraticRootQE` | — | 0.992 0.966 0.980 1.027 | 0.986 | 0.15 | yes | 0.977 |

For `liftLines`, the ratio is B's median per-call time over A's at the largest parameter (32). For a fixed or compare registration, it is B's median time over A's. "Largest spread" is the largest relative spread in either arm: (max − min) / median for a fixed registration, and the per-rung spread for `liftLines`.

- Every result hash agrees between the arms.
- No per-block ratio exceeds 1.027, and every median B/A is at most 1.000.
- The largest per-block ratio is `quadraticRootQE` in block 4 (1.027). Its other blocks are 0.966–0.992, and its spread (0.15) is the largest of the campaign.

The last column gives context only and is not part of the comparison. It is unpaired: the median of B's four blocks over the committed run-4 median at the same point. Between `6d93c3dfac` and A, `lean-toolchain`, `lake-manifest.json` and the HexCAD library sources are unchanged, but `bench/HexCAD/Bench.lean` changed. The run-4 baseline also has a `certifyKahanAxis` registration, which is not measured here: it was added only by run 4's [`run4.source.patch`](../../data/hexcad-bench/run4.source.patch) and is not a registration on main.
