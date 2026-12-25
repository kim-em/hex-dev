# HexRealCoefficients Phase 6: base vs head timing comparison

Paired AB/BA comparison of the Phase 6 stack against its base,
`cfde404985` (A), on the shared development host. Every run uses
`LEAN_NUM_THREADS=1` and is pinned with `taskset` to one CPU drawn at random
from 96-191 and recorded. Arms are adjacent and run in the order A1, B1, B2,
A2. Every completed run is kept. Load averages from `/proc/loadavg` are
recorded as context only. Medians are over the two runs per side.

## Conformance and proof probe

Command: `lake lean <file>`, wall-clock seconds, CPU 145, without a memory
scope. The load is the 1-minute average read just after each run. Head (B) is
`174f32a594`. Later commits in the stack change only docstrings, prose in
`HexRCF/README.md` and the manual, the lint regression module (including its
`ofNat_ctorIdx` filter) and this report, and delete unreferenced theorems and
one unused definition; no executable code on the timed paths changes after
this head.

| Arm | File | Wall (s) | Load (1 min) |
|---|---|---|---|
| A1 base | conformance/HexRealCoefficients/Conformance.lean | 28.14 | 54.47 |
| A1 base | bench/HexRealCoefficients/ProofProbe/Examples.lean | 23.24 | 51.37 |
| B1 head | conformance/HexRealCoefficients/Conformance.lean | 28.27 | 53.20 |
| B1 head | bench/HexRealCoefficients/ProofProbe/Examples.lean | 23.29 | 50.47 |
| B2 head | conformance/HexRealCoefficients/Conformance.lean | 27.95 | 49.19 |
| B2 head | bench/HexRealCoefficients/ProofProbe/Examples.lean | 22.76 | 42.01 |
| A2 base | conformance/HexRealCoefficients/Conformance.lean | 27.80 | 34.76 |
| A2 base | bench/HexRealCoefficients/ProofProbe/Examples.lean | 22.84 | 37.26 |

| File | Median A (s) | Median B (s) | B/A |
|---|---|---|---|
| Conformance | 27.97 | 28.11 | 1.005 |
| ProofProbe | 23.04 | 23.03 | 0.999 |

## Phase 4 re-measurement cases

The cases are the ones named in
`reports/data/hex-real-coefficients-p4-remeasure.json`: K4 and L8/L16/L32
from its batch 2 sources, S6/S8/S10 from its batch 3 sources. Each driver
calls only the public `Hex.RCF.proveGoal`, `checkProof` and `rcf` entry
points, so the same file runs at both heads. Command per run:

```
systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 \
  taskset -c <cpu> env TMPDIR=<scratch> LEAN_NUM_THREADS=1 \
  lake lean <driver> -- -Dprofiler=true
```

Each run is in a 32G memory scope, and the load is read just before it. The
metric is the one the json reports for that case. For K4 (type checking) and
L (total excluding import) it is read from Lean's cumulative profiler output.
For S it is the drivers' own timer around `proveGoal`, `checkProof` and
`addDecl` (build and check). CPU 119. Head (B) is `0ce066a707`; base
(A) is `cfde404985`; the commits after this head are of the kinds listed
above. The S drivers' object counts, summed with `numObjs` over the values of
the declarations each run added (after the timer stops), are the same in every
arm (13609, 14131, 14677).

| Case | Metric (ms) | A1 base | B1 head | B2 head | A2 base | Median A | Median B | B/A |
|---|---|---|---|---|---|---|---|---|
| K4 | type checking | 12100 | 9450 | 9420 | 9330 | 10715 | 9435 | 0.881 |
| L8 | total excl. import | 2005.7 | 1713.7 | 1724.9 | 1760.1 | 1882.9 | 1719.3 | 0.913 |
| L16 | total excl. import | 2705.0 | 2132.1 | 2114.9 | 2145.7 | 2425.3 | 2123.5 | 0.876 |
| L32 | total excl. import | 3705.5 | 3283.8 | 3235.0 | 3256.5 | 3481.0 | 3259.4 | 0.936 |
| S6 | build and check | 283.3 | 278.3 | 251.2 | 254.4 | 268.8 | 264.7 | 0.985 |
| S8 | build and check | 270.5 | 261.3 | 258.4 | 266.6 | 268.6 | 259.9 | 0.968 |
| S10 | build and check | 260.6 | 258.5 | 275.5 | 268.8 | 264.7 | 267.0 | 1.009 |

Process wall-clock seconds per run:

| Case | A1 base | B1 head | B2 head | A2 base |
|---|---|---|---|---|
| K4 | 30.366 | 26.255 | 26.067 | 25.966 |
| L8 | 19.844 | 16.490 | 16.595 | 16.659 |
| L16 | 18.326 | 16.957 | 16.666 | 16.974 |
| L32 | 22.770 | 18.281 | 17.898 | 17.949 |
| S6 | 16.015 | 16.103 | 15.562 | 15.436 |
| S8 | 15.907 | 15.945 | 15.643 | 15.454 |
| S10 | 15.949 | 15.548 | 15.479 | 15.472 |

The A1 arm, the first in the campaign, is slower across K4 and L than
every other arm, and A2 is within about 3% of both B arms, so the A medians
for those cases include the slow A1 run and overstate the gap. The only
ratio above 1, S10 at 1.009, is inside the spread of its own runs (258.5 to
275.5 ms). For reference, the json baseline
values are K4 9860, L8 1751.82, L16 2163.506, L32 3323.514, S6 253.80,
S8 257.09 and S10 264.98 ms. These come from a separate one-run campaign and
are not a comparison arm.

An earlier attempt at this campaign skipped the A1 and B1 arms because of a
driver-script error. Its B2 and A2 runs are kept with the raw data but are
not used above. The full campaign was then rerun unchanged except for the
script fix.
