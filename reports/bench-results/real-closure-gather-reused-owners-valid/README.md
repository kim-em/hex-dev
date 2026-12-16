# Gathering when owners present the same selected root

**Measured.** Full gathering where every owner presents the same root, so the
cached selected-generator search can reuse it. Baseline
`eaf52227f509d9cf1550295268e0ef374730c4a8` against revised search/cache
`1fd702ccddff10bc4f48d0217b5fd3192ae06dce`. Both arms check each returned
owner's defining equation and positive embedding after timing; presentation
depth may differ between arms.

**Inputs.** Every owner selects the positive root of `X^d − 2` with lower bound
0 and distinct upper bounds `3 + i`, avoiding exact-context equality hits.
Degree 2 with 2, 4, 6, 8 owners; degree 4 with 1, 2, 3, 4 owners.

**Drivers.** Both recorded heads ran with a locally modified
`bench/HexRealClosure/Bench.lean`; the drivers that ran are archived here as
`baseline-Bench.lean.txt` and `cached-Bench.lean.txt`.

**Command.** `hexrealclosure_bench gather-reuse-timing DEGREE OWNERS 1` per arm
via [measure.py.txt](measure.py.txt); two trial-major trials with adjacent AB/BA
arms on one leased CPU. All 32 samples: [results.json](results.json); provenance:
[metadata.json](metadata.json).

**Result.** Cache/baseline mean ratios: degree 2 — 1.000, 0.172, 0.0048,
0.00010 for 2, 4, 6, 8 owners; degree 4 — 1.292, 1.148, 0.720, 0.240 for 1–4
owners. The degree-2 two-owner pair changes direction between trials.

**Disposition.** Supports retaining checked generator reuse. The one-owner
quartic case has no predecessor to reuse and pays the search overhead; the
two-owner quartic case reuses a root, but avoiding one extension did not repay
the overhead in these samples. The ratios do not separate image retention from avoided
extensions. Historical observations of the recorded sources.
