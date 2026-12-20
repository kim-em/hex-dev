# Gathering after removing redundant deduplication on extension

**Measured.** The same full-gathering comparison as
[gather-bounded](../real-closure-gather-bounded/README.md), with the revised
cache (source `1fd702ccddff10bc4f48d0217b5fd3192ae06dce`) that maps retained
candidates once on extension without deduplicating the mapped list again.
Baseline: `eaf52227f509d9cf1550295268e0ef374730c4a8`.

**Inputs.** Identical to gather-bounded: positive roots of `X^d − p`, degree 2
with 2, 4, 6, 8 owners and degree 4 with 1, 2, 3, 4 owners.

**Drivers.** Both recorded heads ran with a locally modified
`bench/HexRealClosure/Bench.lean`; the drivers that ran are archived here as
`baseline-Bench.lean.txt` and `cached-Bench.lean.txt`.

**Command.** `hexrealclosure_bench gather-timing DEGREE OWNERS 1` per arm via
[measure.py.txt](measure.py.txt); two trial-major trials with adjacent AB/BA
arms on one leased CPU. All 32 samples are in [results.json](results.json),
provenance in [metadata.json](metadata.json).

**Result.** All eight revised family means remain slower than the baseline
(ratios 1.21 to 1.86), with the same direction in every adjacent pair. Every
semantic check passed.

**Disposition.** Removing the equality pass preserves results and does not
change the gather-bounded conclusion: on independent roots the cached search is
a documented overhead, justified by the shared-root case. This changes the
implementation, so it is not an unchanged rerun of gather-bounded.
