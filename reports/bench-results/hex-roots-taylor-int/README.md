# Integer-scaled Taylor shift and coarse `k = 0` discard

The measurements behind
[hex-roots-performance.md § Integer-scaled Taylor shift and coarse k = 0 discard](../../hex-roots-performance.md#integer-scaled-taylor-shift-and-coarse-k--0-discard).

`paired.json` holds two adjacent rounds, the first ordered A/B and the second
B/A, pinned to one leased CPU. A is the Fujiwara/coarse-filter branch and B adds
this change. Each polynomial row is one `ZPoly.isolateComplexRoots?` call to
`separationDepth`, in ms (`null` marks the 400 s timeout). Fixed
`hexroots_bench` rows are medians of the declared repeats. `isolateall_rerun`
is the one unchanged rerun of the inconclusive `runIsolateAll` pair.
`phase_profile_ms` is a single instrumented run of B, giving the time and
call count per phase.
