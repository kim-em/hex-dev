# Initial constraint-order runs (reversed bounds)

**Measured.** Time of one cached selected-root search under two constraint
orders: head/derivative first versus bounds first.

**Inputs.** One or two owners at degree 2 and 4, with queries placed only
below the cached candidates. The bounds arm visited the upper bound before the
lower. The exact driver is retained as [Bench.lean.txt](Bench.lean.txt).

**Command.** `hexrealclosure_bench reuse-order DEGREE OWNERS ARM 3` at source
`358a99fe1d431284bdbead812761bee26c53d55c` (native sources committed unchanged
as `915d37f6e88852bef34ce0b6aea3521ac7e603ad`), via [measure.py.txt](measure.py.txt):
trial-major adjacent AB/BA on one leased CPU. All 16 samples:
[results.json](results.json); sources: `*.lean.txt`,
[source-sha256.json](source-sha256.json).

**Result.** Retained samples for this specific schedule only.

**Disposition.** Superseded by
[root-reuse-order-corrected-valid](../real-closure-root-reuse-order-corrected-valid/README.md),
which checks lower before upper and covers candidates below, inside and above
the query. These samples cannot establish the behavior across candidate
locations.
