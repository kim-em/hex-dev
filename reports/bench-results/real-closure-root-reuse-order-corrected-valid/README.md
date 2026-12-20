# Constraint order in cached selected-root search

**Measured.** Time of three cached selected-root searches under two orders of
the same complete constraints: head/derivative/lower/upper versus
lower/upper/head/derivative. Descriptor validation and gathering are outside
timing; every arm returns no match.

**Inputs.** Owners select positive roots of `X^d − 2` and, for two owners,
`X^d − 3`; each query also requires a positive first derivative. Positive
candidates lie below, inside or above the query: quadratic `X² − 11` on
`(3,4)`, `X² − 6` on `(1,3)`, `X² − 1` on `(0,9/8)`; quartic `X⁴ − 17` on
`(2,3)`, `X⁴ − 6` on `(1,3)`, `X⁴ − 1` on `(0,9/8)`.

**Command.** `hexrealclosure_bench reuse-order DEGREE OWNERS CASE ARM 3` at
checkout head `269a7c5656edc8500a41ec736a4a277c40e708a5` with the modified
driver retained as [Bench.lean.txt](Bench.lean.txt) (executable SHA-256 in
[metadata.json](metadata.json)), via [measure.py.txt](measure.py.txt): two
trial-major trials of adjacent AB/BA arms on one leased CPU. All 48 samples:
[results.json](results.json).

**Result.** Bounds first is faster for every quartic case (bounds/head 0.21 to
0.57). Quadratic inside/above cases favor head first (1.29 to 1.93). The
one-owner quadratic below case changes direction with order. Full table:
[the root-reuse report](../../real-closure-root-reuse.md#constraint-order-experiment).

**Disposition.** Mixed results do not support a universal reorder; production
keeps head first. This is a focused order experiment, not a gathering
comparison. Historical observations of the recorded source.
