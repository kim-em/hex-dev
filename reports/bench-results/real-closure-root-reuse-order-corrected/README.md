# Rejected constraint-order run (invalid query)

**Measured.** Nothing was timed.

**Inputs.** The corrected order experiment's first input, with derivative index
zero in the query descriptor.

**Command.** `hexrealclosure_bench reuse-order 2 1 below head 3` at checkout head
`269a7c5656edc8500a41ec736a4a277c40e708a5` with the modified driver retained as
[Bench.lean.txt](Bench.lean.txt) (executable SHA-256 in
[metadata.json](metadata.json)); [results.json](results.json) retains the attempt.

**Result.** `root reuse order: query descriptor rejected` before timing.

**Disposition.** Input defect, corrected in
[root-reuse-order-corrected-valid](../real-closure-root-reuse-order-corrected-valid/README.md).
Retained as a failed attempt; it supplies no timing.
