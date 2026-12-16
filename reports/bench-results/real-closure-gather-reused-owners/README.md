# Rejected first reused-owner setup

**Measured.** No timing sample was produced. This is the first attempt at the
[reused-owner gathering comparison](../real-closure-gather-reused-owners-valid/README.md).

**Inputs.** Positive root of `X^d − 2` in every owner, distinct upper bounds,
degrees 2 and 4.

**Drivers.** Both recorded heads had a locally modified
`bench/HexRealClosure/Bench.lean`, archived here as `baseline-Bench.lean.txt`
and `cached-Bench.lean.txt`; only the baseline driver was invoked.

**Command.** `hexrealclosure_bench gather-reuse-timing 2 2 3` (baseline arm)
via [measure.py.txt](measure.py.txt); [results.json](results.json) retains the
single attempt and [metadata.json](metadata.json) its provenance.

**Result.** The baseline's first input (two quadratic owners) entered the
timed loop, completed one gathering and then exited with `gather timing:
unexpected target root count` before emitting a sample: the driver required
both implementations to return one presentation level, which the baseline does
not promise.

**Disposition.** Driver defect, corrected. The valid run checks mathematical
owner values and allows either presentation depth. Retained as a failed attempt;
it supplies no timing.
