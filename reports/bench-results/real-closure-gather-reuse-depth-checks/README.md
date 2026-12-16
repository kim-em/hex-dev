# Untimed presentation-depth checks for gathering

**Measured.** No timing. Presentation depth of the gathered target and every
owner-value check, for the input families of
[reused-owners-valid](../real-closure-gather-reused-owners-valid/README.md).

**Inputs.** Positive root of `X^d − 2` per owner with distinct upper bounds;
degree 2 with 2, 4, 6, 8 owners and degree 4 with 1–4 owners, in both the
baseline and the cached arm.

**Drivers.** Both recorded heads ran with a locally modified
`bench/HexRealClosure/Bench.lean`; the drivers that ran are archived here as
`baseline-Bench.lean.txt` and `cached-Bench.lean.txt`.

**Command.** `hexrealclosure_bench gather-reuse-check DEGREE OWNERS` in each
arm's checkout, via [check.py.txt](check.py.txt). Build logs
(`baseline-build.log`, `cached-build.log`), per-case logs and
[results.json](results.json) are retained with source and executable hashes.

**Result.** All 16 cases pass every owner-value check. Each cached case returns
depth one; each baseline case returns depth equal to the owner count.

**Disposition.** Confirms that reuse occurred in every multi-owner family of the
timed comparison. Correctness evidence only; no performance verdict.
