# Compiled MetiTarski functional runs

**Measured.** Whole-workload functional runs of the native complete-root API
and the canonical real-algebraic backend, with per-stage elapsed times. These
validate the workload; they are not a fixed trial-major comparison.

**Inputs.** The degree-15 MetiTarski polynomial from de Moura and Passmore,
CADE 2013, section 4, then `Y³ + x³ + 1` over its least real root `x`, selected
as the least of its three real roots. The independently checked interval
`(−1875/2048, −1875/4096)` is asserted only by the later flushed, build-bound
and snapshot runs.
[input-checks.json](input-checks.json) and
[workload-checks.json](workload-checks.json) retain the independent input checks.

**Command.** Each subdirectory's `metadata.json` records the exact command
that ran: `hexrealclosure_phase4 metitarski native` (or `trivial` for the
`trivial` run, `canonical` for the canonical build-bound run) under `taskset`
on one CPU, from the build tree, except `snapshot-native-7b63305`, which ran a
hashed copy. It also records source, binary hash, CPU, times and timeout;
`stdout.jsonl` and `stderr.log` hold the output, and build-bound runs keep
`build.log`. A new capture uses `python3 scripts/bench/real_closure_phase4.py
native|canonical NEW_OUTPUT_DIRECTORY`, which requires a clean checkout and an
output directory outside it, and executes a hashed snapshot.

**Result.**

| Run | Source | Outcome |
| --- | --- | --- |
| `native` | `b2cea573` | 5.52 s; first isolation 4.98 s (3 roots), second 0.150 s (1 root); checks pass |
| `trivial` | `b2cea573` | canonical backend reached the 1800 s cap; buffered stdout empty |
| `flushed-native-d84e506` | `d84e5061` | 5.47 s; first 4.94 s, construction 0.0037 s, second 0.149 s |
| `build-bound-native-91bcb67` | `91bcb671` | 7.08 s; first 6.51 s, construction 0.0040 s, second 0.160 s |
| `build-bound-canonical-91bcb67` | `91bcb671` | first isolation 40.26 s (3 roots); cap reached during construction of `x³ + 1` |
| `snapshot-native-7b63305` | `7b633059` | 5.47 s; all checks pass |

**Disposition.** Functional validation only. The original `native` and
`trivial` runs used binary `3edbc350…`; the flushed, build-bound and snapshot
runs share `d5b10c63…`, so their 5.47, 7.08 and 5.47 s spread is
variation between invocations of identical bytes; its cause was not isolated. The canonical timeouts are censored observations.
The build-bound canonical output localizes the unfinished work to construction
of `x³ + 1`; product-eliminant growth in generic real-algebraic multiplication
is a plausible mechanism, but the canonical arm was not profiled. No speedup is
quantified. Timing observations
of the second stage (not yet a qualifying scientific run) are in
[metitarski-scaling](../real-closure-metitarski-scaling/README.md). Details:
[the Phase 4 report](../../real-closure-phase4.md#compiled-metitarski-functional-validation).
