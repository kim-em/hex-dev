# Compiled MetiTarski functional runs

**Measured.** Whole-workload functional runs of the native complete-root API
and the canonical real-algebraic backend, with per-stage elapsed times. These
validate the workload; they are not a fixed trial-major comparison.

**Inputs.** The degree-15 MetiTarski polynomial from de Moura and Passmore,
CADE 2013, section 4, then `Y³ + x³ + 1` over its least real root `x`, selected
by the independently checked interval `(−1875/2048, −1875/4096)`.
[input-checks.json](input-checks.json) and
[workload-checks.json](workload-checks.json) retain the independent input checks.

**Command.** `python3 scripts/bench/real_closure_phase4.py native|canonical
OUTPUT_DIRECTORY` (clean checkout; builds `hexrealclosure_phase4`, snapshots and
hashes the binary, runs `hexrealclosure_phase4 metitarski native|canonical` on
one leased CPU). Each subdirectory holds `metadata.json` (source, binary hash,
CPU, times, timeout), `stdout.jsonl` and `stderr.log`; build-bound runs also
keep `build.log`.

**Result.**

| Run | Source | Outcome |
| --- | --- | --- |
| `native` | `b2cea573` | 5.52 s; first isolation 4.98 s (3 roots), second 0.150 s (1 root); checks pass |
| `trivial` | `b2cea573` | canonical backend reached the 1800 s cap; buffered stdout empty |
| `flushed-native-d84e506` | `d84e5061` | 5.47 s; first 4.94 s, construction 0.0037 s, second 0.149 s |
| `build-bound-native-91bcb67` | `91bcb671` | 7.08 s; first 6.51 s, construction 0.0040 s, second 0.160 s |
| `build-bound-canonical-91bcb67` | `91bcb671` | first isolation 40.26 s (3 roots); cap reached during construction of `x³ + 1` |
| `snapshot-native-7b63305` | `7b633059` | 5.47 s; all checks pass |

**Disposition.** Functional validation only. The native runs share one binary,
so their spread is host variation. The canonical backend's timeout is a
censored observation: generic real-algebraic multiplication of degree-15
operands builds large product eliminants before exactification, whereas native
construction reduces inside `ℚ(x)`. No speedup is quantified. Scientific timing
of the second stage is in
[metitarski-scaling](../real-closure-metitarski-scaling/README.md). Details:
[the Phase 4 report](../../real-closure-phase4.md#compiled-metitarski-functional-validation).
