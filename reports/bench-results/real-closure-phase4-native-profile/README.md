# Preliminary native MetiTarski profile

One whole-process profile of the compiled native MetiTarski run at
source `b2cea573a7`, 99 Hz `cycles:u` with 8192-byte DWARF stacks.
`metadata.json` records the command, binary and raw-profile SHA-256;
`report.txt`, `report-flat.txt` and `leaf-categories.json` are the reports.

**Disposition.** Diagnostic only, with no timing or attribution claim: the
retained leaf categories assign 53.72% of 539 samples to GMP arithmetic and
30.50% to allocation, and stack unwinding recovered no reliable inclusive Hex
callers. The run's first-stage cost is absent from the
[run measured at `e540048f0a`](../real-closure-metitarski-kernels/current-e540048f/README.md).
Details: [Phase-4 report](../../real-closure-phase4.md#preliminary-native-profile).
