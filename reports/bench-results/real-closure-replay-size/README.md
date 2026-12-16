# Selected-sign certificate graph sizes

**Measured.** Exact sizes and counts, no timing: DAG nodes, edges, expanded
tree occurrences, native codec bytes, compact graph bytes, unique and unshared
node payload bytes, and input rational leaves and bits for one joint
selected-sign certificate.

**Inputs.** `α₁ = √2` and `α₂ = √α₁`, each selected in `(1,2)`. At each depth,
`n = 1, 2, 4, 8, 16, 32` queries, either repeated (`X − 1`) or distinct
(`X − i`, `0 ≤ i < n`). The certificate is built by `Descriptor.buildSigns`,
encoded by `Dag.encode` and checked by `Dag.decodeSigns`.

**Command.** As recorded in [manifest.json](manifest.json):
`lake --rehash build hexrealclosure_replay_size`, then
`env LEAN_ABORT_ON_PANIC=1 .lake/build/bin/hexrealclosure_replay_size > OUT.jsonl`
and `python3 scripts/oracle/real_closure_replay_size.py OUT.jsonl`; the retained
`OUT.jsonl` is `conformance-fixtures/HexRealClosure/replay-size.jsonl`.
The manifest binds driver, oracle, fixture, analysis and binary by SHA-256.
CI reproduces the fixture and runs the oracle with mutation tests.

**Result.** All 24 rows are in [analysis.json](analysis.json). Tree
occurrences are `2n − 1` in both families. Repeated queries share subtrees:
`1 + log₂ n` nodes and `2 log₂ n` edges. Distinct queries give `2n − 1` nodes
and `2n − 2` edges. At `n = 32`, unique payload bytes are 8,530 (depth 1) and
12,701 (depth 2) for repeated queries against 81,133 and 120,267 unshared.

**Disposition.** Exact counts consistent with the balanced producer's
recurrences `T(2m) = 1 + 2T(m)` and, with sharing, `D(2m) = 1 + D(m)`; see
[the size report](../../real-closure-replay-size.md). This is a size
observation only. It does not measure replay time, the replay-time recurrence
or a level with child certificates, which remain open.
