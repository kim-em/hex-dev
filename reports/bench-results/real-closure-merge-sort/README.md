# Real-closure root ordering by natural merge sort

`Isolation.Root.sortBy`, `Tower.Root.sort` and `Sample.boundaries` now order
roots with `Merge.sort`: maximal ascending runs are detected with `N - 1`
comparisons and merged in a balanced tree with at most `N ⌈log₂ k⌉` further
comparisons for `k` runs, replacing quadratic insertion. The comparator, the
duplicate policy for isolation (`.system` diagnostic) and the returned order
are unchanged; towers and samples retain the first rather than the last handle
of each group of equal roots.

## Measurements

[metadata.json](metadata.json) records the compiled sources (`7b8130ee6`
Before, `837c76406` After), frozen binary hashes, the leased CPU and host load.
Six trial-major blocks run adjacent Before/After arms in alternating AB/BA
order with a 0.2 s floor per arm. All 60 arms completed; every observation is
retained and there was no rerun. The raw lean-bench exports record the
launch checkout (the After commit with the uncommitted collector), not the
binary sources; `metadata.json` supplies the build revisions of the frozen
binaries. The branch was later rebased onto a main that changes no
real-closure or bench source. The collector is
`scripts/bench/real_closure_paired.py`; it pairs arms by trial.

| Registration | Before median ms | After median ms | Median adjacent After/Before ratio | After slower |
| --- | ---: | ---: | ---: | ---: |
| `runIsolation` | 0.443 | 0.442 | 0.994 | 2 of 6 |
| `runAssembly` | 0.331 | 0.328 | 0.995 | 2 of 6 |
| `runRoots` | 10.382 | 10.466 | 0.996 | 3 of 6 |
| `runNativeRoots` | 11.458 | 11.781 | 1.022 | 5 of 6 |
| `runMetiFirst` | 27.454 | 27.126 | 0.983 | 2 of 6 |

These registrations are fixed inputs with a handful of roots. There is no
clear overall change on them; `runNativeRoots` is a median 2.2% slower and
slower in five of six pairs. No declared complexity model covers root
ordering, so none changes. The asymptotic gain applies to root lists with many
entries, which these registrations do not exercise.
