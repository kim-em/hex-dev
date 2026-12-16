# Real-closure count transport across root cuts

A pending bisection cell now stores only its endpoints and its root count. The
frontier keeps one Sturm chain for the current head. A root cut deflates the
head, prepares one chain for the quotient, and transports every pending cell's
count unchanged: the removed root is not inside any pending cell, so the
quotient has the same roots there. Before this change, a root cut re-prepared
and recounted each of the `k` pending cells, plus the two new children, so it
built `2 + k` chains. It now builds one. Count-one cells are completed from the
frontier chain with `withEndpoints?`.

[metadata.json](metadata.json): Before `b3d13473e` is `d1836e5be` (the ordered
frontier, #11570) with the `runRootCuts` driver added, in a local build tree.
After `c9da9004a` is this change on top of `d1836e5be`, before both were
rebased onto a later `main`. The run uses six
trial-major blocks of adjacent Before/After arms, alternating AB/BA, with a
0.2 s floor per arm on one leased CPU. Every arm completed. All observations
are retained, and nothing was rerun. The collector is
`scripts/bench/real_closure_paired.py`. `metadata.json` records the frozen
binary hashes, the leased CPU and the host load. The raw lean-bench exports
record the launch checkout rather than the binary sources.

| Registration | Before median ms | After median ms | Median adjacent After/Before ratio | After slower |
| --- | ---: | ---: | ---: | ---: |
| `runRootCuts` | 9.220 | 3.063 | 0.332 | 0 of 6 |
| `runIsolation` | 0.445 | 0.451 | 1.012 | 6 of 6 |
| `runAssembly` | 0.331 | 0.329 | 1.004 | 3 of 6 |
| `runRoots` | 0.509 | 0.502 | 0.987 | 1 of 6 |
| `runNativeRoots` | 0.671 | 0.651 | 0.979 | 2 of 6 |
| `runMetiFirst` | 27.319 | 27.056 | 0.986 | 2 of 6 |

`runRootCuts` bisects `(X + 7)(X + 6)⋯(X - 7)` on `(-8, 8)`. All seven of
its nodes cut at a root, and the last six do so while other cells are
pending, so it exercises the transport path directly; it is about three
times faster. `runIsolation` is about 1.17% slower in the median (0.15% to
2.17% across the six blocks, slower in all of them). Completing a count-one
cell now rechecks its endpoint guards on the frontier chain with
`withEndpoints?`, evaluating the head at both endpoints, which the old cells
had already done when they were recounted. The other registrations show no clear
change. These are fixed inputs and make no scaling claim. No declared
complexity model covers frontier root cuts, so none changes.
