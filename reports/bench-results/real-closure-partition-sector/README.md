# Real-closure shared partition: dedupe before collection

`Sample.partition` now orders and deduplicates the root handles with
`Root.sort` before collecting them into one shared context, rather than
collecting every handle and then deduplicating the collected values.
`Partition.sector?` and `Partition.sectorBetween?` now select one sector's
endpoints before computing its sample.

Both runs use the `runPartitionSector` driver. It partitions a fixed family,
then requests one bounded sector by index and the left ray by its boundary.
Before is `origin/main` `e36a145a1` with the driver added, in a local build
tree. After is this change with the same driver. Each run uses six
trial-major blocks of adjacent Before/After arms, alternating AB/BA, with a
0.2 s floor per arm on one leased CPU. Every arm completed. All observations
are retained, and nothing was rerun. The collector is
`scripts/bench/real_closure_paired.py`. Each `metadata.json` records the
frozen binary hashes, the leased CPU and the host load. The raw lean-bench
exports record the launch checkout rather than the binary sources.

## Shared and distinct roots

[shared-roots/metadata.json](shared-roots/metadata.json): the family
`X² - 2`, `(X² - 2)(X² - 3)` has six root handles and four distinct roots.
Before `e54295c68`, After `930e435d7`.

| Registration | Before median ms | After median ms | Median adjacent After/Before ratio | After slower |
| --- | ---: | ---: | ---: | ---: |
| `runPartitionSector` | 502.411 | 69.452 | 0.136 | 0 of 6 |
| `runIsolation` | 0.444 | 0.442 | 0.998 | 3 of 6 |
| `runAssembly` | 0.318 | 0.316 | 0.991 | 1 of 6 |
| `runRoots` | 10.561 | 10.340 | 0.995 | 0 of 6 |

The full `runPartitionSector` call is about seven times faster. `±√2` reach
the old collection twice, with defining polynomials `X² - 2` and
`(X² - 2)(X² - 3)`. The new partition collects each of the four distinct
roots once.

## Repeated roots of one factor

[repeated-roots/metadata.json](repeated-roots/metadata.json): an earlier
driver version over the family `X² - 2`, `(X² - 2)²` (four handles, two
distinct roots), with the bounded sector at index 1. Before `b2e8492d9` and
After `31af934ed` are local build trees with that driver.

| Registration | Before median ms | After median ms | Median adjacent After/Before ratio | After slower |
| --- | ---: | ---: | ---: | ---: |
| `runPartitionSector` | 9.349 | 9.104 | 0.976 | 2 of 6 |
| `runIsolation` | 0.444 | 0.434 | 0.977 | 0 of 6 |
| `runAssembly` | 0.322 | 0.321 | 0.983 | 2 of 6 |
| `runRoots` | 10.671 | 10.236 | 0.956 | 0 of 6 |

The full call shows no clear change for this family. Both arms differ in
deduplication and in sector selection together, so this run does not
isolate the cost of selecting one sector before sampling.
The other anchors show no clear change in either run. These are fixed inputs
and make no scaling claim. No declared complexity model covers the shared
partition, so none changes.
