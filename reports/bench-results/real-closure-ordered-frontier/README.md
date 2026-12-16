# Real-closure ordered frontier and merged factor runs

The bisection frontier is one ordered list of open cells and cut points, so
completion emits each Yun factor's roots in increasing order. `Roots.roots?`
keeps one run per factor, plus a one-entry run for a restored zero root, and
merges the runs with `Root.mergeBy` instead of sorting their concatenation.
`Root.compare` compares a selected root with a monic linear head `X + c` as the
exact point `0 - c` when the other root's head is not monic linear.

Both measurements compare against `0744a8394`, which already has natural merge
sort (#11537) and root producer errors (#11547). Each runs six trial-major
blocks of adjacent Before/After arms, alternating AB/BA, with a 0.2 s floor per
arm on one leased CPU. Every arm completed. All observations are retained, and
nothing was rerun. The collector is `scripts/bench/real_closure_paired.py`.
Each `metadata.json` records the frozen binary hashes, the leased CPU and the
host load. The raw lean-bench exports record the launch checkout rather than
the binary sources.

## Merging only

[merge-only/metadata.json](merge-only/metadata.json): Before `0744a8394`,
After `58fca1068`, which has the ordered frontier and the direct merge but no
linear-point comparison.

| Registration | Before median ms | After median ms | Median adjacent After/Before ratio | After slower |
| --- | ---: | ---: | ---: | ---: |
| `runIsolation` | 0.475 | 0.470 | 0.989 | 2 of 6 |
| `runAssembly` | 0.359 | 0.350 | 0.982 | 2 of 6 |
| `runRoots` | 11.428 | 21.032 | 1.843 | 6 of 6 |
| `runNativeRoots` | 12.776 | 22.918 | 1.779 | 6 of 6 |
| `runMetiFirst` | 29.265 | 28.739 | 0.989 | 3 of 6 |

Merging the runs directly made `runRoots` and `runNativeRoots` slower. The
input `-3 X² (X² - 2)³ (X - 3)⁵` has the runs `[0]`, `[-√2, √2]` and `[3]`.
The root `3` is a descriptor with head `X - 3` on `(-8, 8)`, which overlaps
both quadratic intervals. In [merge-only/comparisons.txt](merge-only/comparisons.txt),
every pairwise `Root.compare` call on the assembled roots is timed separately.
That program is compiled against the After sources `58fca1068` with rational
coefficients and `Sturm.orderSign`. Each comparison of `±√2` with `3` takes
about 10 ms, through the common-product comparison. Every other comparison
takes under 0.12 ms. The merge compares `3` with both `-√2` and `√2`. The Before
time of about 11 ms is consistent with one such comparison, made by the old
natural merge sort over the old unordered concatenation.

## Merging with the linear-point comparison

[linear-point/metadata.json](linear-point/metadata.json): Before is
`0744a8394` with the `runRootsQuadratic` driver added (`ff58c9f2d`, a local
build tree). After is `255e22602`, also a local build tree. Its library
and bench Lean sources are identical to this change's except for one
`Root.pointOrder?` docstring. Only documentation files and these reports
differ otherwise.

| Registration | Before median ms | After median ms | Median adjacent After/Before ratio | After slower |
| --- | ---: | ---: | ---: | ---: |
| `runIsolation` | 0.448 | 0.449 | 1.002 | 3 of 6 |
| `runAssembly` | 0.334 | 0.330 | 0.992 | 2 of 6 |
| `runRoots` | 10.465 | 0.507 | 0.048 | 0 of 6 |
| `runRootsQuadratic` | 92.408 | 93.236 | 1.006 | 4 of 6 |
| `runNativeRoots` | 12.028 | 0.657 | 0.055 | 0 of 6 |
| `runMetiFirst` | 27.940 | 28.172 | 1.018 | 4 of 6 |

The rational root `3` is now ordered against `±√2` by the point/selected
policy, so `runRoots` and `runNativeRoots` make no common-product comparison.
`runRootsQuadratic` (`(X² - 2)(X² - 3)²(X² - 5)³`) has three runs of quadratic
descriptors and no linear factor. Its total root-operation time shows no
clear change, and neither do the isolation and assembly anchors. These registrations are fixed inputs
with a few roots and make no scaling claim. No declared complexity model covers
root ordering, so none changes.
