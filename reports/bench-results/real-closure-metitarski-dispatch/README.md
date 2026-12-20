# MetiTarski second stage: representative observations

The input, timed boundary, functional checks and FLINT oracle are those of the
[degree-ladder protocol](../real-closure-metitarski-scaling/README.md):
complete native roots of `Yⁿ + α³ + 1` for `n = 3, 5, 7, 9` in the fixed
degree-15 field `ℚ(α)`, where α is the least real root of the CADE 2013
section 4 polynomial. Degree three is the original second-stage input; the
other degrees are a derived family.

## Claim

The registration makes no timing-scaling claim. Its formula `n` is the
degree-linear count of `ℚ(α)` sign dispatches, an operation count with a
descriptive fitted verdict, following the representative-observation rule of
[Choosing the complexity claim](../../../SPEC/benchmarking.md#choosing-the-complexity-claim).
It replaces the earlier `n³` registration, which was neither derived nor
cited. That registration, its capture and its `inconclusive` verdict are
retained unchanged in the [earlier capture](../real-closure-metitarski-scaling-14b03f/README.md).

Source operation bound. With `c = α³ + 1`, `p = Yⁿ + c` has
`p′ = nYⁿ⁻¹` and `p − (Y/n)p′ = c`, so the Euclidean, Yun and signed
remainder chains have the degree pattern `n, n−1, 0` at every rung, and each
step handles at most `n + 1` coefficients of `ℚ(α)`. The first root bound is
2 and the odd binomial has one root in `(−2, 2)`, so no bisection runs. The
[retained counters](../real-closure-metitarski-counts/README.md), at source
`bff9b56`, show constant gcd, chain, Yun and BKR entries and a degree-linear
count of `ℚ(α)` sign dispatches. A sign of `q(α)` builds a signed remainder chain of the fixed
degree-15 head and `q`. The variable costs are therefore the number of these
signs, linear in `n`, and their rational operand sizes, which grow by `O(n)`
bits through `2ⁿ` at the root bound. Growth beyond `O(n)` signs, each on
`O(n)`-bit operands of the fixed degree-15 chain, would be a finding.

The count is not a wall-time model. It mixes constant-dispatch signs, such as
those of zero and rational coefficients, with full degree-15 sign
determinations of much larger cost.

## Protocol

The capture follows the earlier protocol with the ordinary signal floor
(multiplier 10) and a 2-second inner-batch target, instead of multiplier 1 and
0.5 seconds. The source is committed and clean; the driver snapshots both
executables, leases one CPU and pins the parent and all children to it, checks
every functional rung against the committed fixture and the FLINT oracle, then
runs six fixed trial-major rounds over `3, 5, 7, 9`. Every attempt is retained.
Paths and the host name in `manifest.json` were replaced by neutral labels with
`scripts/bench/neutral.py` after capture; the manifest is excluded from its own
artifact digests.

## Disposition

All 24 attempts completed above the ordinary signal floor. Medians run from
73.0 ms at degree 3 to 75.3 ms at degree 9, and peak resident memory stays
between 76.0 and 76.9 MB at every point. The descriptive verdict is
`inconclusive` against the sign-dispatch count, as expected for a count that
is not a wall-time model. Time grows by about 3% over the ladder while the
count triples. Growth is within the source operation bound above, and no
finding remains. The observations establish no scaling law.

## Attribution

Thread stacks sampled from the measuring child at degrees 3 and 9 (see
[attribution](attribution/README.md)) place the timed work in
`Algebraic.Context.signPoly`, through `Sturm.queryPrepared` and
`SignedRemainderChain.build`: signs of `ℚ(α)` elements over the degree-15
head.

<!-- metitarski-results -->
## Retained results

Measured source: `28a7b02c0faf04b5d0472f4a07cd7afebf190ca4`.

Completed samples: 24 of 24 attempts.

| Degree | Completed trials | Median ms | Range ms | Median ms / n | Head bytes | Descriptor bytes |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 6 | 73.007 | 70.754–76.950 | 24.336 | 59 | 980 |
| 5 | 6 | 74.623 | 72.057–79.156 | 14.925 | 65 | 1034 |
| 7 | 6 | 74.626 | 72.574–77.285 | 10.661 | 71 | 1088 |
| 9 | 6 | 75.265 | 74.310–77.908 | 8.363 | 77 | 1142 |

Harness verdict: `inconclusive`; slope: `-0.973986`; leading points dropped: `0`.

The ranges and medians use every completed trial. The raw export retains each
batch duration, repeat count, signal-floor flag and failure status; the derived
analysis retains them by degree. The harness verdict is reported separately
from these descriptive observations. This finite ladder does not establish
asymptotic complexity or acceptance of the other Phase 4 families.
<!-- /metitarski-results -->

[Raw capture and source snapshots](../real-closure-metitarski-dispatch-28a7b0/README.md).
