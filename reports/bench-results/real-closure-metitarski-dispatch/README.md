# MetiTarski second stage: representative observations

The input, timed boundary, functional checks and FLINT oracle are those of the
[degree-ladder protocol](../real-closure-metitarski-scaling/README.md):
complete native roots of `Yⁿ + α³ + 1` for `n = 3, 5, 7, 9` in the fixed
degree-15 field `ℚ(α)`, where α is the least real root of the CADE 2013
section 4 polynomial. Degree three is the original second-stage input; the
other degrees are a derived family.

## Claim

The registration makes no timing-scaling claim. Its formula `n` is the
degree-linear part of the count of `ℚ(α)` sign calls, an operation count with
a descriptive fitted verdict, following the representative-observation rule of
[Choosing the complexity claim](../../../SPEC/benchmarking.md#choosing-the-complexity-claim).
It replaces the earlier `n³` registration, which was neither derived nor
cited. That registration, its capture and its `inconclusive` verdict are
retained unchanged in the [earlier capture](../real-closure-metitarski-scaling-14b03f/README.md).

At these sizes the cost is dominated by a fixed number of full sign
determinations over the degree-15 head of `ℚ(α)`. The per-degree work adds a
small term on top of it.

## Source operation bound

This accounting reads the current source. It is not instrumented here.

- Addition, subtraction, negation, multiplication and nonzero inversion in
  `ℚ(α)` pack their result through `Element.ofPoly`
  (`HexRealClosure/Algebraic.lean`), which zero-tests it with
  `Algebraic.Context.signPoly` and caches the sign. Inverting the stored zero,
  cached sign reads and structural zero checks bypass `signPoly`. A query of
  size at most one after `Context.queryPoly` is a rational sign. Linear queries can use the
  descriptor endpoints. Other queries in this count-one context run one
  prepared Sturm query (`Context.singleSign?`), which builds the signed
  remainder chain of the degree-15 head and `q·head′`. Only these are full
  sign determinations.
- With `c = α³ + 1`, `p = Yⁿ + c` has `p′ = nYⁿ⁻¹` and `p − (Y/n)p′ = c`. The
  initial gcd and the query-one signed chain have nonzero degrees `n, n−1, 0`.
  Yun then takes `gcd(p, 0)`, emits `p` at multiplicity one and stops.
  `Bounds.find?` takes absolute values of the `n` lower coefficients and tests
  the first candidate 2, which passes because `0 < c < 1`. The count-one cell
  `(−2, 2)` needs no split and completes with an empty derivative-query list
  (`Isolation.completeCell`), with endpoint evaluations by Horner's rule.
  `Sturm.normalize` replaces the constant chain entry by the literal `±1`, so
  the terminal pseudo-division raises a rational unit to a degree-dependent
  power.
- Inside `roots?`, the producer replays its query certificate and constructs
  the descriptor (`SignDet.buildPrepared`, `Descriptor.ofReplay?`), repeating
  a bounded number of these checks. Native materialization of the root
  (`Tower.Context.adjoin?`) encodes the descriptor and its replay graph with
  `rootData`, a traversal whose size is linear in `n` (descriptor bytes 980 to
  1,142 over the ladder), then
  prepares the child domain again and signs its linear generator. All of this
  is inside the timer. The external functional and oracle validation is
  outside it.
- Every coefficient of `p` other than `c` is rational, and so are the
  coefficients these steps derive from them: `n`, `1/n`, the powers of `2` at
  the endpoints and the normalized unit chain entries. Their arithmetic and zero tests are `O(n)` rational
  operations per step on operands of `O(n)` bits, through `2ⁿ`. This is the
  degree-linear part of the count.
- `c` and the values derived from it enter each step a bounded number of times,
  independent of `n`. Examples are the last Horner step at each endpoint
  (Horner adds `c` only in its final iteration), the remainder and its
  normalization, the bound test `1 − c`, and the bounded replay and
  materialization checks. These give the
  full sign determinations. Their number does not grow with `n`. Their
  operands carry the `O(n)`-bit rationals above.

The bound is therefore a fixed number of degree-15 sign determinations on
operands of `O(n)` bits, plus `O(n)` rational operations on `O(n)`-bit
operands. The bound gives no numerical wall-time threshold: operand sizes
can vary within the fixed number of full sign determinations.

Two observations support this. The
[retained counters](../real-closure-metitarski-counts/README.md) at source
`bff9b56` are historical corroboration. They show constant gcd, Yun,
signed-chain and BKR entries, and `ℚ(α)` sign-dispatch entries that rise by
about 257 per unit of degree, from 935 to 2,477. They count selected dispatch
entries under a different boundary and ABI, so the formula `n` names the
degree-linear component and those totals do not calibrate it. Their
instrumentation is pinned to the Lean 4.35.0-rc3 ABI, so this capture does not
repeat them. The stack samples
below locate the sampled child activity in prepared Sturm queries at both
degrees.

## Protocol

The capture follows the earlier protocol with the ordinary signal floor
(multiplier 10) and a 2-second inner-batch target, instead of multiplier 1 and
0.5 seconds. The source is committed and clean; the driver snapshots both
executables, leases one CPU and pins the parent and all children to it, checks
every functional rung against the committed fixture and the FLINT oracle, then
runs six fixed trial-major rounds over `3, 5, 7, 9`. Every attempt is retained.
Home-directory paths and the host name in `manifest.json` were replaced with
`scripts/bench/neutral.py` after capture. The manifest is excluded from its
own artifact digests, and it retains the capture's `/var/tmp` paths.

## Disposition

All 24 attempts completed above the ordinary signal floor. Medians run from
73.0 ms at degree 3 to 75.3 ms at degree 9. Peak resident memory is 76,008 to
76,980 KiB at every point. The descriptive verdict is `inconclusive` against
the sign-dispatch count, as expected for a count that is not a wall-time model.
The medians differ by about 3% across the ladder, with overlapping trial
ranges, while the degree-linear part of the count triples. At these sizes this
is consistent with the fixed number of prepared Sturm queries over the
degree-15 head dominating, with the degree-dependent rational work adding a
small term. The observations establish no scaling law and no numerical bound
check.

## Attribution

Thread stacks sampled from the measuring child at degrees 3 and 9 (see
[attribution](attribution/README.md)) place nearly all sampled child activity,
including setup, warm-up and autotuning probes, in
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
