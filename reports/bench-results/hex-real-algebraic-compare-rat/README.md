# `compareRat` against comparison with `ofRat`

Paired measurement of `RealAlgebraicNumber.compareRat a q` against
`compare a (ofRat q)`, and of `Coverings.Cert.bracket` (which now uses
`ltRat`/`gtRat`) against its previous form, which built `ofRat` for both dyadic
endpoints at every precision.

## Protocol

- Source: [`CompareRatBench.lean.txt`](CompareRatBench.lean.txt), compiled as a
  temporary `lean_exe` on top of the branch (base `04d851bef`, Lean
  4.37.0-rc2). Both arms are in one binary: the old arm is a verbatim copy of
  the previous `bracket` and the expression `compare a (ofRat q)`.
- Inputs pass through an `IO.Ref`, so no timed call is a closed term.
- Values: the 8 real roots of `(x²-2)(x²-3)(x²-5)(x²-7)`, the 4 real roots of
  the Mignotte-type `x⁸ - 131072x² + 1024x - 2` (two within `2⁻³⁵` of
  `1/256`), and the 3 roots of `x³ - 3x - 1`. The rationals are the
  `isolatingBox` endpoints of those values at precisions 8, 16, 32, 64 (and 128
  for the cubic): these are the rationals `bracket` generates.
- `compare/*` sweeps every value against every rational of its case;
  `bracket/*` brackets every root against the other roots of its case (fuel 64,
  start precision 8).
- Schedule: 10 repetitions, alternating `AB`/`BA` arm order per repetition,
  on one leased core of the shared build host. Each arm's result count is
  compared and the binary exits nonzero on any disagreement; all agreed.
- Binary SHA-256: `4e585cc506e9ad2f3e71d21754bde521f80fb7da9d00b7aaf782aa76692a89af`.
- Raw records: [`results.tsv`](results.tsv).

## Results

Medians over all 10 repetitions; the ratios are old/new medians within each
arm order.

| Workload | old (ms) | new (ms) | old/new, AB | old/new, BA |
| --- | ---: | ---: | ---: | ---: |
| `compare/quad-endpoints` | 76.319 | 1.352 | 56.7 | 56.4 |
| `compare/mignotte-endpoints` | 39.051 | 0.117 | 349.3 | 322.6 |
| `compare/cubic-endpoints` | 18.185 | 1.458 | 12.7 | 12.3 |
| `bracket/quads` | 1.739 | 0.162 | 11.1 | 10.3 |
| `bracket/mignotte` | 6.578 | 0.106 | 64.3 | 62.0 |
| `bracket/cubic` | 0.667 | 0.063 | 11.1 | 9.9 |

Every workload is faster in both orders. The old arm's cost is building
`ofRat q`: an irreducibility check and isolation of the linear polynomial,
followed by a comparison of two algebraic numbers. `compareRat` only probes the
stored isolating square of `a`, refining it when `q` lies inside.
