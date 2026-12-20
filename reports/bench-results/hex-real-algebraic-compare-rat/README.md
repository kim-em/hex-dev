# `compareRat` against comparison with `ofRat`

Paired measurement of `RealAlgebraicNumber.compareRat a q` against
`compare a (ofRat q)`, and of `Coverings.Cert.bracket` (which now uses
`ltRat`/`gtRat`) against its previous form, which built `ofRat` for both dyadic
endpoints at every precision.

## Protocol

- Source: [`CompareRatBench.lean.txt`](CompareRatBench.lean.txt), compiled as a
  temporary `lean_exe` on top of the branch (base `bd8f336a5`, Lean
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
- Before timing, the binary checks every input outside the timed region: each
  `compareRat a q` equals `compare a (ofRat q)` (730 pairs), each new bracket
  equals the old one (15 brackets), and it counts the pairs on which
  `compareRat` takes its `ofRat` fallback. All agreed, with 0 fallbacks; the
  `verify` lines head [`results.tsv`](results.tsv).
- Schedule: 10 repetitions, alternating `AB`/`BA` arm order per repetition,
  on one leased core of the shared build host.
- Binary SHA-256: `d70af76e16c2c51c93a4fd16c207570b2500127e868f5ae3c22037321f78de71`.

## Results

Medians over all 10 repetitions; the ratios are old/new medians within each
arm order.

| Workload | old (ms) | new (ms) | old/new, AB | old/new, BA |
| --- | ---: | ---: | ---: | ---: |
| `compare/quad-endpoints` | 75.009 | 1.306 | 57.5 | 57.4 |
| `compare/mignotte-endpoints` | 38.253 | 0.114 | 349.7 | 324.3 |
| `compare/cubic-endpoints` | 17.843 | 1.415 | 12.9 | 12.5 |
| `bracket/quads` | 1.716 | 0.160 | 11.0 | 10.3 |
| `bracket/mignotte` | 6.468 | 0.105 | 63.3 | 61.1 |
| `bracket/cubic` | 0.652 | 0.063 | 11.0 | 9.8 |

Every workload is faster in both orders. The old arm constructs `ofRat q` for
each comparison and then compares two algebraic numbers. On these inputs
`compareRat` never reaches its fallback: it probes the stored isolating square
of `a` and refines it when `q` lies inside. The timings measure the whole
change, construction and comparison together.
