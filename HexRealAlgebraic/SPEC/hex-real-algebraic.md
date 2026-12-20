# hex-real-algebraic

The computational library and its theory companion share the
[ordered real algebraic number specification](../../SPEC/Libraries/hex-real-algebraic.md).
All arithmetic, comparison, root finding, rounding, approximation, rational
recognition, and checked construction belong to this Mathlib-free library.
The [readiness audit](../../reports/real-closure-prerequisites.md) records the
implemented surface and its companion proofs. The
[performance report](../../reports/hex-real-algebraic-performance.md) records
coverage decisions, source-scoped observations and supported limits. The forward comparison strategies
are future work of their owners, as the shared SPEC states.

## Headline correctness theorem

`Hex.RealAlgebraicPoly.roots_spec` is the bridge headline for the implemented
root driver. It combines universal roots exactly for zero, real-root
completeness, executable membership, strict ordering and positive exact
multiplicities. The
[companion contract](../../HexRealAlgebraicTheory/SPEC/hex-real-algebraic-theory.md#headline-correctness-theorem)
also identifies the independently required scalar and representation contracts,
including the implemented comparison API. The forward comparison extension
remains excluded; the separate compiled evidence is recorded in the performance
report.

## Canonical arithmetic

Arithmetic delegates to canonical `AlgebraicNumber` arithmetic and checks
reality once on the result. Its exactification step rejects every proper factor
of the eliminant that the `T₀` test certifies root-free on the selected root's
disc before isolating that factor (see
[hex-number-field](../../HexNumberField/SPEC/hex-number-field.md)). A sum that
cancels to a rational therefore avoids isolating the eliminant's large
irreducible factor. `runCancellingAdd` in `bench/HexRealAlgebraic/Bench.lean`
is the regression case: with `r` the real root of `X^5 - X - 1`, it computes
`(-1 + -r) + r^5 = 0`, whose square-free eliminant lists a degree-20 factor
before `X`.

## Shared comparison and complex norm operations

Real order inherits the stored-interval and bounded adaptive refinement paths
of `AlgebraicNumber.realCompare`; the exact comparison theorem is unchanged.
`compareRat a q` compares with a rational: it decides a rational `a` exactly,
otherwise probes the stored isolating square against `q` and refines it along
targets up to one more than the separation precision of `a.p` times the linear
factor of `q`. Only if a refinement fails or the targets run out does it
construct `ofRat q` and return `compare a (ofRat q)`. `ltRat` and
`gtRat` are its Boolean wrappers; `compareRat_eq`, `ltRat_iff` and `gtRat_iff`
identify them with the order on `ofRat q`.
The square-root API shares the optimized complex square-root selector while
retaining negative-input rejection and its nonnegative real result.
Lazy-root conversion rejects nonreal refined isolations before canonical
exactification. `ofRoot?_eq` proves equality with the original conversion;
real-root filtering retains exactly the same canonical values and multiplicities.
`AlgebraicNumber.normSq` and `AlgebraicNumber.abs` belong here and return
`RealAlgebraicNumber`, as do `re` and `im`. Their companion identifies them
with the complex squared norm and norm and proves nonnegativity, zero
characterizations, conjugation invariance, multiplicativity, and the square
identity. Computational number fields never import their real subtype.

## Interruption points

`ZPoly.realAlgebraicRootsM tick p` (`HexRealAlgebraic/Ticked.lean`) returns
`ZPoly.realAlgebraicRoots p` together with the equation that identifies the two.
It isolates through `ZPoly.algebraicRootsM?` from hex-number-field. A tick
precedes the reality filter and the final sort, and each runs with no tick
inside it. The compiled
covering search isolates the real roots of each factor through it.

Phase attestation is recorded in `libraries.yml`; the readiness audit gives
the conformance/correctness evidence and remaining requirements.
