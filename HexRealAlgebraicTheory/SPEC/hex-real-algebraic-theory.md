# hex-real-algebraic-theory

The companion shares the
[ordered real algebraic number specification](../../SPEC/Libraries/hex-real-algebraic.md)
with the computational library. It proves closure, arithmetic and order
correspondence, root completeness and multiplicities, rounding, approximation,
rational recognition, and real-closedness. Its semantic maps and polynomial
views are noncomputable; its field and order dictionaries explicitly retain
the computational library's executable data. The proof-only `Laws` witness
supplies the conditional core dictionaries without introducing a new algorithm.

Conformance fixtures and any performance measurements belong to
`HexRealAlgebraic`. This companion has no separate oracle, benchmark, checker,
reifier, or proof-generation interface. Its regression modules check theorems,
axiom dependencies, and dictionary coherence during compilation.
`lake build HexRealAlgebraicTheoryTests` builds those ordinary-kernel guards
from `HexRealAlgebraicTheory/Tests.lean`. Phase eligibility follows the core's
direct dependencies and attestation in `libraries.yml`; it does not require
a separate timing report for this theorem-only companion.

## Headline correctness theorem

`Hex.RealAlgebraicPoly.roots_spec` in `Roots.lean` states the end-to-end
postcondition of the implemented real polynomial root driver. Its clauses are:

- The universal root set is returned exactly for the zero polynomial.
- Semantic membership is equivalent to polynomial evaluation being zero for
  every real value, including values not supplied as executable inputs.
- Executable membership agrees with evaluation at a real algebraic number.
- The finite root view is strictly increasing, hence has no duplicate values.
- Each finite entry carries its exact positive polynomial root multiplicity.

The existing completeness, zero-polynomial, sorting, membership and multiplicity
theorems compose into this result. `HexRealAlgebraicTheoryTests` checks its
ordinary-kernel axiom dependencies. Scalar arithmetic/order laws and dictionary
coherence, implemented `compare_eq`, checked constructors, rational recognition,
rounding, approximation, square roots, Repr and integer-root correspondence
remain independently required public contracts: the root driver does not
expose those operations. Their named correspondence theorems and axiom guards
remain part of the readiness audit. The excluded forward comparison extension
below is not included in this headline or the shipped attestation.

`RealAlgebraicNumber.ofRoot?_eq` identifies early rejection using the stored
refined isolation with canonical exactification followed by the reality check.
Its ordinary-kernel guard protects the complete equality, including nonreal
inputs; the root completeness and multiplicity results reuse that equality.

This theorem builds in the ordinary companion target. Its ordinary-kernel
correctness and axiom checks are recorded in the
[readiness audit](../../reports/real-closure-prerequisites.md).

## Array and comparison correspondence

The implemented `compare_eq` and polynomial-root correspondence are proved in
the modules named above. Array sorting, extrema, lexicographic and index
comparison are [further work](../../SPEC/future-work.md#ordered-real-algebraic-numbers),
and correspondence for the planned point, lazy and fixed-field strategies,
including `realCompare_eq_exact`, belongs to the
[number-field companion](../../HexNumberFieldTheory/SPEC/hex-number-field-theory.md#real-comparison-correspondence).
None is part of this companion's current phase attestations; the implemented
`RealAlgebraicNumber.compareRat_eq`, `signField_spec` and `signField_eq` are. This companion
would transport those equations through the real subtype, retaining its
existing `compare_eq`, order laws and executable dictionaries; no
proof-generation API is added.

Phase attestation is recorded in `libraries.yml`; the readiness audit gives
the conformance/correctness evidence and remaining requirements.
