# hex-real-algebraic

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-algebraic` provides `Hex.RealAlgebraicNumber`, the real algebraic
numbers as the subtype of canonical complex algebraic numbers that pass an
exact reality test, with field arithmetic, exact comparison, rounding,
square roots and real roots of polynomials. It also supplies the real and
imaginary parts and the modulus of a complex algebraic number. It depends on
[`hex-number-field`](https://github.com/leanprover/hex-number-field) and does
not import Mathlib. See
[`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory)
for the proofs that these values form a real closed ordered field. A longer
description of the implementation and its conformance checks is in
[OVERVIEW.md](https://github.com/kim-em/hex-dev/blob/main/HexRealAlgebraic/OVERVIEW.md).

# Quickstart

`hex-real-algebraic` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRealAlgebraic`.

```lean
import HexRealAlgebraic

open Hex

-- √2, as the real root of X² - 2 near 1.4
def s : RealAlgebraicNumber :=
  (RealAlgebraicNumber.ofAlgebraic? (ZPoly.rootNear #p[-2, 0, 1] 1.4)).getD 0

-- exact order and rounding
#guard 1 < s ∧ s < RealAlgebraicNumber.ofRat (14143 / 10000)
#guard s.floor == 1 ∧ (-s).ceil == -1
#guard RealAlgebraicNumber.sqrt? (s * s) == some s
#guard s.toRat? == none

-- distinct real roots of an integer polynomial, in increasing order
#guard (ZPoly.realAlgebraicRoots #p[-2, 0, 1]).map (·.floor) == #[-2, 1]

-- modulus of a complex algebraic number is real algebraic
#guard (3 + 4 * AlgebraicNumber.I).abs == 5
```

# Functionality

- `RealAlgebraicNumber.ofAlgebraic?` and `ofRoot?` construct a value from an
  `AlgebraicNumber` or an isolated root, returning `none` for nonreal input;
  `ofAlgebraic` takes an existing reality proof, and `ofRat` embeds rationals.
- Arithmetic (`+`, `-`, `*`, `/`, `⁻¹`, natural and integer powers, rational
  scalar multiplication) reuses canonical `AlgebraicNumber` arithmetic and
  checks reality once on the result, so equality stays structural.
- `compare` is exact and agrees with `AlgebraicNumber.realCompare`; it gives
  decidable `<` and `≤`, `min`, `max`, `sign` and `abs`.
- `floor`, `ceil` and `toRat?` are exact; `approx` returns a dyadic
  approximation, and `approxBall` a `DyadicComplexBall` centred on it, with absolute error at most `2^(-prec)`.
- `sqrt?` returns the nonnegative square root, or `none` for negative input;
  `sqrt` takes a proof of nonnegativity.
- `RealAlgebraicPoly.roots` returns the real roots of a polynomial with real
  algebraic coefficients, distinct, in increasing order, with multiplicities
  (`RealRootSet.all` for the zero polynomial). `ZPoly.realAlgebraicRoots`
  returns the distinct real roots of an integer polynomial.
- `AlgebraicNumber.re`, `im`, `normSq` and `abs` return `RealAlgebraicNumber`.
- `signField` determines the sign of a `QAdjoin` element under a chosen real
  embedding by certified interval evaluation.
- `Repr` prints a Lean expression that rebuilds the same value.

# Verification

This library proves only structural facts about its own definitions, such as
`conj_eq` and the agreement of the root driver with its compiled
implementation; it contains no semantic correctness proofs. Lean core order classes and
the `Lean.Grind.Field` and `Lean.Grind.OrderedRing` instances are provided
conditionally on the proof-only class `RealAlgebraicNumber.Laws`.
[`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory)
proves `Laws`, proves that every operation listed above agrees with the
corresponding operation on `ℝ` or `ℂ`, and proves that `RealAlgebraicNumber`
is a real closed field. Its headline result for the root driver is:

```lean
theorem roots_spec (f : RealAlgebraicPoly) :
    (f.roots = .all ↔ f.toPolynomial = 0) ∧
    (∀ x : ℝ, f.roots.Contains x ↔ f.toPolynomial.eval x = 0) ∧
    (∀ a : RealAlgebraicNumber, f.roots.contains a = true ↔
      f.toPolynomial.eval a.toReal = 0) ∧
    f.roots.toArray.toList.Pairwise (fun a b => a.root < b.root) ∧
    (∀ s ∈ f.roots.toArray,
      s.multiplicity = f.toPolynomial.rootMultiplicity s.root.toReal ∧
        0 < s.multiplicity)
```

The faster comparison strategies (point, lazy and fixed-field comparison, and
array sorting) described in the SPEC are not yet implemented.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
