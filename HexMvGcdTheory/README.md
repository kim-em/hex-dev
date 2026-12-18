# hex-mv-gcd-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-mv-gcd-theory` transports the verified multivariate gcd, content, exact
division, and characteristic-zero squarefree API from
[`hex-mv-gcd`](https://github.com/kim-em/hex-dev/tree/main/HexMvGcd) to Mathlib's
`MvPolynomial (Fin n) ℤ`. It depends on `hex-mv-gcd` and
`hex-mv-poly-theory`; executable computation remains in the Mathlib-free
package.

# Quickstart

`hex-mv-gcd-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexMvGcdTheory`.

```lean
import HexMvGcdTheory

open Hex

example (f h : MvPoly 2 Int Mono.lex) :
    HexMvPolyTheory.equiv (MvPoly.gcd f h) ∣ HexMvPolyTheory.equiv f :=
  HexMvGcdTheory.gcd_dvd_left f h
```

# Functionality

- Divisibility, maximality, and the `Associated` characterization of the
  transported checked gcd; the cofactor identities and their relative
  primality.
- Named-variable content as a greatest common divisor of the recursive-view
  coefficients, the content-times-primitive-part identity, and primitivity
  of the named-variable primitive part.
- Exact-division success by a nonzero divisor characterized by Mathlib
  divisibility.
- The relative squarefree predicate as Mathlib's `Squarefree` of the
  primitive part over `ℤ`, and outright over a field.
- Squarefreeness of the radical, and the squarefree decomposition with its
  uniqueness, in Mathlib terms.
- Noncomputable `Decidable` instances for `∣` and `Squarefree` in
  `MvPolynomial (Fin n) ℤ`, and for `Squarefree` in
  `MvPolynomial (Fin n) ℚ`. They reach the executable tests through
  `HexMvPolyTheory.equiv.symm`, which uses the choice-based
  `Finset.toList`, so they cannot be evaluated. For executable decisions
  run `divExact?` on `MvPoly`, and `isSquarefree`, which decides the relative
  predicate; over `ℤ` Mathlib's `Squarefree` also needs the integer content
  to be squarefree.

# Verification

This package contains correspondence proofs and no new executable
algorithm. Its theorems transport the Mathlib-free certificate and
maximality results through `HexMvPolyTheory.equiv`.

```lean
theorem squarefree_spec (p : MvPoly n Int cmp) :
    MvPoly.Squarefree p ↔ Squarefree (HexMvPolyTheory.equiv (MvPoly.primPart p))
```

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
