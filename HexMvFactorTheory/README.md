# hex-mv-factor-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-mv-factor-theory` identifies the checked multivariate integer
factorization of [`hex-mv-factor`](https://github.com/kim-em/hex-dev/tree/main/HexMvFactor)
with Mathlib's. It discharges the univariate obligations of produced
irreducibility certificates from the univariate factorizer's own theorem,
transports the checkers to `MvPolynomial (Fin n) ℤ`, proves uniqueness, and
decides `Irreducible`, and extends the `factor_poly` and `irreducibility`
tactics to multivariate inputs. It depends on `hex-mv-factor`,
`hex-mv-hensel-theory`, `hex-mv-poly-theory`,
`hex-berlekamp-zassenhaus-theory`, `hex-poly-z-theory`, and `hex-reflect`;
executable computation remains in the Mathlib-free package.

# Quickstart

`hex-mv-factor-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexMvFactorTheory`.

```lean
import HexMvFactorTheory

open Hex Hex.MvFactor

example {cfg : Config} {f : MvPoly 2 Int Mono.lex} {K : CheckedComplete f}
    {r : Rand} (h : completeWith cfg f = .ok (K, r)) :
    HexMvFactorTheory.IsFactorization (HexMvPolyTheory.equiv f)
      K.raw.decomp.content (HexMvFactorTheory.factorList K.raw.decomp) :=
  HexMvFactorTheory.factorization_spec_of_complete h
```

# Functionality

- `obligations_irred`: every obligation of a produced certificate is
  irreducible, so `completeWith` results need nothing further.
- `checkIrred_irreducible` and `factorization_spec` for caller-assembled
  certificates, which keep the obligation hypothesis.
- `factorization_spec_of_complete` and `factorization_unique`.
- `checkSplit_not_irreducible`, the total decision `isIrreducible`, and
  `DecidablePred (Irreducible : MvPolynomial (Fin n) ℤ → Prop)`, covering
  zero, units, constant primes, content, and nonconstant inputs.
- `factor_poly` and `irreducibility` for closed `MvPoly n Int cmp` values
  (`MvFactored`, `MvHensel.Irred`), for `MvPolynomial (Fin n) ℤ` expressions
  (`Factored`, `Irreducible`), and for expressions in any commutative ring
  (`FactoredExpr`, with formal irreducibility over an atom table):

  ```lean
  example (x y : Int) : True := by
    factor_poly 1 + x + y + x * y   -- atoms #[x, y], factors X 0 + 1, X 1 + 1
    trivial
  ```

  Search runs during elaboration; the emitted term replays `checkComplete`
  or `checkIrred` on literal certificates.

# Verification

This package contains correspondence proofs and the total decision; the
search stays in the Mathlib-free package and outside kernel replay.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
