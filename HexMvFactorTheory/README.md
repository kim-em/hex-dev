# hex-mv-factor-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-mv-factor-theory` identifies the checked multivariate integer
factorization of [`hex-mv-factor`](https://github.com/leanprover/hex-mv-factor)
with Mathlib's. It discharges the univariate obligations of produced
irreducibility certificates from the univariate factorizer's own theorem,
transports the checkers to `MvPolynomial (Fin n) ℤ`, proves uniqueness, and
decides `Irreducible`. It depends on `hex-mv-factor`, `hex-mv-hensel-theory`,
`hex-mv-poly-theory`, `hex-berlekamp-zassenhaus-theory`,
and `hex-poly-z-theory`; executable computation remains in the Mathlib-free
package.

# Quickstart

```toml
[[require]]
name = "hex-mv-factor-theory"
git = "https://github.com/leanprover/hex-mv-factor-theory.git"
rev = "main"
```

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

# Verification

This package contains correspondence proofs and the total decision; the
search stays in the Mathlib-free package and outside kernel replay.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo, not in this published mirror. Contributions are welcome as pull
requests to the `SPEC/` directory: describe the behaviour you want and leave
the implementation to the maintainer.
