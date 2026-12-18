# hex-mv-factor

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-mv-factor` provides bounded, checked factorization of sparse
multivariate integer polynomials. It combines structural decomposition,
square-free splitting, Kronecker substitution, evaluation-point search, and
extended EEZ lifting. Complete answers additionally carry an independently
replayed irreducibility certificate for every factor. It builds on
[`hex-mv-hensel`](https://github.com/kim-em/hex-dev/tree/main/HexMvHensel) and
[`hex-berlekamp-zassenhaus`](https://github.com/leanprover/hex-berlekamp-zassenhaus).
See [`hex-mv-factor-theory`](https://github.com/kim-em/hex-dev/tree/main/HexMvFactorTheory)
for the correspondence with Mathlib's `MvPolynomial`.

# Quickstart

`hex-mv-factor` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexMvFactor`.

```lean
import HexMvFactor

open Hex Hex.MvFactor Hex.MvPoly

abbrev P := MvPoly 2 Int Mono.lex

def x : P := X 0
def y : P := X 1
def f : P := 6 * (x + 1) ^ 2 * (x * y - 3)

#eval match factor? f with
  | .ok d => (d.raw.content,
      d.raw.factors.map fun (e : Factor 2 Mono.lex) =>
        (e.factor.termsList, e.multiplicity))
  | .error _ => (0, [])
#eval match complete? f with
  | .ok c => c.raw.certs.length
  | .error _ => 0
```

# Functionality

- Canonical `Decomp` values with scalar content and factor multiplicities.
- Structural factorization of zero, constants, and monomials.
- Complete mixed-radix Kronecker splitting for bounded sparse inputs.
- Deterministic, bounded evaluation-point and modulus searches.
- Leading-coefficient distribution and grouped EEZ recombination.
- Partial results that retain checked work and an explicit stopping reason.
- Complete factorization with replayed irreducibility certificates.

# Verification

`checkDecomp` verifies reassembly and canonical factor shape independently of
all producers. `checkComplete` additionally checks one irreducibility
certificate per factor. A certificate reduces irreducibility to a list of
univariate integer `obligations`; the `irreducibility` tactic in the theory
companion discharges them with univariate certificates. The public result types retain the subject polynomial
and the corresponding successful replay equation.

```lean
theorem checkDecomp_sound {f : MvPoly n Int cmp} {D : Decomp n cmp}
    (h : checkDecomp f D = true) : IsDecompOf f D

theorem checkComplete_sound {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    {f : MvPoly n Int cmp} {complete : Complete n cmp}
    (h : checkComplete f complete = true)
    (ho : ∀ pair ∈ complete.decomp.factors.zip complete.certs,
      ∀ F ∈ obligations pair.1.factor pair.2, MvHensel.Irred F) :
    IsFactorizationOf f complete.decomp
```

The executable factorizer is Mathlib-free. The theory companion transports
checked decompositions and irreducibility to `MvPolynomial` and supplies the
user-facing `factor_poly` and `irreducibility` tactics.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want, and leave the implementation to the
maintainer.
