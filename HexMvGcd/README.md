# hex-mv-gcd

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-mv-gcd` provides checked exact division, content, greatest common
divisors, and square-free decomposition for sparse multivariate polynomials
over the integers, the rationals, and word-sized prime fields. It builds on
[`hex-mv-poly`](https://github.com/leanprover/hex-mv-poly) and
[`hex-poly-z-gcd`](https://github.com/kim-em/hex-dev/tree/main/HexPolyZGcd). See
[`hex-mv-gcd-theory`](https://github.com/kim-em/hex-dev/tree/main/HexMvGcdTheory) for
the correspondence with Mathlib's `MvPolynomial`.

# Quickstart

`hex-mv-gcd` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexMvGcd`.

```lean
import HexMvGcd

open Hex Hex.MvPoly

abbrev P := MvPoly 2 Int Mono.lex

def x : P := X 0
def y : P := X 1
def f : P := (x + 1) * (y + 1)
def g : P := (x + 1) * (y + 2)

#eval (gcd f g).termsList
#eval (divExact? f (x + 1)).map termsList
#eval (sqfDecomp ((x + 1) ^ 2 * (y + 1))).factors.map
  fun e => (e.factor.termsList, e.multiplicity)
```

# Functionality

- Sparse multivariate division with `MvPoly.divMod` and `MvPoly.divExact?`.
- Canonical content and primitive parts over gcd domains.
- Replayable `MvPoly.GcdCert` certificates and the small `checkGcd` checker.
- Candidate producers: the GCDHEU heuristic, Brown's dense modular method,
  Zippel's sparse interpolation, and a deterministic subresultant PRS fallback.
- Named-variable content through `contentIn` and `primPartIn`.
- Square-free decomposition, radical, and square-freeness tests.
  Differentiation uses the coefficient ring's natural-number cast;
  decomposition and radical require characteristic zero for that ring.

# Verification

Candidate producers never establish correctness by themselves. Every public
gcd is extracted from a certificate accepted by `checkGcd`. The checker
soundness theorems specify the two exact cofactor identities and the
greatest-common-divisor property.

Rational lifts carry ordinary integer certificates and replay them with
canonical integer arithmetic. Certificates cannot replace those operations
or nest another rational lift inside the integer evidence.

```lean
theorem gcd_dvd_left [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h : MvPoly n R cmp) : gcd f h ∣ f

theorem dvd_gcd [IsMonomialOrder cmp]
    [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [BezoutOps R] [LawfulGcdOps R] [LawfulBezoutOps R]
    [GcdProducer R]
    (f h d : MvPoly n R cmp) (hf : d ∣ f) (hh : d ∣ h) : d ∣ gcd f h
```

The executable library does not import Mathlib. Correspondence with
Mathlib's `MvPolynomial` belongs in the sibling theory companion package.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want, and leave the implementation to the
maintainer.
