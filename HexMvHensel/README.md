# hex-mv-hensel

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-mv-hensel` implements checked multivariate Hensel lifting over the
integers. It translates an evaluation point to the origin, solves the
univariate partial-fraction equation, introduces the remaining variables one
at a time, and independently checks the reconstructed factor tuple. It
builds on [`hex-mv-gcd`](https://github.com/kim-em/hex-dev/tree/main/HexMvGcd) and
[`hex-poly-z`](https://github.com/leanprover/hex-poly-z). See
[`hex-mv-hensel-theory`](https://github.com/kim-em/hex-dev/tree/main/HexMvHenselTheory)
for the correspondence with Mathlib.

# Quickstart

`hex-mv-hensel` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexMvHensel`.

The example lifts the images `x + 2` and `x + 1` of `(x + y) * (x + 1)` at
`y = 2` back to the two bivariate factors.

```lean
import HexMvHensel

open Hex Hex.MvHensel Hex.MvPoly

def p5 : ZMod64.Prime :=
  { m := 5, bounds := { pPos := by omega, pLtR := by decide }
    prime := Hex.Nat.isPrimeTrial_isPrime (by decide) }
abbrev P := MvPoly 2 Int Mono.lex
def x : P := X 0
def y : P := X 1

def input : Input 1 Mono.lex Mono.lex :=
  { setup := { main := 0, point := fun _ => 2, prime := p5, exponent := 1 }
    target := (x + y) * (x + 1)
    images := [DensePoly.ofCoeffs #[2, 1], DensePoly.ofCoeffs #[1, 1]]
    leading := [1, 1]
    witness := [-1, 1] }

#eval valid input
#eval (lift input).toOption.map (·.factors.map termsList)
```

# Functionality

- Coordinate translation with `shift`, `unshift`, `imageAt`, and `lcIn`.
- Arbitrary-precision symmetric modular arithmetic for multivariate terms.
- Production and prime-power lifting of univariate partial fractions.
- Recursive multivariate diophantine correction inside a degree box.
- Leading-coefficient seeding and stagewise extended EEZ lifting.
- Bounded retry through `liftWith`, with explicit structured failures.
- Independent certificate replay through `check`.

# Verification

`valid` checks the six input conditions before lifting. A successful result
always passes the independent checker; `check_sound` turns that Boolean
replay into exact product, image, and leading-coefficient statements.
Conditional completeness uses an executable shifted Kronecker coefficient
bound and uniqueness of compatible lift tuples.

```lean
theorem lift_checks {inp : Input n cmp cmp'} {cert : Cert n cmp}
    (h : lift inp = .ok cert) : check inp cert = true

theorem check_sound {inp : Input n cmp cmp'} {cert : Cert n cmp}
    (h : check inp cert = true) : IsLiftOf inp cert.factors
```

The computational library is Mathlib-free. Algebraic correspondence and
UFD-facing consequences belong in its theory companion package.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want, and leave the implementation to the
maintainer.
