# hex-rational-fn

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-rational-fn` provides `Hex.RationalFn K`, univariate rational functions
over a field `K` (with `[Lean.Grind.Field K] [DecidableEq K]`), stored in
lowest terms with a monic denominator. It provides field arithmetic,
partial evaluation, formal differentiation, the split into polynomial part
and proper fraction, coefficient-field transport, and Bézout certificates
that let the kernel check a normalization without a gcd search. It depends on
[`hex-poly`](https://github.com/leanprover/hex-poly),
[`hex-poly-fast`](https://github.com/leanprover/hex-poly-fast) and
[`hex-poly-z-gcd`](https://github.com/kim-em/hex-dev/tree/main/HexPolyZGcd) and does not
import Mathlib. See
[`hex-rational-fn-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRationalFnTheory)
for the equivalence with Mathlib's `RatFunc K`.

# Quickstart

`hex-rational-fn` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRationalFn`.

```lean
import HexRationalFn

open Hex

def X : RationalFn Rat := RationalFn.X

-- common factors cancel: (X² - 1) / (X - 1) is X + 1
#guard (X ^ 2 - 1) / (X - 1) = X + 1

-- the stored numerator and denominator are coprime, denominator monic
def f : RationalFn Rat := 1 / ((1 - X) * (1 - 2 * X))
#guard f.num = DensePoly.C (1 / 2) ∧ f.den.leadingCoeff = 1

-- partial evaluation fails exactly at a pole
#guard RationalFn.eval? f 0 = some 1
#guard RationalFn.eval? f 1 = none

-- formal derivative; polynomial part and proper remainder
#guard RationalFn.derivative (1 / X) = -1 / X ^ 2
#guard (RationalFn.split ((X ^ 2 + 1) / X)).2 = 1 / X
```

# Functionality

- `RationalFn K` stores a coprime numerator `num` and monic denominator
  `den`, so `=` compares canonical coefficient arrays. `normalize` and
  `ofFraction?` build a value from a polynomial pair (`ofFraction?` returns
  `none` for a zero denominator); `ofPoly`, `C` and `X` embed polynomials,
  constants and the indeterminate.
- Arithmetic cancels common factors before forming products. The instances
  use Karatsuba multiplication with cutoff 8; `addWith`, `mulWith`,
  `divWith` and `powWith` accept any lawful multiplication plan.
- `RationalFn K` is a `Lean.Grind.Field`, so it can serve as the coefficient
  field of polynomial algorithms. Inversion and division are total
  (`0⁻¹ = 0`); `inv?` and `div?` return `none` on zero.
- `eval?` evaluates, returning `none` at a pole of the canonical form.
  Normalization removes removable singularities, so it does not preserve
  the excluded inputs of the original expression.
- `derivative` is formal differentiation in any characteristic; `split`
  returns a polynomial part and a proper fraction; `toPoly?` tests whether a
  value is a polynomial.
- `mapCoeffs` transports a value along a field embedding without
  recomputing a gcd; `liftConstants` maps `RationalFn K` into
  `RationalFn (RationalFn K)`.
- `certifyWith` produces a `Cert` (canonical pair plus Bézout coefficients);
  `check` and `ofCert?` replay it with multiplications only.

# Verification

The Mathlib-free library proves its own contracts with no `sorry`: the
`Lean.Grind.Field` laws, uniqueness of the canonical form, specifications of
normalization, arithmetic, evaluation, differentiation and splitting,
independence of the multiplication plan, and soundness and completeness of
certificate replay. For example:

```lean
theorem eq_iff (f g : RationalFn K) :
    f = g ↔ f.num * g.den = g.num * f.den

theorem check_sound (p q : DensePoly K) (cert : Cert K) (h : check p q cert = true) :
    ofCert p q cert h = normalize p q ((check_iff p q cert).mp h).1

theorem certify_checks (plan : MulPlan K) (p q : DensePoly K) (hq : q ≠ 0) :
    check p q (certifyWith plan p q hq) = true
```

[`hex-rational-fn-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRationalFnTheory)
identifies `RationalFn K` with Mathlib's `RatFunc K` and every operation with
its Mathlib counterpart.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
