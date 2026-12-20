# hex-rational-fn-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-rational-fn-theory` is the theory companion of
[`hex-rational-fn`](https://github.com/kim-em/hex-dev/tree/main/HexRationalFn). It
proves that `Hex.RationalFn K` is isomorphic to Mathlib's `RatFunc K`, that
the stored numerator and denominator are Mathlib's `RatFunc.num` and
`RatFunc.denom`, and that every executable operation agrees with its Mathlib
counterpart. It gives `RationalFn K` Mathlib `Field` and `Algebra K`
instances built from the executable operations. It depends on
[`hex-rational-fn`](https://github.com/kim-em/hex-dev/tree/main/HexRationalFn),
[`hex-poly-theory`](https://github.com/leanprover/hex-poly-theory) and
Mathlib.

# Quickstart

`hex-rational-fn-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRationalFnTheory`.

```lean
import HexRationalFnTheory

open Hex HexRationalFnTheory

attribute [local instance 2000] Field.toGrindField -- via Mathlib's `Field ℚ`

-- `RationalFn K` is `K`-algebra equivalent to Mathlib's `RatFunc K`
#check (algEquiv : RationalFn ℚ ≃ₐ[ℚ] RatFunc ℚ)

-- the stored pair is Mathlib's canonical numerator and denominator
example (f : RationalFn ℚ) : HexPolyTheory.toPolynomial f.den = (toRatFunc f).denom :=
  den_toRatFunc f

-- partial evaluation fails exactly at a zero of the denominator
example (f : RationalFn ℚ) (a : ℚ) :
    RationalFn.eval? f a = none ↔ (HexPolyTheory.toPolynomial f.den).eval a = 0 :=
  eval?_eq_none f a

-- the headline: normalization computes the fraction and its canonical form
#check @normalize_spec
```

The theorems are stated for the `Lean.Grind.Field K` instance induced by
Mathlib's `Field K`. For a coefficient type such as `ℚ`, which has its own
core instance, select it with `attribute [local instance 2000]
Field.toGrindField` before building values.

# Functionality

- `toRatFunc`, with `toRatFunc_injective`, the ring equivalence
  `equiv : RationalFn K ≃+* RatFunc K` and the algebra equivalence
  `algEquiv : RationalFn K ≃ₐ[K] RatFunc K` (the inverse direction is
  noncomputable).
- `field` and `algebra`: Mathlib `Field` and `Algebra K` instances whose
  operations are the executable ones.
- `num_toRatFunc` and `den_toRatFunc`: the stored pair is Mathlib's
  canonical numerator and denominator.
- `toRatFunc_add`, `toRatFunc_mul`, `toRatFunc_inv`, `toRatFunc_div`,
  `toRatFunc_pow` and the rest of the operation correspondences;
  `derivative_spec` (the quotient rule), `split_spec` and the `toPoly?`
  characterization.
- `normalize_spec` and `check_sound`: normalization, and replay of a
  checked certificate, compute the represented fraction and its canonical
  form.
- `eval?_eq_some`, `eval?_eq_none` and `eval_eq_zero_of_none`: partial
  evaluation fails exactly at a pole, where Mathlib's total `RatFunc.eval`
  returns zero.
- `coeffMap` and `mapHom` (executable transport along a field embedding)
  with `toRatFunc_mapHom`, `mapHom_C`, `mapHom_X`, `mapHom_id` and
  `mapHom_comp`.

# Verification

The full correspondence named in the SPEC is proved, with no `sorry`. The
headline theorem identifies the normalized fraction and both of its stored
polynomials with Mathlib's:

```lean
theorem normalize_spec (p q : DensePoly K) (hq : q ≠ 0) :
    let f := RationalFn.normalize p q hq
    toRatFunc f = embed p / embed q ∧
      HexPolyTheory.toPolynomial f.num = (toRatFunc f).num ∧
      HexPolyTheory.toPolynomial f.den = (toRatFunc f).denom

theorem check_sound (p q : DensePoly K) (cert : RationalFn.Cert K)
    (h : RationalFn.check p q cert = true) :
    let f := RationalFn.ofCert p q cert h
    toRatFunc f = embed p / embed q ∧
      HexPolyTheory.toPolynomial cert.num = (toRatFunc f).num ∧
      HexPolyTheory.toPolynomial cert.den = (toRatFunc f).denom
```

`check_sound` lets a kernel proof obtain the canonical form of a concrete
fraction by checking a certificate, without reducing a gcd computation.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
