# hex-real-coefficients

Closed real coefficients for the `rcf` tactic. With this library a goal may
contain real algebraic numbers such as `Real.sqrt 2` and registered closed
constants such as `Real.pi` in its coefficients. They are read by the
univariate method of [`hex-rcf`](https://github.com/leanprover/hex-rcf), and
the other methods of [`hex-real-tactic`](https://github.com/kim-em/hex-dev/tree/main/HexRealTactic)
see them after purification, as variables with rational bounds.
`import HexRealCoefficients` is the one import for the whole `rcf` family: it
brings in `hex-real-tactic` and the registration of `π`.

# Quickstart

`hex-real-coefficients` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRealCoefficients`.

```lean
import HexRealCoefficients

example : ∀ x : ℝ, (x - Real.sqrt 2) ^ 2 ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + Real.pi > 0 := by rcf
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf
-- The discriminant `π ^ 2 - 12` is negative.
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 := by rcf
-- Closed comparisons are separated by a rational: `π < 3.15 < √10`.
example : Real.pi < √10 := by rcf
```

# Functionality

- Coefficients may be integers, rationals, real algebraic numbers given by
  `Real.sqrt`, roots and field operations, and constants registered with
  `@[rcf_constant]`: an exact closed real subject, an approximation procedure
  and a proof that the approximations contain it.
- Algebraic coefficients are converted to a common number field, and the
  goal's polynomial is specialized to that field; roots are isolated and the
  sign conditions are decided on checked cells.
- `HexRealCoefficients.Pi` registers `Real.pi`, enclosed by Mathlib's decimal
  bounds and, for finer requests, by Machin's formula. The umbrella imports it;
  `import HexRealCoefficients.Basic` gives the handlers without it, for a
  caller that registers its own `π`, and without the `hex-real-tactic`
  front-end.
- `HexRealCoefficients.RealFormula` translates between RCF's sentence
  language and the shared formulas of
  [`hex-real-formula-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormulaTheory).

See the [specification](SPEC/hex-real-coefficients.md) for the coefficient
grammar and the certificate formats.

# Verification

Every goal is closed by a certificate that the kernel checks, through the
soundness theorems of `hex-rcf` and of the arithmetic libraries
([`hex-real-closure-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosureTheory),
[`hex-number-field-theory`](https://github.com/leanprover/hex-number-field-theory),
[`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory)).
Conversion, isolation and cell search run as untrusted producer code; a wrong
answer from them can make `rcf` fail, but not prove a false statement. A
registered constant is trusted only through its containment proof. Every
theorem proved this way depends only on `propext`, `Classical.choice` and
`Quot.sound`.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
