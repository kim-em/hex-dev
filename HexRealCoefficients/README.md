# hex-real-coefficients

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-coefficients` adds closed real coefficients to the `rcf` tactic.
With this library a goal may contain real algebraic numbers such as
`Real.sqrt 2` and registered closed constants such as `Real.pi` in its
coefficients. They are read by the univariate method of
[`hex-rcf`](https://github.com/leanprover/hex-rcf), and the other methods of
[`hex-real-tactic`](https://github.com/kim-em/hex-dev/tree/main/HexRealTactic)
see them after purification, as variables constrained by what purification
knows about each term, such as the graph of `Real.sqrt` or bounds on `π`.
`import HexRealCoefficients` is the one import for the whole `rcf` family: it
brings in `hex-real-tactic` and the registration of `π`. Besides those two
libraries it is built on the exact arithmetic, root isolation and sign
determination of
[`hex-real-algebraic`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraic),
[`hex-sturm`](https://github.com/kim-em/hex-dev/tree/main/HexSturm),
[`hex-number-field`](https://github.com/leanprover/hex-number-field),
[`hex-ordered-fn`](https://github.com/kim-em/hex-dev/tree/main/HexOrderedFn) and
[`hex-real-closure`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosure)
with their theory companions, and on
[`hex-berlekamp-zassenhaus-theory`](https://github.com/leanprover/hex-berlekamp-zassenhaus-theory),
whose factorization tactic finds and checks irreducibility evidence for a
coefficient field's defining polynomial when no existing instance or
quadratic-norm certificate applies.
The library imports Mathlib and has no separate theory companion: its
correctness lemmas are in the library itself. The
[manual](https://kim-em.github.io/hex-dev/find/?domain=Verso.Genre.Manual.section&name=hex-real-coefficients)
explains the API with checked examples.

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
- Routing is per goal. Only a goal that the univariate `rcf` declines because
  its coefficients are not rational reaches the handlers, in name order. Of
  the two this library ships, `CommonTactic.dispatch` runs first, with the
  exact frontends: a goal
  whose one coefficient is a bare selected root (`Selected.real` or
  `Selected.field`) with rational divisor guards is decided in the field of
  that root; a goal whose prepared coefficients and divisor guards contain no
  algebraic leaves is proved through the rational certificates of `hex-rcf`;
  other goals with exact algebraic coefficients are converted to a common
  number field, where the goal's polynomial is specialized, its roots are
  isolated and the sign conditions are decided on checked cells. A goal
  containing a registered subject outside the exact syntax, such as `π`, is
  declined by both exact frontends and passed on to the second shipped
  handler, `Tactic.supplied`, which works from checked rational enclosures of
  the coefficients. A handler a caller installs may sort between the two.
- `HexRealCoefficients.Pi` registers `Real.pi`, enclosed by Mathlib's decimal
  bounds and, for finer requests, by Machin's formula. The umbrella imports it;
  `import HexRealCoefficients.Basic` gives the two handlers
  (`CommonTactic.dispatch` and `Tactic.supplied`) without it, for a caller
  that registers its own `π`, and without the `hex-real-tactic` front-end.
- `HexRealCoefficients.RealFormula` translates between RCF's sentence
  language and the shared formulas of
  [`hex-real-formula-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormulaTheory).

See the [specification](SPEC/hex-real-coefficients.md) for the coefficient
grammar and the certificate formats.

# Verification

The kernel checks every proof `rcf` returns. Each Boolean decision
certificate format that the handlers replay has its own closing lemma. In
namespace `Hex.RCF.RealCoefficients` these are `FieldCells.forall_formula`
and `FieldCells.exists_formula` for the common field,
`FieldBuild.Result.checkForall_sound` and `FieldBuild.Result.checkExists_sound`
for one selected-root coordinate, and `LinearAtoms.check_sound` and
`PolynomialBuild.check_sound` for registered constants; goals that lower to
rational ones close by `Hex.RCF.check_sound` of `hex-rcf`. For direct
containment of registered constants the replayed certificate instead carries
an ordinary proof, whose leaves are closed by `norm_num` and `nlinarith` over
the frozen enclosures, and there is no fixed closing lemma. These rest on the
soundness theorems of the arithmetic libraries
([`hex-real-closure-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealClosureTheory),
[`hex-number-field-theory`](https://github.com/leanprover/hex-number-field-theory),
[`hex-real-algebraic-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraicTheory)).
Conversion, isolation and cell search run as untrusted producer code; a wrong
answer from them can make `rcf` fail, but not prove a false statement. A
registered constant is trusted only through its containment proof. The proof
construction these handlers ship uses no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and the univariate method audits the
axiom dependencies of every proof a handler returns. Declarations a caller
supplies, such as a registration's containment proof or hints to `rcf`,
carry their own dependencies into the proof.

Coverage is partial. For prepared exact-field input with nonzero original
divisors, `Replay.buildCellsTotal_spec` and `Replay.buildTotal_spec` prove
that the unbounded producers are accepted with the exact verdict. The tactic
does not call them: it runs bounded attempts and can fail on a true sentence
through its named resource limits. With registered constants, which are known only through finite
enclosures, the procedure is incomplete: it cannot decide a relation that
needs an exact identity between constants beyond the polynomial identities
in shared subjects that the frontend exposes.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
