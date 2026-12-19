# hex-real-formula-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-formula-theory` is the theory companion of
[`hex-real-formula`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormula). It
gives the formula language its meaning over `ℝ`, proves that the executable
operations (negation normal form, renaming, dropping and moving coordinates,
prenex conversion, kernel decoding, rational evaluation) preserve that
meaning, and provides the reifier that turns a Lean proposition about real
numbers into a formula together with a proof that the two agree. The
decision procedures for real arithmetic all read their goals through this
reifier. It depends on
[`hex-real-formula`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormula),
[`hex-mv-poly-theory`](https://github.com/leanprover/hex-mv-poly-theory),
[`hex-reflect-theory`](https://github.com/kim-em/hex-dev/tree/main/HexReflectTheory) and
Mathlib. [OVERVIEW.md](https://github.com/kim-em/hex-dev/blob/main/HexRealFormulaTheory/OVERVIEW.md) works through reifying and eliminating a
parameterized inequality.

# Quickstart

`hex-real-formula-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRealFormulaTheory`.

```lean
import HexRealFormulaTheory

open Lean Meta Elab Hex.RealFormula

-- Reify ∃ x, x²/2 + a*x ≤ 3/2 over the real parameter a. The proof has type
-- ∀ ρ : Fin 1 → ℝ, formula.toProp ρ ↔ ∃ x, x²/2 + ρ 0 * x ≤ 3/2.
/-- info: prefix #[(0, Hex.RealFormula.Quantifier.existsReal)] -/
#guard_msgs in
run_elab withLocalDeclD `a (mkConst ``Real) fun a => do
  let source ← Term.elabTermAndSynthesize
    (← `(∃ x : ℝ, x ^ 2 / 2 + $(mkIdent `a) * x ≤ 3 / 2)) none
  let r ← Reify.reify! source #[a]
  Meta.check r.proof
  logInfo m!"prefix {repr r.prefixMap}"

-- Prenex conversion is correct at every valuation of the free parameters.
#check @Scoped.toPrenex_correct
-- Exact rational evaluation agrees with the real semantics.
#check @QF.evalRat_correct
```

# Functionality

- `Cmp.toProp`, `Poly.eval`, `QF.toProp` and `Prenex.toProp` are the real
  semantics. A prefix is interpreted from the outermost binder, appending each
  chosen value to the valuation (`append`); free parameters are never closed
  implicitly.
- `QF.nnf_correct`, `QF.rename_correct`, `QF.lift_correct`,
  `QF.drop_correct`, `QF.moveLast_correct`, `Prenex.rename_correct` and
  `Prenex.swap_correct`: the structural operations preserve meaning under
  the corresponding valuation maps.
- `QF.evalRat_correct` and `QF.evalRat_closed`: rational evaluation agrees
  with the real semantics, and decides closed quantifier-free formulas.
  `QF.kernel_correct` and `Kernel.Body.decode_correct` do the same for the
  list encoding that kernel reduction evaluates.
- `Scoped n` is the reifier's output tree, which keeps `→`, `↔` and
  quantifiers inside Boolean connectives. `Scoped.toPrenex` dualizes
  quantifiers under negation and pulls them to the front;
  `Scoped.toPrenex_correct` holds at every free valuation. Because `↔` stays a
  node, a consumer can eliminate the quantifiers on each side once, without
  the duplication that expanding the biconditional would cause.
- `Reify.reify source parameters assumptions` (and `reify!`, which reports a
  decline at the source location) reads real polynomial expressions with
  integer and rational literal coefficients, literal natural powers, division
  by nonzero rational constants, the six comparisons, `True`, `False`, `¬`,
  `∧`, `∨`, `→`, `↔` and real `∀`/`∃`. It opens binders as distinct local
  constants, sends every atom to one
  [`hex-reflect`](https://github.com/kim-em/hex-dev/tree/main/HexReflect) ring batch, and
  clears denominators by a positive common denominator. The `Result` holds
  the prenex `formula`, the `scopedFormula`, the parameter and binder maps,
  and `proof : ∀ ρ, formula.toProp ρ ↔ source ρ`. Selected hypotheses become
  explicit antecedents; no other hypothesis is used.
- Terms such as `sin x`, `1/x`, `x ^ k` with symbolic `k`, opaque functions,
  undeclared parameters and non-real binders are declined with a structured
  `Error`, never silently treated as new variables. `Config` bounds the
  coefficient and term sizes, and guards the formula's size after
  prenex biconditional expansion (`formulaNodes`); the walks poll `Core.checkSystem`.

# Verification

The semantic theorems for every executable operation of
[`hex-real-formula`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormula) are
proved, except the DAG encoding, which is checked at decode time only. The
headline results:

```lean
theorem Scoped.toPrenex_correct (p : Scoped n) (ρ : Fin n → ℝ) :
    p.toPrenex.toProp ρ ↔ p.toProp ρ

theorem QF.evalRat_correct (p : QF n) (q : Fin n → ℚ) :
    p.evalRat q = true ↔ p.toProp (fun i => (q i : ℝ))

theorem QF.kernel_correct (p : QF n) (ρ : Fin n → ℝ) :
    p.toKernel.toProp ρ ↔ p.toProp ρ

theorem Prenex.swap_correct (depth : Nat) (p q : Prenex n) (ρ : Fin n → ℝ)
    (h : p.swap? depth = some q) : q.toProp ρ ↔ p.toProp ρ
```

The reifier is proof-producing: each call builds a Lean proof of the
equivalence between the formula and the source proposition, and that proof
is checked by the kernel wherever it is used. There is no theorem about the
reifier's metaprogram itself.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
