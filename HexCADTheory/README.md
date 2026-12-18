# hex-cad-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-cad-theory` is the theory companion of
[`hex-cad`](https://github.com/kim-em/hex-dev/tree/main/HexCAD). It proves that an
accepted quantifier-elimination certificate of `hex-cad` gives an
equivalence over `ℝ`, states that result as a quantifier-free formula of
ordered rings in Mathlib's model theory, and provides the `cad` tactic. `cad`
decides first-order formulas over `ℝ` built from polynomial equations and
inequalities, with any alternation of quantifiers, and checks
quantifier-elimination statements `P ↔ R`. It
depends on [`hex-cad`](https://github.com/kim-em/hex-dev/tree/main/HexCAD),
[`hex-coverings-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCoveringsTheory),
[`hex-real-formula-theory`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormulaTheory),
Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti), whose
Collins, McCallum and Lazard lifting theorems the proofs use.

# Quickstart

`hex-cad-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexCADTheory`.

```lean
import HexCADTheory

-- An alternating sentence, out of reach of `nra`: every nonnegative real has a square root.
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by cad

-- Quantifier elimination: the right-hand side is checked as the answer for every `a`.
example (a : ℝ) : (∃ x, ∀ y, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by cad

-- Context variables are parameters, and hypotheses over them are used.
example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by cad

-- The kernel evaluates `checkQE` on the certificate; this theorem concludes.
#check @HexCADTheory.checkQE_sound_prenex
-- ∀ {n} {φ : Prenex n} {ψ : QF n} {op} {cert}, checkQE ⟨n, …, op⟩ cert = true →
--   ∀ ρ, φ.toProp ρ ↔ ψ.toProp ρ
```

# Functionality

- `checkQE_sound`: an accepted certificate, under Collins', McCallum's or
  Lazard's operator, shows that the quantified matrix and the answer agree at
  every point of the free coordinates. `checkQE_sound_prenex` is the form for
  a `Prenex` formula that the tactic replays.
- `checkQE_formula`: the same result for the formulas of Mathlib's
  `FirstOrder` language of ordered rings, with the answer `IsQF`;
  `exists_isQF_realize_iff_of_checkQE` turns it into a witness of Tau Ceti's
  quantifier-elimination statement `exists_isQF_realize_iff`.
- The level arguments behind them: projection witnesses give
  a delineation of each level's family over its base cell
  (`LevelSound.nonempty_delineation`), checked children cover the cylinder (`cover_sound`), and a leaf's Kleene
  value holds on its whole cell (`evalAt_sound`), for Collins' operator
  (`levelSound_collins`) and McCallum's (`levelSound_mcCallum`).
  `LazardStack` identifies cells valid for Lazard evaluations with cells of
  Tau Ceti's Lazard stack.
- The `cad` tactic. The real variables of the local context are parameters.
  A goal `P ↔ R` whose right-hand side reifies quantifier-free is checked as
  the elimination of `P` with answer `R`; any other goal is eliminated with
  answer `True`. Hypotheses that reify are used. Elimination and export run
  as compiled code under Lazard's operator by default (`cad (operator :=
  .mcCallum)` or `.collins` chooses another), falling back to Collins' when
  a level is not a certified squarefree basis or the certificate does not
  export or check. The compiled checker vets the certificate, and the
  kernel evaluates `checkQE` on the quoted literal. A false goal, a goal
  false for some value of the parameters, and a wrong stated answer are each
  reported by name, never proved.

# Verification

```lean
theorem checkQE_sound {S : Statement} {cert : QECert} (h : checkQE S cert = true)
    (x : Fin S.n → ℝ) : Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x

theorem checkQE_formula {φ : Prenex n} {ψ : QF n} {op : Hex.CAD.Operator} {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, op⟩ cert =
      true) :
    ψ.formula.IsQF ∧ ∀ v : Fin n → ℝ, φ.formula.Realize v ↔ ψ.formula.Realize v
```

Soundness is proved for Collins', McCallum's and Lazard's operators, and the
`cad` tactic certifies under each. Full decompositions
(`decompose` in `hex-cad`) have no certificate or theorem yet. Every theorem
`cad` proves depends only on `propext`, `Classical.choice` and
`Quot.sound`.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
