# hex-coverings-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-coverings-theory` is the theory companion of
[`hex-coverings`](https://github.com/leanprover/hex-coverings). It proves
that the model and refutation checkers of `hex-coverings` are sound for real
satisfiability, and provides the `nra` tactic, which decides whether a
system of polynomial constraints in several real variables has a solution.
A universal goal is proved by refuting its negation with a covering of `ℝⁿ`
by cells, and an existential goal by an exact algebraic model. It depends on
[`hex-coverings`](https://github.com/leanprover/hex-coverings),
[`hex-real-formula-theory`](https://github.com/leanprover/hex-real-formula-theory),
[`hex-real-roots-theory`](https://github.com/leanprover/hex-real-roots-theory),
[`hex-resultant-theory`](https://github.com/leanprover/hex-resultant-theory),
[`hex-poly-theory`](https://github.com/leanprover/hex-poly-theory),
[`hex-mv-poly-theory`](https://github.com/leanprover/hex-mv-poly-theory),
Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti), whose
Collins delineability theorem the cell arguments rest on.

# Quickstart

Add to your `lakefile.toml`:

```toml
[[require]]
name = "hex-coverings-theory"
git = "https://github.com/leanprover/hex-coverings-theory.git"
rev = "main"
```

```lean
import HexCoveringsTheory.Tactic
import HexCoveringsTheory.CoveringSound
import HexCoveringsTheory.Model

-- A universal goal is proved by a covering of ℝ² that refutes its negation.
example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by nra

-- An existential goal is proved by an exact algebraic model: (1/2, √3/2).
example : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra

-- The model can be a root that is not expressible by radicals.
example : ∃ x : ℝ, x ^ 5 - x - 1 = 0 := by nra

-- Hypotheses of the local context are used for universal goals.
example (x : ℝ) (hx : x > 0) : x * x * x > 0 := by nra

-- The kernel checks the certificates; these theorems turn acceptance into the goal.
#check @HexCoveringsTheory.Covering.checkRefutation_sound
#check @HexCoveringsTheory.checkModel_sound
```

# Functionality

- `checkModel_sound` and `checkModel_sound_qf`: an accepted model
  certificate gives a real solution of the kernel formula, or of the
  quantifier-free `QF n` formula it was reified from.
- `Covering.checkRefutation_sound` and `Covering.checkRefutation_sound_not`:
  an accepted covering certificate shows the formula has no real solution,
  so a refutation of `¬ G` proves `∀ ρ, G ρ`. `checkRefutation_sound` and
  `checkRefutation_sound_not` are the same statements for the `Cert` format.
- The cell semantics behind them: root-index cells and their validity at a
  sample, sign-invariance and connectedness on a cell, and coverage of the
  cylinder from coverage of one fibre, all obtained from Tau Ceti's
  `nonempty_delineation_of_signInvariant_collinsProjection`; the
  correspondence between Hex's Collins projection and Tau Ceti's
  `Finset.collinsProjection`; and McCallum's projection glue used by
  [`hex-cad-theory`](https://github.com/leanprover/hex-cad-theory).
- The `nra` tactic proves a quantifier-free polynomial goal over `ℝ` under a
  block of `∀` or a block of `∃` real binders. The compiled search builds
  the certificate, which is quoted as a literal and checked by kernel
  reduction. For a universal goal the real variables of the local context
  are parameters and its hypotheses that reify are antecedents; an
  existential goal uses no hypotheses. `nra (cells := n)` sets the cells
  budget, and `Hex.Coverings.Tactic.nra goal budget` is the entry point for
  other front-ends. A counterexample is reported as a false verdict, never
  used as a proof; a goal decided without some hypothesis is reported
  undecided, naming the hypothesis.

# Verification

```lean
theorem checkModel_sound {n : Nat} {φ : Kernel.Body} {cert : ModelCert}
    (h : checkModel n φ cert = true) : ∃ ρ : Fin n → ℝ, φ.toProp ρ

theorem checkRefutation_sound {n : ℕ} {φ : Kernel.Body} {cert : RefutationCert}
    (h : checkRefutation n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ
```

The only hypothesis is that the checker accepts the given formula and
certificate. Every theorem `nra` proves depends only on `propext`,
`Classical.choice` and `Quot.sound`. The search itself has no correctness
or completeness theorem: it may answer `unknown` within its budget, and
then `nra` fails and leaves the goal open.

The umbrella `import HexCoveringsTheory` currently fails in a file that is
not a module, because two of the Tau Ceti and Mathlib modules it brings in
declare the same name; the imports above, or `public import
HexCoveringsTheory` inside a `module`, work.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo, not in this published mirror. Contributions are welcome as pull
requests to the `SPEC/` directory: describe the behaviour you want and leave
the implementation to the maintainer.
