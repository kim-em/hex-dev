# hex-virtual-subst-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-virtual-subst-theory` is the theory companion of
[`hex-virtual-subst`](https://github.com/leanprover/hex-virtual-subst). It
proves over `ℝ` that each virtual-substitution step is an equivalence, and
provides the `virtual_subst` tactic, which decides real formulas of low
degree in their quantified variables, with any quantifier structure. The
goal is read by the reifier of
[`hex-real-formula-theory`](https://github.com/leanprover/hex-real-formula-theory),
and the kernel replays the eliminator on it. A residual with one remaining
quantifier is passed to [`hex-rcf`](https://github.com/leanprover/hex-rcf).
It depends on
[`hex-virtual-subst`](https://github.com/leanprover/hex-virtual-subst),
[`hex-real-formula-theory`](https://github.com/leanprover/hex-real-formula-theory),
[`hex-rcf`](https://github.com/leanprover/hex-rcf),
[`hex-poly-z-theory`](https://github.com/leanprover/hex-poly-z-theory) and
Mathlib. The `rcf` front-end of
[`hex-real-tactic`](https://github.com/leanprover/hex-real-tactic) uses
`virtual_subst` as one of its methods.

# Quickstart

Add to your `lakefile.toml`:

```toml
[[require]]
name = "hex-virtual-subst-theory"
git = "https://github.com/leanprover/hex-virtual-subst-theory.git"
rev = "main"
```

```lean
import HexVirtualSubstTheory

-- When a quadratic with real coefficients has a real root.
example : ∀ a b c : ℝ, (∃ x, a * x ^ 2 + b * x + c = 0) ↔
    (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0) := by
  virtual_subst

-- Quantifier alternation: a δ for every ε.
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by
  virtual_subst

-- Real variables in the context are parameters; hypotheses are used only when listed.
example (b : ℝ) (h : b ^ 2 < 4) : ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by
  virtual_subst [h]
```

# Functionality

- `virtual_subst` and `virtual_subst?` prove a goal built from polynomial
  equations and inequalities with `∧ ∨ ¬ → ↔` and real `∀`/`∃` in any
  arrangement. Real variables in the context become parameters and are
  universally closed; hypotheses are used only when listed. By default the
  kernel reduces `Kernel.decideTree`, which eliminates each quantified
  subformula with only the variables in scope there. Failing that, it checks
  the compiled run on the prenex form one step at a time: an exchange and an
  elimination per step, each an equation between literals
  (`Kernel.traceStep`, `traceDecide`), or, where that applies, a prefix of a
  block's steps as one batch of Gauss steps (`Kernel.traceSwap`,
  `Kernel.traceBatch`). With
  `set_option virtual_subst.trace false` it instead reduces `Kernel.decide?`
  once, under the plan of the run's elimination order. `(mode := .certificate)` replays produced simplified
  outputs through `Kernel.decideCert`, and `(mode := .refute)` proves a
  universal sentence by a checked refutation of its negated matrix.
  `virtual_subst?` also reports the route taken and suggests the plain call.
- When the prenex eliminator leaves one quantifier and no parameter, even of
  degree above two, the kernel checks an `rcf` certificate for it
  (`RCF.check`, under the run's plan). Any other residual, and a closed
  result of `false`, is reported with its reason and leaves the goal open: a
  false verdict is a diagnostic, not a proof of the negation.
- `provePsatz` (the `psatz` method of `rcf`) proves a universal polynomial
  sentence by a Positivstellensatz refutation of its negated matrix
  (`Psatz.produce`), which the kernel checks by reducing
  `Kernel.refuteSentence`.
- `Meta.eliminate` returns the eliminated formula, or the residual, with a
  kernel-checked equivalence to the source proposition, for tactics that need
  the formula rather than a closed goal.
- `eliminate_correct` is the elimination-set theorem; `Gauss.exists_iff`
  covers a linear pivot and `elimSet_correct` the roots of an equation.
  `Root.sign_correct`, `Root.epsSign_correct` and `negInfSign_correct` give
  the sign of every atom at each test point.
- `elim_sound`, `qe_correct`, `qe_residual`, `decide_correct`,
  `decide_false` and `decideScoped_correct` lift these to the list-form and
  public entry points; `Kernel.prenexToProp_swap` justifies reordering a block
  of like quantifiers. `Kernel.traceStep` is one checked step of a recorded
  run, `Gauss.batch_correct` and `Kernel.traceBatch` a batch of Gauss steps, `traceDecide` and `traceLit_correct` close a chain of them, and
  `decideLit_correct` and `qeLit_correct` cover a single reduction under a
  plan.
- `decideCert_correct`, `refuteSentence_correct` and `RCF.check_sound` cover
  the certificate route, the refutation route and the hand-off to `rcf`;
  `RCF.residue?` and `RCF.residue_correct` translate a one-quantifier
  residual into `hex-rcf`'s sentence language.

# Verification

The eliminator, its decisions and its checkers are verified with no
remaining proof obligations. The theorem behind every step does not compute
or sort roots: a satisfying point is an active root, lies just right of the
largest active root below it, or lies below every active root, and each
atom has constant sign between roots by the intermediate value theorem.

```lean
theorem eliminate_correct (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) :
    (∃ x, holds (ρ ++ [x]) φ) ↔ holds ρ (eliminate ρ.length φ)

theorem qe_correct {p : Prenex n} {ψ : QF n} {budget : Budget}
    (h : qe p budget = .success ψ) (ρ : Fin n → ℝ) : ψ.toProp ρ ↔ p.toProp ρ

theorem qe_residual {p p' : Prenex n} {r : Reason} {budget : Budget}
    (h : qe p budget = .residual p' r) (ρ : Fin n → ℝ) : p'.toProp ρ ↔ p.toProp ρ

theorem decideScoped_correct {p : Scoped 0} {budget : Budget}
    (h : Kernel.decideTree (toTree p) budget = some true) (ρ : Fin 0 → ℝ) :
    p.toPrenex.toProp ρ
```

The theorems are stated over `ℝ`; the generalization to real closed fields
is not provided. The tactic's metaprogram is not itself verified: it builds
a proof term from these theorems, which the kernel checks.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo, not in this published mirror. Contributions are welcome as pull
requests to the `HexVirtualSubst/SPEC/` directory: describe the behaviour you
want and leave the implementation to the maintainer.
