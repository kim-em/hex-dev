# hex-real-formula

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-formula` is the formula language shared by the Hex decision
procedures for real arithmetic: atoms comparing an integer polynomial with
zero, Boolean combinations of atoms, and prenex formulas with real `∀`/`∃`
binders. It also provides the checked list form that kernel reduction
evaluates, and exact evaluation of quantifier-free formulas at rational
points. It depends on
[`hex-mv-poly`](https://github.com/leanprover/hex-mv-poly). The real
semantics, normalization proofs and the reifier that turns Lean propositions
into this language are in
[`hex-real-formula-theory`](https://github.com/leanprover/hex-real-formula-theory),
whose [overview](https://github.com/leanprover/hex-real-formula-theory/blob/main/HexRealFormulaTheory/OVERVIEW.md)
walks through a worked example.

# Quickstart

Add to your `lakefile.toml`:

```toml
[[require]]
name = "hex-real-formula"
git = "https://github.com/leanprover/hex-real-formula.git"
rev = "main"
```

```lean
import HexRealFormula

open Hex Hex.RealFormula

-- x² + 2*a*x - 3 ≤ 0. Coordinate 0 is the free parameter a; coordinate 1 is x.
def inequality : QF 2 :=
  .atom ⟨MvPoly.X 1 ^ 2 + MvPoly.C 2 * MvPoly.X 0 * MvPoly.X 1 - MvPoly.C 3, .le⟩

-- ∃ x, x² + 2*a*x - 3 ≤ 0: one free parameter, so arity 1.
def problem : Prenex 1 := .quant .existsReal (.matrix inequality)

#guard inequality.degree 1 == 2
#guard inequality.support == [0, 1]
#guard problem.toView.prefix == [.existsReal]
-- Exact rational evaluation at a = 7/3, x = 0.
#guard inequality.evalRat (fun i => if i == 0 then 7/3 else 0)
-- The kernel list form round-trips.
#guard QF.ofKernel? inequality.toKernel == some inequality
-- The atom depends on a, so coordinate 0 cannot be dropped.
#guard (inequality.drop? 0).isNone
```

The arity of `Prenex n` counts its free parameters. Coordinates list the
free parameters first, then the bound variables from the outermost binder
inwards, so the matrix of `problem` has two coordinates. Interpretation never
universally closes the free parameters.

# Functionality

- `Poly n` is `MvPoly n Int` under the lexicographic monomial order; an
  `Atom n` compares one with zero by `Cmp` (`eq`, `ne`, `lt`, `le`, `gt`,
  `ge`). `QF n` is the quantifier-free language (`atom`, `tt`, `ff`, `not`,
  `and`, `or`, `iff`), with `imp` as a derived constructor.
- `QF` operations: structural equality, `nodeCount`, `polys`, `support`,
  `degree`, `map`, `rename`, `lift`, `drop?`, `moveLast?`, `nnf` and exact
  `evalRat`. `degree i` is the largest exponent of coordinate `i` after
  normalization, and zero for the zero polynomial. `rename` maps source
  coordinates to target coordinates and permits collisions. `drop?` succeeds
  only when no atom depends on that coordinate; `moveLast?` exchanges the
  selected coordinate with the last one.
- `Prenex n` puts a list of `Quantifier`s (`existsReal`, `forallReal`) in
  front of a `QF` matrix; `Sentence` is `Prenex 0`. `toView` and `ofView`
  convert to and from an explicit prefix and matrix. `rename` acts on the free
  parameters only. `swap?` exchanges two adjacent quantifiers only when they
  are of the same kind, and rejects an existential next to a universal.
- `Kernel.QF`, `Kernel.Prenex` and `Kernel.Dag` are the list-form encodings,
  carrying a format version and explicit arity. `QF.ofKernel?` validates every
  exponent-vector length (including zero terms and unused branches) before
  normalizing; `Dag.decode` checks that every node refers only to earlier
  nodes and valid inputs. A validated list formula evaluates with list
  arithmetic, which is what kernel reduction runs.
- `evalRat` evaluates a quantifier-free formula at an exact rational point.
  It does not decide real quantifiers by searching the rationals: `∃ x : ℝ,
  x² = 2` is true but has no rational witness.

# Verification

The proofs that need the real numbers, including `QF.evalRat_correct`,
`QF.kernel_correct` and the correctness of `nnf`, `rename`, `drop`,
`moveLast`, `swap?` and prenex conversion, are in
[`hex-real-formula-theory`](https://github.com/leanprover/hex-real-formula-theory).
This library proves that the kernel encodings decode back to the formula
they came from:

```lean
theorem QF.ofKernel_toKernel (p : QF n) : ofKernel? p.toKernel = some p

theorem Prenex.ofKernel_toKernel (p : Prenex n) : ofKernel? p.toKernel = some p
```

`Dag.decode` and the DAG form are checked at decode time but have no
correctness theorem of their own.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo, not in this published mirror. Contributions are welcome as pull
requests to the `SPEC/` directory: describe the behaviour you want and leave
the implementation to the maintainer.
