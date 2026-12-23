# hex-cad

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-cad` decides first-order formulas over `ℝ` built from polynomial
equations and inequalities, with any alternation of quantifiers, by
cylindrical algebraic decomposition (CAD). It eliminates the quantifiers of
a prenex formula, returning an equivalent quantifier-free formula in the
free variables, builds full sign-invariant decompositions for exploring
semialgebraic sets, and exports quantifier-elimination certificates with a
Boolean checker. It depends on
[`hex-coverings`](https://github.com/kim-em/hex-dev/tree/main/HexCoverings), whose
Collins projection, lifting and exact sample evaluation it reuses, and on
[`hex-real-formula`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormula). The
soundness proof of the checker and the `cad` tactic are in
[`hex-cad-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCADTheory).

# Quickstart

`hex-cad` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexCAD`.

```lean
import HexCAD

open Hex Hex.RealFormula Hex.CAD

def x : RealFormula.Poly 2 := MvPoly.X 0
def y : RealFormula.Poly 2 := MvPoly.X 1

-- `∃ y, x² + y² < 1` eliminates to a formula in `x` that holds exactly on `-1 < x < 1`.
def disc : Prenex 1 := .quant .existsReal (.matrix (.atom ⟨x * x + y * y - 1, .lt⟩))
#guard match qe disc with
  | .ok r => [(-2 : Rat), -1, 0, 1].map (fun q => r.formula.evalRat fun _ => q)
      == [false, false, true, false]
  | .error _ => false

-- `∀ x ∃ y, y² = x ∨ x < 0` is true, and `certify` exports a certificate that checks.
def sqrt : Prenex 0 := .quant .forallReal (.quant .existsReal
  (.matrix (.or (.atom ⟨y * y - x, .eq⟩) (.atom ⟨x, .lt⟩))))
#guard truthValue sqrt matches .ok true
#guard match Cert.certify sqrt with | .ok (_, S, c) => Cert.checkQE S c | .error _ => false
```

# Functionality

- `qe φ opts` returns a quantifier-free formula equivalent to `φ : Prenex n`
  over its `n` free coordinates; `truthValue` decides a sentence; `decompose`
  builds the full Collins decomposition of `ℝᴺ` sign-invariant for a family
  of polynomials, with its cell samples (`Decomposition.samples`).
- `Projection.build` files the normalized factors by main variable and
  projects each level with Collins' operator (`Coverings.project`). The
  factorizer is bounded and may return reducible factors; the decomposition is
  still sign-invariant for the input family. Hong's augmented projection closes the free levels
  under derivatives. McCallum's and Lazard's operators are optional
  (`Options.operator`); if some level refuses the chosen operator, the whole
  run is repeated with Collins'.
- `liftStack` builds the stacks over each sample, sampling sectors at
  simplest rationals (or an exact algebraic midpoint when bounded refinement
  does not separate the ends) and sections at exact algebraic roots, records the
  factor signs of each cell, and folds `∃`/`∀` over the bound levels. Partial
  mode (Collins and Hong), the default, skips cells whose truth value is
  already fixed.
- `solution` describes the true free cells by sign conditions on the
  free-level projection factors (Brown's construction), retrying with the
  augmented projection when the plain one is not projection-definable.
- `Cert.certify` runs the elimination and exports a `QECert`, under the
  export degree and fuel limits of the shared `Coverings.Budget`; `Cert.checkQE`
  checks a certificate for `Q y. φ (x, y) ↔ ψ x` by projection product
  identities, root counts and sign evidence at literal samples.
- `qeRunM`, `Projection.buildM` and `liftStack` take an explicit
  `tick : m Unit`, run before every projection level, factorization,
  Brown step of a Collins pair (`pscsM`; self pairs run none), resultant
  evaluated through `Poly.pscM`, primitivity resultant and lifted cell. `Cert.proveM`
  eliminates under a chosen operator and certifies a stated answer, rerunning
  with Collins' operator when the certificate does not export or check. The `cad` tactic passes
  `Core.checkSystem`; the pure functions are the `Id` instances at `pure ()`.

# Verification

`qe`, `truthValue`, `decompose` and `Cert.certify` are untrusted producer
code with no correctness theorem of their own; an answer is trusted only
when `Cert.checkQE` accepts its certificate.
[`hex-cad-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCADTheory) proves the
checker sound for certificates under Collins', McCallum's and Lazard's
operators. A McCallum or Lazard run of `Cert.certify` that fails, or whose
certificate does not export or check, is rerun with Collins' operator. Full
decompositions from `decompose` have no certificate yet and are provided for
executable use only. Conformance fixtures are compared against Z3 under
each operator.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
