# hex-coverings

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-coverings` decides whether a system of polynomial constraints in
several real variables has a solution, by the cylindrical algebraic
coverings search of Ábrahám, Davenport, England and Kremer. A satisfiable
formula gets an exact algebraic model; an unsatisfiable one gets a covering
of `ℝⁿ` by cells on each of which the formula is false. Both come with
certificates and Boolean checkers that run as compiled code and by kernel
reduction. It depends on
[`hex-real-formula`](https://github.com/kim-em/hex-dev/tree/main/HexRealFormula),
[`hex-mv-poly`](https://github.com/leanprover/hex-mv-poly),
[`hex-mv-gcd`](https://github.com/kim-em/hex-dev/tree/main/HexMvGcd),
[`hex-mv-factor`](https://github.com/kim-em/hex-dev/tree/main/HexMvFactor),
[`hex-poly`](https://github.com/leanprover/hex-poly),
[`hex-resultant`](https://github.com/leanprover/hex-resultant),
[`hex-real-roots`](https://github.com/leanprover/hex-real-roots),
[`hex-real-algebraic`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraic)
and [`hex-number-field`](https://github.com/leanprover/hex-number-field).
The soundness proofs of the checkers and the `nra` tactic are in
[`hex-coverings-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCoveringsTheory).
A technical overview of the search and the certificate formats is in
[OVERVIEW.md](https://github.com/kim-em/hex-dev/blob/main/HexCoverings/OVERVIEW.md).

# Quickstart

`hex-coverings` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexCoverings`.

```lean
import HexCoverings

open Hex Hex.RealFormula Hex.Coverings

def x : RealFormula.Poly 2 := MvPoly.X 0
def y : RealFormula.Poly 2 := MvPoly.X 1

-- Two unit circles, centred at 0 and 1, meet above the axis at (1/2, √3/2):
-- `solve` returns an exact model certificate, and the checker accepts it.
def φ : QF 2 := .and (.atom ⟨x * x + y * y - 1, .eq⟩)
  (.and (.atom ⟨(x - 1) * (x - 1) + y * y - 1, .eq⟩) (.atom ⟨y, .gt⟩))
#guard match solve φ with | .sat c => checkModel 2 φ.kernelBody c | _ => false

-- The real root of x⁵ - x - 1 is not expressible by radicals; the model is exact.
def χ : QF 1 := .atom ⟨MvPoly.X 0 ^ 5 - MvPoly.X 0 - 1, .eq⟩
#guard match solve χ with | .sat c => checkModel 1 χ.kernelBody c | _ => false

-- `(x - y)² < 0` has no real solution: a covering of ℝ² refutes it.
def ψ : QF 2 := .atom ⟨(x - y) * (x - y), .lt⟩
#guard match solve ψ with
  | .unsat op c => Covering.checkRefutationWith op 2 ψ.kernelBody c | _ => false
```

# Functionality

- `search φ budget` decides `∃ ρ : Fin n → ℝ, φ ρ` for a quantifier-free
  `φ : QF n`. It returns an exact model with `RealAlgebraicNumber`
  coordinates, a covering tree, or `unknown` on an internal error; it never
  returns `unsat` then. There is no cell, sample, degree or determinant budget:
  `searchWithStatsM` runs a caller's `tick` in its long loops, so a tactic stops it at
  `maxHeartbeats`.
- `solve φ budget` searches, exports and self-checks a certificate: a
  `ModelCert` that `checkModel` accepts, or a `Covering.RefutationCert`
  together with the projection operator it was exported for, which
  `Covering.checkRefutationWith op` accepts. `solveM` runs a caller's `tick` before
  each sample, so a tactic can stop a long search.
- `checkModel n φ cert` checks a literal sample (an integer polynomial,
  squarefree as exported, with an isolating interval and the coordinates as polynomials in
  its root) and one sign witness per atom, by integer arithmetic only.
- `Covering.refutation` exports a covering tree, and
  `Covering.checkRefutationWith op` checks it against one projection
  operator; `Covering.refutationAuto` exports with McCallum's projection and
  falls back to Collins' when McCallum's checks fail. The checker verifies projection product identities, root
  counts at sample points from signed remainder sequences, and for each leaf
  sign witnesses that make the formula false. `Cert.refutation` and
  `Cert.checkRefutation` are a second format that stores the Collins
  projection of each family.
- The building blocks are exposed: `project` and `collinsRaw` (the Collins
  projection in a chosen coordinate), `specialize`, `rootsOver`,
  `realRootsZ` and `eliminant` (lifting over a sample), `ratBetween`
  (simplest rational in a gap, or the exact midpoint when bounded refinement
  does not separate the ends), `exportSample`, and `holdsAt` (exact
  evaluation at a sample).

# Verification

`search` and `solve` are untrusted producer code, with no correctness or
completeness theorem: their answers are trusted only through the checkers.
Both checkers are proved sound in
[`hex-coverings-theory`](https://github.com/kim-em/hex-dev/tree/main/HexCoveringsTheory)
from the Collins and McCallum delineability theorems proved in
[Tau Ceti](https://github.com/TauCetiProject/TauCeti):

```lean
theorem checkModel_sound {n : Nat} {φ : Kernel.Body} {cert : ModelCert}
    (h : checkModel n φ cert = true) : ∃ ρ : Fin n → ℝ, φ.toProp ρ

theorem checkRefutation_sound {n : ℕ} {φ : Kernel.Body} {cert : RefutationCert}
    (h : checkRefutation n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ
```

The second is `HexCoveringsTheory.Covering.checkRefutation_sound`, for the
covering format under Collins' projection, and
`HexCoveringsTheory.Covering.checkRefutationMc_sound` is its McCallum
counterpart; `solve` and `nra` use this format. The `Cert` format has the same
statement as `HexCoveringsTheory.checkRefutation_sound`. Conformance fixtures
are compared against Z3's `nlsat`, and every `unsat` record must carry a
refutation certificate that the compiled checker accepts.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
