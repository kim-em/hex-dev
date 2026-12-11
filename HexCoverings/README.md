# hex-coverings

Quantifier-free satisfiability over `ℝ` in several variables by
model-constructing search with cylindrical cell explanations, specified in
[SPEC/Libraries/hex-coverings.md](../SPEC/Libraries/hex-coverings.md). The
library is Mathlib-free and incubating in the
[Hex monorepo](https://github.com/kim-em/hex-dev).

```lean
import HexCoverings

open Hex Hex.RealFormula Hex.Coverings

def x : RealFormula.Poly 2 := MvPoly.X 0
def y : RealFormula.Poly 2 := MvPoly.X 1

-- `(x - y)² < 0` has no real solution: the search returns a covering.
#guard match search (.atom ⟨(x - y) * (x - y), .lt⟩ : QF 2) with
  | .unsat _ => true | _ => false

-- `x² = 2 ∧ y² = x ∧ y > 0` has the exact model `(√2, ⁴√2)`.
#guard match search (.and (.atom ⟨x * x - 2, .eq⟩)
    (.and (.atom ⟨y * y - x, .eq⟩) (.atom ⟨y, .gt⟩)) : QF 2) with
  | .sat m => holdsAt m (.atom ⟨y * y - x, .eq⟩ : QF 2) | _ => false
```

## Search

`search φ budget` decides `∃ ρ : Fin n → ℝ, φ ρ` for `φ : QF n`, assigning
coordinates in index order. It returns an exact model of canonical
`RealAlgebraicNumber` coordinates, a covering tree, or `unknown` when the
budget is exhausted. It never returns `unsat` on exhaustion.

The algorithm is the cylindrical algebraic coverings search of Ábrahám,
Davenport, England and Kremer (JLAMP 2021). Over a sample prefix it covers
the next coordinate by stack cells. A cell either falsifies the formula
because every polynomial of a three-valued justification has invariant sign
(a conflict), or it carries a recursive covering of the next coordinate. The
recursive covering generalizes to the cell through the **Collins** projection
of its children's boundary polynomials, so explanations rest only on the
Collins delineability theorem the SPEC cites, not on McCallum's
well-orientedness. Top-level conjunct atoms contribute their false cells
directly, and redundant cells are pruned before each projection.

- `Poly.coeffsIn`, `reductaIn`, `derivIn`, `normalize` and `factors` give the
  recursive view of `RealFormula.Poly n` in a chosen coordinate. Factoring
  uses the checked bounded `HexMvFactor` factorizer.
- `Poly.psc f g df dg j` is the `j`-th principal subresultant coefficient of
  two dense views (`Poly.toDense k`) at formal degrees `df`, `dg`. It is
  `HexResultant`'s scalar minor `coeffMinorAt df dg j j f g`, evaluated by
  fraction-free elimination with checked `HexMvGcd` exact division.
  `collinsRaw` and `project` give the Collins projection over the reducta,
  before and after factoring; a failed exact division returns `none`.
- `specialize`, `rootsOver` and `nullified` lift over a canonical sample,
  with exact rational and integer fast paths. Over an irrational prefix,
  `rootsOver` selects the stack boundaries among the real roots of the
  integer `eliminant` (resultants with the prefix's minimal polynomials),
  by interval exclusion and an exact zero test (a gcd over `QAdjoin` when one
  coordinate is irrational); `realRoots` (`RealAlgebraicPoly.roots`) is the
  fallback. `ratBetween` chooses the simplest rational in a gap.
- `holdsAt` evaluates a formula exactly at a full sample.

The search is untrusted producer code. Certificates and their kernel checkers
are separate, and are specified in the SPEC.

## Model certificates

`solve φ` searches, exports the model and returns a `ModelCert` that
`checkModel n φ.kernelBody` accepts, or the covering tree, or `unknown`.

- `LiteralSample` is a nonzero squarefree `m ∈ ℤ[t]`, dyadic endpoints
  `lo < hi` with `TaQ(m, 1; lo, hi) = 1` (an `IntTarskiCertificate`), and
  coordinates `aᵢ(θ)/dᵢ` with `dᵢ > 0`. `exportSample` uses `m = t` for a
  rational tuple; otherwise the field of the largest-degree coordinate when
  it contains the others, falling back to `QAdjoin.common`.
- `SignWitness` gives the sign of `f` at the sample. With the cleared
  substitution `F(t) = Σ_e c_e ∏ aᵢ^{eᵢ} dᵢ^{Eᵢ-eᵢ}` (`Eᵢ` the degree in
  `xᵢ`), it supplies `c > 0`, `q`, `r` with `c · F = m · q + r`, and a Tarski
  certificate for `TaQ(m, r; lo, hi)`, which is `sign r(θ)` because `θ` is
  the only root in the interval. A zero remainder has sign zero.
- `checkModel n φ cert` checks the arity, the sample, one witness per atom
  in left-to-right order (`Kernel.atomPolys`), and evaluates `φ` from the
  witness signs. It multiplies and compares and never divides; it consumes
  the reifier's kernel term lists directly.

The theory companion's target is
`checkModel n φ.kernelBody cert = true → ∃ ρ : Fin n → ℝ, φ.toProp ρ`, from
`HexRealRootsTheory`'s Tarski root-sum theorem and the substitution
identity.

## Verification

```sh
lake build HexCoverings HexCoverings.Conformance hexcoverings_emit_fixtures
.lake/build/bin/hexcoverings_emit_fixtures > /tmp/coverings.jsonl
python3 scripts/oracle/coverings_z3.py /tmp/coverings.jsonl
```

The fixtures hold the SPEC's sample corpus, small classical instances and a
seeded random family. The pinned Z3 4.15.4.0 oracle decides each formula
independently and checks every model at the unique root of each
coordinate's isolating interval.
