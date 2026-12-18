# hex-coverings

Quantifier-free satisfiability over `ℝ` in several variables by
model-constructing search with cylindrical cell explanations, specified in
[HexCoverings/SPEC/hex-coverings.md](https://github.com/kim-em/hex-dev/blob/main/HexCoverings/SPEC/hex-coverings.md). The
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
`RealAlgebraicNumber` coordinates, a covering tree, or `unknown` with a
reason, which is an internal error or a formula undetermined at a full sample.
The search has no cell budget.

The algorithm is the cylindrical algebraic coverings search of Ábrahám,
Davenport, England and Kremer (JLAMP 2021). Over a sample prefix it covers
the next coordinate by stack cells. A cell either falsifies the formula
because every polynomial of a three-valued justification has invariant sign
(a conflict), or it carries a recursive covering of the next coordinate. The
recursive covering generalizes to the cell through **Collins** projections of
its children's boundary polynomials: by default (`Budget.characterization :=
.covering`) of each member alone and of the pairs the covering characterization
requires, or with `.full` of their whole union, together with the children's
lower polynomials. An exported certificate uses
McCallum's projection when its checks (a McCallum basis at every level, no
member nullified at a child's point) pass, and Collins' otherwise. Top-level conjunct atoms contribute their false cells
directly, and redundant cells are pruned before each projection.

- `Poly.coeffsIn`, `reductaIn`, `derivIn`, `normalize` and `factors` give the
  recursive view of `RealFormula.Poly n` in a chosen coordinate. Factoring
  uses the checked bounded `HexMvFactor` factorizer.
- `collinsRaw` and `project` give the Collins projection of a family in a
  chosen coordinate, before and after factoring. They are `HexResultant`'s
  `collinsProjectionWith` of the dense views (`Poly.toDense k`), whose theory
  companion identifies it with Tau Ceti's `Finset.collinsProjection` up to
  the sign of each member, with
  principal subresultant coefficients evaluated by Laplace expansion
  (`Poly.detSquare`, a kernel-only specification), which the kernel reduces
  during replay; compiled code reads them off Brown runs.
- `specialize`, `rootsOver` and `nullified` lift over a canonical sample,
  with exact rational and integer fast paths. With one irrational
  coordinate `γ`, `Sample.eval` and `Sample.sign` compute in `ℚ(γ)`.
  Integer polynomials are isolated by irreducible factor, skipping factors
  whose Sturm count of real roots is zero (`realRootsZ`). Over an irrational prefix,
  `rootsOver` selects the stack boundaries among the real roots of the
  integer `eliminant` (resultants with the prefix's minimal polynomials),
  by interval exclusion and an exact zero test (a gcd over `QAdjoin` when one
  coordinate is irrational); `realRoots` (`RealAlgebraicPoly.roots`) is the
  fallback. `ratBetween` chooses a simple rational in a gap from rational
  bounds of its ends, falling back to the exact midpoint.
- `holdsAt` evaluates a formula exactly at a full sample.

The search is untrusted producer code. Certificates and their kernel checkers
are separate, and are specified in the SPEC.

## Model certificates

`solve φ` searches, exports and self-checks a certificate: a `ModelCert`
that `checkModel n φ.kernelBody` accepts, a `Covering.RefutationCert` that
`Covering.checkRefutationWith op n φ.kernelBody` accepts for the projection
operator `op` it reports (McCallum's when it checks, otherwise Collins'), or
`unknown`.

- `LiteralSample` is a nonzero `m ∈ ℤ[t]` (squarefree as exported; the checker
  does not require it), dyadic endpoints
  `lo < hi` with `TaQ(m, 1; lo, hi) = 1` (an `IntTarskiCertificate`), and
  coordinates `aᵢ(θ)/dᵢ` with `dᵢ > 0`. `exportSample` uses `m = t` for a
  rational tuple; otherwise the field of the largest-degree coordinate when
  it contains the others, falling back to `QAdjoin.common`. When every
  coordinate is that coordinate or rational, its coordinates (`t` and
  constants) are read off without a power table.
- `SignWitness` gives the sign of `f` at the sample. With the cleared
  substitution `F(t) = Σ_e c_e ∏ aᵢ^{eᵢ} dᵢ^{Eᵢ-eᵢ}` (`Eᵢ` the degree in
  `xᵢ`), it supplies `c > 0`, `q`, `r` with `c · F = m · q + r`, and a Tarski
  certificate for `TaQ(m, r; lo, hi)`, which is `sign r(θ)` because `θ` is
  the only root in the interval. A zero remainder has sign zero.
- `checkModel n φ cert` checks the arity, the sample, one witness per atom
  in left-to-right order (`Kernel.atomPolys`), and evaluates `φ` from the
  witness signs. It multiplies and compares and never divides; it consumes
  the reifier's kernel term lists directly.

The theory companion proves
`checkModel n φ.kernelBody cert = true → ∃ ρ : Fin n → ℝ, φ.toProp ρ`
for `φ : QF n` (`HexCoveringsTheory.checkModel_sound_qf`, from
`checkModel_sound` for kernel bodies), from
`HexRealRootsTheory`'s Tarski root-sum theorem and the substitution
identity.

## Refutation certificates

`Covering.refutation φ cover` exports the search's covering tree and
`Covering.checkRefutation n φ cert` checks it (`HexCoverings/Covering.lean`).
This is the format `solve` and `nra` use. Each certificate is checked against
one projection operator (`Covering.checkRefutationWith op`); `refutationAuto`
exports with McCallum's projection and falls back to Collins'. It certifies the covering
characterization of Ábrahám, Davenport, England and Kremer: each chain point
has one defining polynomial, child cells are sections and sectors over chain
indices, and `req` holds a product identity for every member of the
projections of the required singletons and pairs (`Covering.required`),
which the checker recomputes from the covering.

The `Cert` format below (`Cert.refutation`, `Cert.checkRefutation`,
`HexCoverings/Refute.lean`) instead stores the Collins projection of each
whole family; its points, facts and product identities are shared.

- A `Cover` of level `k + 1` covers `x_k` over its ancestor cells. It stores
  its family (members in `k + 1` variables), a product identity
  `c · q = d · ∏ fᵢ^{eᵢ}` into ancestor subfamilies for every nonzero member
  `q` of `HexResultant`'s `collinsProjectionWith` of the family (main
  variable moved to coordinate `0`), a sorted chain of boundary values, its
  children, and a child containing each chain cell.
- Cells are root-index syntax: `Cell.root k a` is the root of index `a` of
  member `k`; `Cell.sector lo hi` lies strictly between two such bounds. Each
  child has a subfamily, which contains its bounds, and a point in the cell.
  A sector is valid when no nonzero subfamily member has a root strictly
  between its bounds, read from counts at the bounding chain points.
- A `Point` is a literal sample with `Fact`s: for a member of level `j`, a
  signed remainder sequence of its specialization over `ℚ(θ)`
  (`HexCoverings/RootCount.lean`), checked by integer identities modulo `m`,
  with signs at a dyadic bracket around coordinate `j - 1`. A fact yields
  the number of distinct real roots, the number below the coordinate, and
  whether the coordinate is a root. Every point must lie in every ancestor
  cell, so no two presentations of a real point are compared.
- A conflict child gives sign witnesses at its point for atoms of level at
  most `k + 1`, each factored over the path, and `φ` must be false in
  Kleene evaluation with the other atoms unknown.

Both checkers are proved sound (`HexCoveringsTheory.Covering.checkRefutation_sound`,
its McCallum variant `HexCoveringsTheory.Covering.checkRefutationMc_sound`,
and `HexCoveringsTheory.checkRefutation_sound`):
`checkRefutation n φ.kernelBody cert = true → ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ`.
The compiled checker accepts every `unsat` fixture, and the kernel replays
refutations: the projection's determinant is Laplace expansion, which the
kernel reduces structurally; a kernel-reducible Bareiss elimination with a
fuel-bounded exact quotient is within 10% of it on the corpus projections
(`HexCoverings/Projection.lean`).

## Verification

```sh
lake build HexCoverings HexCoverings.Conformance hexcoverings_emit_fixtures
.lake/build/bin/hexcoverings_emit_fixtures > /tmp/coverings.jsonl
python3 scripts/oracle/coverings_z3.py /tmp/coverings.jsonl
```

The fixtures hold the SPEC's sample corpus, small classical instances and a
seeded random family. The pinned Z3 4.15.4.0 oracle decides each formula
independently and checks every model at the unique root of each
coordinate's isolating interval; `unsat` records must report a checked
refutation certificate.
