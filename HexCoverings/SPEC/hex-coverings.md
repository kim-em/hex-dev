# hex-coverings

Quantifier-free satisfiability over `ℝ` in several variables, by
cylindrical algebraic coverings search: over a sample prefix the search covers
the next coordinate by cells, and it learns no clauses. A universal goal is
proved by refuting its negation; an existential goal by an exact algebraic
model. Search is untrusted. The kernel checks literal algebraic evidence and a
covering tree. Together with
[hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md), this is the
family's multivariate nonlinear real arithmetic (`nra`) procedure. The goal is
the first executable, kernel-checked multivariate `nra` procedure in a proof
assistant. Quantifier elimination with alternations is full
CAD ([hex-cad](../../HexCAD/SPEC/hex-cad.md)), which reuses
this library's projection, lifting and certificate machinery.

The theory companion `hex-coverings-theory` is specified in
[hex-coverings-theory](../../HexCoveringsTheory/SPEC/hex-coverings-theory.md).

## Placement and dependencies

`HexCoverings`, namespace `Hex.Coverings`, is Mathlib-free. It owns search,
export, literal certificates and their Boolean checkers. It consumes
[hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md), `HexMvPoly`, `HexMvGcd`,
`HexMvFactor`, `HexResultant`, `HexRealRoots`, `HexRealAlgebraic` and
`HexNumberField`. The deferred cell explanation below will add
[HexSturm](../../HexSturm/SPEC/hex-sturm.md) when a module first imports it. Projection uses
`toUnivariate` and subresultants over multivariate coefficients. Lifting can
use `RealAlgebraicPoly.roots`. Factorization and canonical algebraic
arithmetic run in the producer, never during replay.

`HexCoverings` sets `precompileModules`: `nra` and `cad` run the search and
the export during elaboration, and without the flag the `nra` tactic tests and
the conformance checks take about twice as long
([measurement](../../reports/20261216-real-arith-precompile.md)).

`HexCoveringsTheory` depends on `HexCoverings`, `HexRealFormulaTheory`,
`HexMvPolyTheory`, `HexRealRootsTheory` and `HexResultantTheory` (the
`libraries.yml` entry; others are transitive), plus Mathlib and Tau Ceti. It owns real cell
semantics, the glue to the Tau Ceti theorems, checker soundness, export
correspondence and tactic proof construction. The orchestration adapter may
depend on `HexVirtualSubstTheory` and `HexRCF`. Neither shared formula library
depends on coverings. Emitted theorems may depend only on `propext`,
`Classical.choice` and `Quot.sound` (audited with `#print axioms`); no
`native_decide`, `Lean.ofReduceBool`, new axiom or trusted extern.

With the LRAT path (deferred, #11383), the propositional part uses a
kernel-reducible LRAT checker. Lean's
`bv_decide` discharges proofs natively and its LRAT parser does not reduce in
the kernel, so solver output is parsed by the untrusted producer and quoted as
literal CNF and LRAT actions. Reuse `Std.Tactic.BVDecide.LRAT.check` and its
soundness theorem if it reduces under `decide +kernel` on the pinned
toolchain. Otherwise `HexCoverings` owns a list-form LRAT checker. A covering
tree is the alternative to LRAT.

## Formula language and tactic routing

Input is `Hex.RealFormula.QF n` (six comparisons of integer polynomials with
zero, Boolean connectives), produced by the shared reifier with its proved
equivalence to the Lean goal. There is no second source AST. Internal root
and cell predicates are certificate atoms, not user syntax.

`solve : QF n → Budget → Outcome n` returns `sat ModelCert`,
`unsat (op : Covering.Operator) (cert : Covering.RefutationCert)` or
`unknown (reason : String)`, for the question
`∃ ρ : Fin n → ℝ, φ.toProp ρ`. Refuting `¬G` proves `∀ ρ, G ρ`. A model of
`G` proves `∃ ρ, G ρ`. A model of `¬G` is a counterexample, not a proof.

The `nra` tactic is the coverings backend's front end. It proves a
quantifier-free goal under a block of universal or a block of existential
real quantifiers, by kernel replay of a refutation of the negation or of a
model certificate. A negated existential `¬∃ x : ℝ, P x`, also under the
universal block, is read as `∀ x, ¬P x` by `not_exists`. A universal goal uses the hypotheses of the local context
that reify quantifier-free; an existential goal uses none. A counterexample,
or the absence of a model, refutes the goal only when no hypothesis was
dropped. Otherwise `nra` reports the goal undecided and names each dropped
hypothesis with why it was not used.

A counterexample names each coordinate's value. A rational coordinate is
printed exactly while the bit lengths of its numerator and denominator sum to
at most `printBits = 32768`; beyond that it is printed as `≈ ±2^e`, within a
factor of two and marked as approximate, because the decimal conversion is
quadratic in the length (on the shared host, about 29 ms for a 32768-bit
integer, 59 ms at 49152 bits and 1.5 s at 262144). An irrational coordinate is printed to six
decimal places, or as `is irrational` when its coefficients or generator are
large.

No budget makes `nra` decline a goal for the length of its search: it has no
cell, sample or projection-degree budget and no bound on projection
determinants, and a long search stops at `maxHeartbeats` (see § Search,
termination and fall-through). The `Budget` keeps two uninterruptible-evaluation
guards of the export, `exportDegree` and `exportFuel`; a run that stops at one
of them says which, with its value. Before it searches, `nra` (like `cad`)
declines a goal whose dense coefficients exceed the guard
`Hex.Reflect.denseLimit`, and the search declines a projection whose dense
coefficients exceed the same limit
(`Budget.projectionSize`; § Search, termination and fall-through).
Front ends call the entry point `Hex.Coverings.Tactic.nra goal budget`, which
leaves the goal unassigned when it fails. Its `budget` defaults to `{}`, and
`rcf` passes none.

The combined front end is the `rcf` tactic of `HexRealTactic`. It reads the
shape of the goal and tries the univariate `rcf`, virtual substitution, `nra`
and `cad` in a measured order, falling through when one fails. `nra` stays available on its own for
conformance and comparison.

## The Tau Ceti lifting theorems

Cell correctness rests on three theorems of Tau Ceti, at the revision pinned in
`lake-manifest.json`: Collins delineability for Collins' operator, and
McCallum's and Lazard's lifting theorems for theirs. Collins delineability is
in `TauCeti/Geometry/RealAlgebraic/Projection/Delineability.lean`:

```lean
variable {A : Type*} [CommRing A] {n : ℕ} {φ : A →+* ℝ}
  {F : Finset (MvPolynomial (Fin n) A)[X]} {S : Set (Fin n → ℝ)}

theorem nonempty_delineation_of_signInvariant_collinsProjection (hS : IsPreconnected S)
    (h : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S) :
    Nonempty (Delineation fun (p : F) (x : S) ↦ p.1.map (MvPolynomial.eval₂Hom φ x.1))
```

The only hypotheses are a preconnected base and sign-invariance of the Collins
projection. No nonnullification, constant degree, squarefree basis or
well-orientedness is assumed. Taking `A = ℤ` gives integer coefficients
directly.

- `collinsProjection F` (`Projection/Collins.lean`): with `T` the union of
  the reducta of members of `F`, the coefficients of every `r ∈ T`,
  `psc r r' (deg r) (deg r') j`, and `psc r s (deg r) (deg s) j` for all
  ordered pairs `r, s ∈ T` (equal pairs included), for `0 ≤ j ≤ min`.
- `psc p q m n j = (subresultantMatrix p q m n j).det`
  (`RingTheory/Polynomial/Subresultant/Basic.lean`). The matrix puts the
  `q`-columns first, and row `i` reads degree `i + j`. It is not `signedPsc`.
  Degree arguments are the formal degrees of `r` and `s`, fixed before
  evaluation.
- `Delineation P` (`Stack/Delineation.lean`) is a common stack over the base:
  `count` continuous, strictly increasing `root` functions, a constant
  `multiplicity` of each root in each member, every root of a nonzero member
  is some `root i` (`exists_root_eq`), every root function is used
  (`exists_multiplicity_pos`), each member is identically zero or nowhere zero
  (`eq_zero_or_ne_zero`), constant degree (`natDegree_eq`), and
  sign-invariance on every section and sector (`signInvariant_sectionSet`,
  `signInvariant_sectorSet`).
- Cell lemmas: `isConnected_of_mem_stackCells` (`Stack/Basic.lean`),
  `Delineation.signInvariant_eval₂_of_mem_stackCells`, `Delineation.comp`,
  `SignInvariant.mono`, `sUnion_stackCells` and
  `iUnion_sectionSet_union_iUnion_sectorSet`.

McCallum's and Lazard's lifting theorems are over real coefficients, with
`[NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ)]` and
`F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))`, and over an analytic
submanifold of the base (`Projection/McCallum/Lifting.lean`,
`Projection/Lazard/Lifting.lean`):

```lean
theorem Finset.IsSquarefreeBasis.exists_delineation_orderAt_eq_of_mcCallumProjection
    (hB : F.IsSquarefreeBasis B) (hS : TauCeti.IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S)
    (hfiber : ∀ b ∈ B, ∀ x ∈ S, b.map (MvPolynomial.eval x) ≠ 0)
    (hproj : ∀ q ∈ F.mcCallumProjection B, ∀ x ∈ S, ∀ y ∈ S,
      q.orderAt x = q.orderAt y) :
    ∃ D : TauCeti.Delineation fun (b : B) (x : S) ↦ b.val.map (MvPolynomial.eval x.val),
      ∀ E ∈ TauCeti.stackCells S D.root,
        (∃ e, (e = d ∨ e = d + 1) ∧ TauCeti.IsAnalyticSubmanifold e E) ∧
        ∀ f ∈ F,
          (∀ y ∈ E, ∀ y' ∈ E, ((finSuccEquiv ℝ n).symm f).orderAt y =
            ((finSuccEquiv ℝ n).symm f).orderAt y') ∧
          TauCeti.SignInvariant
            (fun y ↦ MvPolynomial.eval y ((finSuccEquiv ℝ n).symm f)) E

theorem TauCeti.nonempty_lazardDelineation_of_lazardProjection (hB : F.IsSquarefreeBasis B)
    (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hproj : ∀ q ∈ F.lazardProjection B, ∀ x ∈ S, ∀ y ∈ S,
      q.lazardValuation x = q.lazardValuation y) :
    Nonempty (TauCeti.LazardDelineation
      (fun f : F ↦ rename finSuccEquivLast.symm ((optionEquivLeft ℝ (Fin n)).symm f.val)) S)
```

McCallum's theorem needs a squarefree basis `B` of the family, a preconnected
analytic base on which no member of `B` is nullified, and order-invariance of
McCallum's projection there. It gives a common stack whose cells are again
analytic submanifolds, on which every member of the family has constant order
and sign, so the hypotheses carry to the next level. The checker checks that
every member of each child has a nonzero specialization at the child's sample
(`Covering.childOK`), and the checked projections of the required families
extend this, for the same members, to the child's whole base cell (`child_mcGood`); the path invariant
is `McGood` (`HexCoveringsTheory/CoveringMcCallum.lean`, `lifting_mcCallum`). Lazard's theorem
needs no non-nullification: valuation-invariance of Lazard's projection gives
a Lazard delineation of the family, whose members may be nullified at points
of the base. `HexCoveringsTheory/Lazard.lean` applies it, and `cad`'s Lazard
operator uses that ([hex-cad](../../HexCAD/SPEC/hex-cad.md)).

The pinned revision also has an integer-coefficient projection
(`Projection/Integer.lean`), fibre lemmas (`Stack/Fiber.lean`),
`stackCells_comp` and `subresultant_eq_sturmSubresultantFactor_mul`, which Hex
does not use. Connectedness of sections and sectors is proved in Tau Ceti.

## Hex-local glue to the Tau Ceti theorems

The glue is bookkeeping, with no new mathematics. In dependency order:

- **O. Coordinate order.** The Hex formula language appends the new
  coordinate last (`Hex.RealFormula.append`, equal to `Fin.snoc`). The
  delineability theorem takes any family `F : Finset (MvPolynomial (Fin n) A)[X]`
  over any base `S ⊆ ℝⁿ`; only Tau Ceti's ambient cell lemma uses `Fin.cons`. So
  no coordinate reversal is needed. A level singles out its last variable with
  `MvPolynomial.finSuccEquiv' A (Fin.last n)`, which keeps the base in Hex
  order, and cells sit in `ℝ^(n + 1)` through `Fin.snoc`. On the Hex side,
  `recursiveMap (toUnivariate i cmp' p) = finSuccEquiv' R i (toMvPolynomial p)`
  for every `i`. The fibre of `finSuccEquiv' A (Fin.last n) f` over `x`
  evaluates at `t` to `f` at `Fin.snoc x t`. The projection correspondence (P) splits at coordinate `0`
  (`toUnivariate 0`, `finSuccEquiv`). It composes through
  `finSuccEquiv' R i = renameEquiv (Fin.cycleRange i) ≫ finSuccEquiv`: a Hex
  level's formula polynomials `G` are passed to P as
  `G.map (MvPoly.rename Mono.lex (Fin.last n).cycleRange)`, and the cells use
  the resulting family `(P.map (finSuccEquiv ℤ n ∘ toMvPolynomial)).toFinset`
  (`Cell.signInvariant_eval_rename`). Base coordinates keep their order.
- **R. Root index.** `IsIndexedRoot q a t` says that `q ≠ 0`, `t` is a root of
  `q`, and exactly `a` distinct real roots of `q` lie below `t`. Complete
  root counts at a sample certify this predicate. For a member `k` with
  `P k x ≠ 0`, `IsIndexedRoot (P k x) a t` holds exactly when
  `a < (rootIndices D k).card` and `D.root (rootEmb D k a) x = t`. Here
  `rootIndices D k` is the set of stack positions with positive multiplicity,
  and `rootEmb D k` is its increasing enumeration. Neither depends on `x`. A
  member nonzero at one sample is nonzero everywhere (`eq_zero_or_ne_zero`).
- **C. Cell identification.** A cell is `root k a` (a section) or
  `sector lo hi`, with boundaries `(k, a)` or infinite (`none`). Its
  checkable condition `Cell.Valid P x₀` at a sample `x₀` requires a nonempty
  fibre over `x₀`. For a sector it also requires that the fibre contains no
  root of a member that is nonzero at `x₀`. A valid cell equals a `sectionSet`
  or `sectorSet` of `D.root` over the whole base. So every member is
  sign-invariant on it, and it is connected over a connected base.
- **V. Fibre coverage.** If valid cells cover the fibre over `x₀`, they cover
  the cylinder over the base.
- **P. Projection correspondence.** Hex's literal subresultant minors equal
  Tau Ceti's `psc` up to a fixed sign and reindexing. HexResultantTheory has
  only `j = 0` (`coeffMinorAt_zero_eq_resultant`), with rows ordered top-down
  where Tau Ceti orders them bottom-up. Also: reducta as truncations, the
  derivative, `MvPoly ↔ MvPolynomial`, and checked scaling identities
  `c * q = q'` for a nonzero integer `c`, so sign-invariance of a stored
  representative `q'` gives that of `q`. This is the largest piece.

The level-facing forms are stated for the semantic cells `Cell.toSet` in
`ℝ^(n + 1)`: `Cell.signInvariant_eval₂` (and `Cell.signInvariant_eval` for Hex
integer polynomials), `Cell.isConnected_toSet` and `Cell.cover_toSet`. Each
assumes a preconnected base and sign-invariance of `F.collinsProjection` on it,
and obtains the delineation internally. The other premises are checked at one
sample: `Cell.Valid`, membership of the polynomial in `F` for sign-invariance,
and coverage of the sample fibre for coverage.

R, C and V are general facts about `Delineation` and may be upstreamed to Tau
Ceti. Nothing else is needed from the Tau Ceti roadmap for the first version.

Hex declares nothing in a `TauCeti.*` namespace, so a Tau Ceti repin cannot
collide with these names. Facts about Tau Ceti's `Delineation` and
`LazardDelineation` live in `HexCoveringsTheory.Delineation` and
`HexCoveringsTheory.LazardDelineation` (`rootIndices`, `rootEmb`,
`isIndexedRoot_iff`, `ofMembers`, `rootStack`, …), and HexCADTheory's in
`HexCADTheory.LazardDelineation` (`realPart`, `realPartDelineation`, `isStackCell`).
They are applied by name, for example `Delineation.rootIndices D k`, since dot
notation on a Tau Ceti structure reaches only Tau Ceti's own namespace.

## Literal samples and checked export

Search may store canonical `RealAlgebraicNumber` coordinates, lazy roots, a
shared number field or a tower. The certificate contains only integers,
naturals, dyadics, tags, lists and bounded references, with no canonical
`AlgebraicNumber` field, closure or unchecked proof parameter.

A sample tuple is a nonzero `m : ℤ[t]`, a dyadic interval `(l, u)`
containing exactly one root `θ` of `m`, and coordinates `aᵢ(θ)/dᵢ` with
`aᵢ : ℤ[t]` and positive integers `dᵢ`. Rational tuples use a degree-one `m`.
Irreducibility is not required, so `ℚ[t]/(m)` is not assumed to be a field.
Export produces a squarefree `m`, but `LiteralSample.check` does not require it:
Sturm–Tarski counts distinct roots, and `Enclose.sign` certifies a sign only
from a sign change of `m` across the interval, which a root of even
multiplicity does not give; there it returns `0`, and the producer falls back
to a Tarski certificate. A
Sturm certificate proves that `θ` exists and is unique. Substitution
identities `D * f(a₁/d₁, …, aₖ/dₖ) = m * q + r` in `ℤ[t]`, with an explicit
positive `D`, reduce signs of `f` at the sample to signs of `r(θ)`. A zero or
nonzero constant `r` has its own sign. The checker signs a nonconstant `r`
by bisecting `(l, u)` by the sign of `m` to `J = [lo/2^k, hi/2^k]`, across
which `m` changes sign, so `θ ∈ J`. It expands `N^d r((C + Y)/N)` with
`N = 2^(k+1)` and `C = lo + hi` and requires `|b₀| > Σ_{i≥1} |bᵢ| Pⁱ` with
`P = hi - lo`, which makes the sign of `b₀` the sign of `r` on `J`. This
runs in integer arithmetic within a fixed bisection budget and needs no
certificate data. Only when the bisection fails does `r` need a Tarski
certificate `TaQ(m, r; l, u) = sign r(θ)`. Root indices checked under these
substitutions distinguish conjugates.

Root counts at a sample (`Fact`, `RootCount.lean`) are first tried over `ℤ` when the stored
numerators of the first `j` coordinates, for a member of level `j`, are constant polynomials
(`Fact.checkQ`, `RationalCount.lean`); the substitution identities above then describe the
fallback. The exporter stores every coordinate of a rational tuple
so, and also a rational coordinate in the field of an algebraic tuple. The chain polynomials,
quotients included, must then have constant coefficients; the remainder identities are checked
in `ℤ[x]` without the multiples of `m`, and the signs at the bracket ends, at `±∞` and at the
sample coordinate are computed from the integer polynomials, so the fact's sign witnesses are
not read. `Point.counts` checks each fact by `Fact.checkAt`, which retries at the literal
sample (`Fact.check`) whenever `Fact.checkQ` returns `none`, so a certificate may mix rational
and algebraic samples, and a fact `Fact.check` accepts is accepted.

`exportSample (s : Array RAN) (degree : Nat := 64) (fuel : Nat := 12) :
Except String LiteralSample` produces this data from a search sample. Its
budgeted callers, `modelCert` and, through the ticked form `exportSampleM`,
`modelCertM` and the point export `pointOfM` of refutation and CAD
certificates, pass `Budget.exportDegree` and `Budget.exportFuel`, whose
defaults are the same. A rational tuple gets `m = t`, the interval `(-1, 1)` and coordinates
`qᵢ.num / qᵢ.den`, and neither guard applies. Otherwise `presentationWithin
degree` finds one number field `ℚ(γ)` for the coordinates or returns an error
naming `exportDegreeName` (§ Search, termination and fall-through), `m` is the
defining polynomial of `γ`, and `isolate` tries at most `fuel` intervals around
`γ`, at 8 bits of precision and then doubling it each time, until a Tarski
certificate gives `TaQ(m, 1; lo, hi) = 1`. If the fuel runs out, the export
returns an error naming `exportFuelName`. `modelCert (φ : Kernel.Body) (model :
Array RAN) (budget : Budget := {}) : Except String ModelCert` exports the model
under the budget's two guards and adds one `signWitness` per atom polynomial,
left to right (`Kernel.atomPolys`). `solve` reports an export error as
`unknown` and checks an exported model (`checkModelM`) before returning `sat`.
The ticked forms `exportSampleM` and `modelCertM` are described in § Search,
termination and fall-through. The final theorems do not depend on export: they check
the literal data. `export_sound`, that an accepted `exportSample` passes
`LiteralSample.check` and denotes the search tuple, is deferred (#11383).

## One cell explanation

This section is deferred with the LRAT path (#11383). `CellCert` is one theory explanation. It
contains:

1. the formula identity, arity and variable order, the signed literals being
   explained and the resulting clause (literals may be input atoms or root and
   cell atoms introduced earlier);
2. a sample prefix with its isolation and substitution certificates;
3. level families `P₁, …, Pₖ` of integer polynomials with projection
   witnesses, and a cell path of sections and sectors;
4. each finite boundary as (polynomial, distinct-root index), its position in
   the merged stack, and isolation, order, multiplicity and complete
   root-count evidence at the sample;
5. sign evidence for each family at the sample, shared across obligations.

In the `Cert` format each family must contain the full Collins projection of
the family above it, checked member by member through glue P. A subset check
is unsound. The covering characterization (below) instead checks the
projections of the required singletons and pairs, which the checker
recomputes from the covering itself. The
family of `x₀` lies over the single point of `ℝ⁰`, where every polynomial is
sign-invariant, so its projection is neither stored nor checked. Factoring
or removing content is allowed as storage only with checked product identities
that give the sign of every original member. Root isolation of a specialized
polynomial over `ℚ(θ)` replays Sturm sequences over the sample, using the
selected-root coefficient representation of [hex-sturm](../../HexSturm/SPEC/hex-sturm.md), with
specialized degree, squarefree part and multiplicity witnesses and complete
root counts. Interval arithmetic may certify a strict sign only after checked
containment excludes zero. It never certifies zero.

Cell facts are derived by induction on levels from `ℝ⁰`. Each accepted base is
nonempty and preconnected with the required sign-invariance, so delineability
applies at the next level, and glue R and C identify the described boundaries
with the common stack. A nullified member (all specialized coefficients zero)
is zero throughout the cylinder and contributes no boundary. Degree drops use
the full reducta projection.

## Clauses, coverings and soundness

Cell clauses and the LRAT refutation are deferred with `CellCert` (#11383);
refutations are covering trees. A cell predicate denotes the guarded root-index description. For a cell `C`
and signed literals `L₁, …, Lᵣ`, a checked explanation proves
`∀ ρ, ρ ∈ C → ¬(L₁ ρ ∧ … ∧ Lᵣ ρ)` from invariant signs and the Boolean
conflict, giving the clause `¬C ∨ ¬L₁ ∨ … ∨ ¬Lᵣ`. A false literal at the
sample alone is insufficient.

For LRAT (deferred, #11383), the CNF contains Tseitin definitions, cell clauses (each with its
explanation) and coverage clauses `¬B ∨ C₁ ∨ … ∨ Cₛ`, whose evidence is glue V
applied to children covering the fibre over the sample of `B`, including both
rays and every section. Children with different supports need a checked common
refinement. Learned resolvents cite LRAT derivations.

A `RefutationCert` is a finite covering tree. Each node
covers the next coordinate by certified sections and sectors, with endpoints
recorded. Leaves falsify the formula from checked signs. Overlaps are allowed.
Gaps, omitted endpoints and unproved base changes reject.

```text
checkCell_sound       : checkCell atoms c = true → ∀ ρ, clauseSem atoms c.clause ρ
checkRefutation_sound : checkRefutation n φ cert = true → ¬ ∃ ρ, φ.toProp ρ
checkModel_sound      : checkModel n φ cert = true → ∃ ρ, φ.toProp ρ
```

The only hypothesis is acceptance on the supplied formula and certificate.
`checkModel_sound` evaluates every atom at an exact literal sample and needs no
projection. `checkCell_sound` is deferred with the LRAT path (#11383); the
exact statements are in
[hex-coverings-theory](../../HexCoveringsTheory/SPEC/hex-coverings-theory.md). The tactic composes these with the reifier's equivalence.

### Covering characterization

`Cert.Cover` generalizes a covering over its base cell by the full Collins
projection of the union of its children's boundaries. `Covering.Cover`
(`HexCoverings/Covering.lean`) instead certifies the covering characterization
of Ábrahám, Davenport, England and Kremer, which projects only the families
needed to keep the covering's cells intact over the base cell:

- each chain point has one *defining polynomial*, a family member with its root
  index; child cells are sections and sectors over chain indices, and a child's
  members need not contain the defining polynomials of its bounds;
- the required families are the singletons of every child member and defining
  polynomial; the pairs of a child member `q` with the defining polynomial of
  each finite bound of its cell; and the pairs of consecutive distinct defining
  polynomials. A pair with a lower bound is omitted when `q` has no root at or
  below the bound's chain point, one with an upper bound when `q` has no root
  at or above it, and one with a section when `q` has no real root anywhere in
  the fibre over the sample (no root at or below and none at or above it); a
  zero specialization has no roots. A section pair is not omitted merely
  because `q` does not vanish at the section: over `0 < u < 2` the singleton
  projections of `q = x − (u + 1)` and `d = x − 2` are sign-invariant, yet `q`
  changes sign along the section `x = 2`;
- a singleton contributes its full Collins projection and a pair `{q, d}`,
  `q` before `d` in the family, the principal subresultant coefficients of
  each reductum of `q` with each reductum of `d`, which together contain the
  Collins projection of the pair up to sign (a reductum common to `q` and `d`
  may be paired twice). The full projection
  matters when degrees drop: for `u x² + x - 2` and `u x² + x - v` over
  `u = 0`, `1 < v < 3`, the roots `2` and `v` cross, which the singleton
  projections miss and the linear reducta's `v - 2` detects.

The search selects it with `Budget.characterization := .covering`, choosing
defining polynomials and pairs by the same rules, and `Covering.refutation`
exports trees of either characterization in this format. `solve` exports and
checks `Covering` certificates for either characterization, and `nra` replays
them; the tactic searches with the default, `.covering`. `Cert.Cover`
and `Cert.checkRefutation` remain as a checked format with their own soundness
theorem.

In paired AB/BA trials of `Cert` against `Covering` certificates on the 103
sweep instances proved, timed out or declined (`pairs-covering.jsonl`), both
prove 73 instances, and the paired ratio of elaboration plus kernel replay time
has median 1.015 and quartiles 0.94 and 1.09 over the 209 trials where both
prove. Over its two trials where both prove, `etcs_braking_2.01` (180 s with
`Cert`) takes 1.16 to 1.17 times as long with `Covering`, its kernel replay
1.18 to 1.25 times; in its third trial the `Covering` run exceeds the 300 s
budget where the `Cert` run proves it in 283 s. Rerun alone, four paired
trials one at a time (`pairs-covering-etcs.jsonl`), it proves in all eight runs
with ratios 0.84 to 1.15, median 0.94. Per component, its kernel check costs
the same in both formats except the required projection, about 3% of the
whole, which builds the singleton projections and the pair's cross terms
separately.

`Covering.checkRefutation_sound` (`HexCoveringsTheory/CoveringSound.lean`)
follows the soundness argument of the covering characterization. Over a good
path with base cell `S`:

- the checked identities make the Collins projection of every required family
  sign-invariant on `S`, so each required singleton and pair is delineated over
  `S` (`PairOK`);
- the defining polynomial of each chain point is delineated, so the chain
  point's root is a continuous function of the base (`chain_bound`), and the
  delineation of each pair of consecutive defining polynomials keeps
  consecutive chain points ordered over all of `S` (`chain_lt`);
- each child cell is then a section (the graph of a bound function) or a sector
  (the region between two ordered bound functions), hence connected;
- a child member `q` is sign-invariant on the child's cell. Its specialization
  is identically zero at every point of `S` or nonzero at every point. Over a
  sector, the delineation of a required pair `{q, d}` keeps constant the number
  of distinct roots of `q` at or below the lower bound, or strictly below the
  upper bound; for an omitted pair, the counts at its chain point show that `q`
  has no root on that side there, and the singleton delineation keeps the
  number of distinct roots of `q` constant. With the order of the bounds, the
  equality of the two counts checked at the bounding chain points
  (`checkSector`; at the child's sample when both ends are infinite) holds at
  every point of `S`, so `q` has no root inside the sector. On a section, `q`
  vanishes everywhere or nowhere on the graph by the same counts;
- every point of the cylinder over `S` lies in a chain cell, and so in the cell
  of the child assigned to that chain cell (`exists_assigned`).

So each child extends the path to a good path, and induction over the
covering tree gives `¬ ∃ ρ, φ.toProp ρ`.

Both checkers run the sector check of a child as `checkSectorWalk`. When the child's
members are strictly increasing, one walk along the family reads each member's
polynomial. It starts at each point's first fact of the level and takes the member's
count at each of the three points from the fact at the same position, using `lookup`
when that fact is missing or belongs to another member or level. Members out of order
fall back to `checkSector`. Every fact of a checked point is checked, so two facts of
one member at one point agree on every field the sector check reads
(`Cert.Coherent`, `HexCoveringsTheory.Point.counts_coherent`). Hence the walk accepts
exactly when `checkSector` does (`checkSectorWalk_eq`), whatever the order of members
and facts. The exporters list each child's members in increasing family-index order
without repeats; a point's facts of the covering's own level follow the family, after
the ancestor levels' facts. This order is a performance property only. The sector check
accepts members and facts in any order. In a `Covering` certificate, the member order
also fixes the order of `required`, and with it the positions of `req` and `certs`,
which the exporter computes from the exported children.

A `Covering` certificate is checked against one projection operator
throughout, fixed for the whole certificate: `Covering.checkRefutationWith op`
with `op : Covering.Operator` either `.collins` (`Covering.checkRefutation` is
`checkRefutationWith .collins`) or `.mcCallum`. Under McCallum's operator the
projection of each required family `{q}` or `{q, d}` is `mcProjection` of
`[q]` or `[q, d]`, which must accept it at every level, including the covering
of `x₀` whose products are unchecked (`Covering.requiredMcProjection`); the products
`req` match its members as they match `requiredProjection` under Collins'. In
addition every member of each child must have a nonzero specialization at the
child's point (`Covering.childOK`), so no member is nullified over the child's
base cell. `Covering.refutation φ cover budget op` exports either kind, and
`Covering.refutationAuto` exports with McCallum's operator, falling back to
Collins' for the whole certificate when McCallum's projection refuses a
required family, a product does not factor over the path, or the compiled
`checkRefutationWith .mcCallum` rejects the export. McCallum's projection
computes its resultants at every level, including the covering of `x₀`, so a
McCallum covering carries the subresultant-chain certificates of each required
family (the `certs` argument of `Cover.mk`, aligned with the required families, each `Covering.famCertsM`
of `[q]` or `[q, d]`), which `requiredMcProjection`
passes to `mcProjection`. A missing or rejected certificate leaves that
resultant to the Laplace determinant, so the certificates never change what is
checked (`Covering.projOK_certs`); compiled, that fallback expands a Sylvester
matrix of at most `2 × 2` directly and otherwise reads the resultant off Brown's
sequence or a closed form (`Chain.laplace_eq_impl`), and only the kernel expands larger
determinants. A
Collins covering carries none, and
exports as before. The exporter applies no determinant budget. The Laplace
determinant is unbounded, so under McCallum's operator `famCertsM` refuses (and the exporter falls back to Collins') when a resultant
whose Sylvester matrix is larger than `replayDetSize` has no accepted chain
certificate; neither export nor the replay of an exported certificate then
expands a large Laplace determinant (the checker itself does not bound the
fallback for a certificate with missing or rejected witnesses). With the chain certificates the degree-12 family of
`x⁴ + y⁴ + 1 > x y` replays under McCallum's operator. It returns the
operator with the checked certificate; `solve` and `nra` use it, and `nra`
replays `checkRefutationWith op` in the kernel.

`Covering.checkRefutationMc_sound` (`HexCoveringsTheory/CoveringMcCallum.lean`)
proves `checkRefutationWith .mcCallum n φ cert = true → ¬ ∃ ρ, φ.toProp ρ`,
with the path invariant `McGood` (`lifting_mcCallum`): the checked projection members have
constant order on the base cell, McCallum's lifting theorem delineates the
members not nullified there, and the non-nullification checked per child
carries the invariant to each child. Both operators instantiate the generic
`Covering.checkRefutationWith_sound`, and
`Covering.checkRefutationWith_sound_not` concludes `φ` everywhere from a
refutation of `¬ φ` under either operator.

In paired AB/BA trials of Collins' against McCallum's covering certificates
(with the Collins fallback) on the same 103 sweep instances
(`pairs-mccallum.jsonl`), both prove 70 instances and no instance is proved by
one only; the paired ratio of elaboration plus kernel replay time has median
0.984 and quartiles 0.92 and 1.08 over the 199 trials where both prove, and
peak memory is unchanged (median ratio 0.99). Every sampled McCallum-arm proof,
including the slowest, used McCallum's operator. `etcs_braking_2.01.redlog_global_0`
proves in two trials in each arm, in 100 to 107 s of elaboration in both. These runs
predate integer-point chain certificates and `famCertsM`, which change how chain
certificates are checked and when McCallum's export is refused.

## Search, termination and fall-through

Compiled search assigns coordinates in index order and, over each sample
prefix, covers the next coordinate by cells, each of which falsifies the
formula or carries a recursive covering. It learns no clauses. Another cell
construction, single-cell or levelwise, would not change the checked semantics.
The sample loop of a covering has no bound and ends: each sample is a
point no cell covers yet, and the cell added for it contains it and is a
union of cells of the stack, over the prefix, of the finite closure of the
atoms' factors under Collins projection and factorization. Deciding which
point is uncovered costs `O(e log e)` in the number `e` of endpoints, by binary
search and a difference array. The depth fuel is never exhausted (a recursive
call is made only below a full sample); its exhaustion is an internal error. Projection factors have no degree bound: for example,
`∀ x y, x ^ d + x + y ^ 2 + 2 > 0` searches in 25, 39, 82, 176 and 408 ms at
`d` = 40, 48, 64, 96 and 128 on one CPU, with at most 2.9, 4.3, 7.9, 17 and
36 ms between two ticks. Over the algebraic prefix of
`∀ x y, x ^ 2 = 2 → y ^ d + x * y + 3 > 0` the search runs for 900 s at
`d` = 32 to 128 with less than 0.1 s between two ticks, making 9·10⁶ ticks in
300 s at `d` = 128. At `d` = 130 and 160 it made fewer than 10⁴ ticks in 300 s:
above `eliminantCap` (here `d` ≥ 129) root isolation over such a prefix falls
back to `realRoots`, a single compiled call. That path does not depend on a
degree limit, since atom factors never had one.

Two *uninterruptible-evaluation guards* of `Budget` bound the export of samples
(`exportDegreeName`, `exportFuelName`). Unless it reads the coordinates off
(below), finding one number field for a sample's coordinates (`presentationWithin`)
may try the recovery in the field of the largest coordinate
(`QAdjoin.ofAlgebraics?`; when it is skipped is below) and, if that fails or is
skipped and the product of the coordinate degrees is within the guard, the
primitive-element search (`QAdjoin.common`). On the tactic path their ticked forms
(`QAdjoin.ofAlgebraicsM`, `QAdjoin.commonM`) tick between steps, but the work
between two ticks, such as an eliminant or a root isolation with factorization,
does not check heartbeats or cancellation, and the pure `exportSample` does not
tick. The longest gap between ticks grows steeply with the field degree: for the
real roots of `x ^ a - 2` and `x ^ b - 3`, on one CPU of a shared host, it was
32 ms at field degree 16, 2.2 s at 36, 68 s at 64 and 204 s at 75, nearly all of
`presentationM` at degrees 36, 64 and 75. By its position among the ticks it
falls where `QAdjoin.commonM` isolates and factors the eliminant of the
candidate primitive element. So, for a sample with an irrational coordinate,
`exportDegree` (64) bounds the degree of the field each stage evaluates in. The
recovery works in the field of the
coordinate of largest degree, so that degree is bounded first. The recovery is
tried only when every coordinate's degree divides that degree
(`degreesDivide`), which holds whenever the coordinates lie in that field; when
the degrees do not divide, the recovery cannot succeed, and that is also its
slowest case. The primitive-element search runs only when that field does not
contain the other coordinates, and its field degree is at most the product of
the coordinate degrees, which is bounded before it. A tower sample, whose
coordinates all lie in the field of one of them, is therefore bounded by that
coordinate's degree, not by the product, as long as that degree is at most
`towerDegree` (below). The recovery's power table grows
steeply with that degree (for the real root of `x ^ d - 2` on one CPU: 0.14 s at
`d = 12`, 0.9 s at 16, 2.6 s at 20, 6.5 s at 24 and 74 s at 32), so when the
product exceeds `exportDegree` the recovery is tried only up to `towerDegree`
(16), and a sample that would need it above that is declined by the product.
The cap bounds the degree of the proposed generator: the recovery multiplies
each other coordinate by its powers, with eliminants of degree up to the
product of the two degrees. One refinement of an isolating interval is a single
compiled call, about three times dearer per doubling of the precision: for that
degree-64 generator 0.3 s at 4096 bits, 2.9 s at 16384 (the twelfth, the last
that `exportFuel` = 12 allows) and 20 s at 65536. When every coordinate is the
first coordinate of largest degree (`largest`) itself or rational,
`presentationWithin` reads off its coordinates in that coordinate's field, the
generator `t` and constants (`trivialEntries?`), which are the coordinates its
power table would recover, so a sample with one irrational coordinate builds no
power table, and such a sample is bounded by its largest degree alone. A
guard's decline returns `unknown`, never `unsat`, and leaves the goal open with
the reason, which names the guard and its value; a front end goes on to its next
method.

A third guard, *dense coefficients* (`denseName`), is checked by the `nra`
and `cad` tactics after reification and before any search or projection.
`Poly.coeffsIn` allocates the `degIn k p + 1` dense coefficients of a
polynomial in one step, which neither heartbeats nor cancellation can stop,
and an allocation past memory ends the Lean process: `∃ x y, x ^ 10000000000 + y < 0`
would ask for 10¹⁰ + 1 slots. `denseSize φ` is the largest such array over
the atoms and coordinates of the reified input; the polynomials that
projection derives from them are bounded by the fourth guard below. The
limit is
`Hex.Reflect.denseLimit`, the heartbeat limit in Core's units
(`maxHeartbeats * 1000`, 2·10⁸ at the default), the limit `virtual_subst`
applies to the dense coefficients of its `rcf` residuals, which it counts as a
sum over terms rather than as a largest array. Under `maxHeartbeats 0` the limit is the
default's 2·10⁸, not unlimited, so the guard still declines. A goal past it
fails with `dense coefficients (uninterruptible-evaluation guard) exceeded:
limit L, requested R; ` followed by `Hex.Reflect.denseRemedy`, which says how
to raise the limit (a larger `maxHeartbeats`, above the default 200000 when it
is `0`), and the `rcf` front end goes on to its next method. The tactics read
the limit from the `maxHeartbeats` option (`Hex.RealFormula.Reify.denseLimit`),
the limit that was set: the `rcf` front end runs each method on what is left
of the call's budget, which it lowers in `Core.Context` while it keeps the
option, so the guard and its message do not shrink with that share. An input
within the limit that needs more dense coefficients than its attempt has left
(`Hex.RealFormula.Reify.heartbeatsLeft`) stops at the heartbeat limit before the
allocation, as a heartbeat check there would.

A fourth guard, *projection coefficients* (`projectionName`), bounds the
same allocation for projection outputs, which the input guard cannot: a
projection can raise degrees far above its input's while its sparse
arithmetic stays cheap. `Res_x(x - z^a, y - x^b) = ±(y - z^(ab))` comes from
one pseudo-division by the linear `x - z^a` over single-term coefficients: for `a = b = 300` the
projection takes a few milliseconds and reaches degree 9·10⁴, and the
discriminant in `y` of `y² + (x^d + 1) y + 2 x^d + 1`, of degree `2 d` in
`x`, takes within a millisecond at `d = 1.2·10⁸`. Before a
raw projection is factored, viewed densely or lifted over,
`projectionDecline?` compares the largest `Poly.denseSize` of its members
with the limit: in the search with `Budget.projectionSize` (in `cover`,
returning `unknown`), in `cad` with `Options.projectionSize`
(`Projection.buildFromM`, which throws, under every operator). The tactics
set both to `Hex.Reflect.denseLimit` of the `maxHeartbeats` option, the
input guard's limit; the default `projectionLimit` is its value at the
default `maxHeartbeats`. With the input guard of the tactics in front, the
dense arrays that the search and the decomposition size by a member of a
projection level, by a factor of one or by an input atom stay within the
limit; a direct library call checks only the projections: the views in each coordinate
(`Poly.coeffsIn`, `toUnivariate`), the specialization of a member at a
sample (`RootCount.collect`), the fibre degrees of the certificate
(`fibreOf`), interval evaluation of a member's monomials (`polyBox`) and the
factorizer's term images (`termImage`). The factorizer's Kronecker images have
their own bound on the encoded degree (`kronProduce?`). Certificate export
recomputes projections of the factored families, and under McCallum's and
Lazard's operators and for the required families of a covering these need
not be the members that the run checked, so the exporters (`exportCoverM` of
the covering, of `cad` and of `Cert.refutation`) make the same check on every recomputed member
before `prodOfM` factors it (`Cert.projectionDeclineK?`), with the run's
limit and remedy, and return the decline as the export's error
(`Cert.refutation` returns `none`). A goal past
it fails with `projection coefficients (uninterruptible-evaluation guard)
exceeded: limit L, requested R; ` followed by `Hex.Reflect.denseRemedy`, which
says that a larger `maxHeartbeats` raises the limit and that `maxHeartbeats 0`
counts as the default, so the limit stays 2·10⁸ there.

Coverage of a level by its cells is decided on endpoint slots: the cells'
endpoint occurrences (at most `2c` for `c` cells) are merge-sorted and
deduplicated once, each endpoint's rank among the `e` distinct ones is found
by binary search (`endpointRank`), and a difference array counts the cells
over each slot (`slotCounts`). A check therefore makes `O(c log(c + 1))`
comparisons and `O(c + e + 1)` slot work. Pruning (`pruneCoverM`) builds the
counts once, keeps them under deletions and reads only the slots of the cell
it tries to delete, so its trial loop does at most the sum of the tried cells'
spans, `O(c (e + 1))`, of slot work, besides sorting the cells by cost and
collecting the survivors; main rebuilt the coverage for every trial. Both
exporters find a member's index in the projected family through a hash map of
term lists (`indexOf`). In paired AB/BA runs on one leased CPU (data in
`reports/data/hexcoverings-coverage`), `search` and `solve` on the bench's
atoms family and `solve` on the corpus take 0.95 to 1.02 times main's time
in median paired ratio (individual pairs 0.54 to 1.12; corpus median 1.006); at `k = 256`, `search` was faster in all six pairs
(0.95) and `solve` slower in all six (1.01). These inputs have short cells,
so they do not exercise the long-span painting that the change removes, and
the timings attribute no cost to coverage.

Every exporter (both refutation formats and HexCAD's) isolates the roots of
each family member once per covering, over the covering's prefix
(`rootsOverM`), and passes them in each request (`Cert.Request`) to every fact
for that member at the covering's chain points and children; HexCAD isolates a
nullified member's Lazard evaluation in its place. `factOf` takes the roots and
does not isolate. In the two refutation formats a point also carries
facts for the members that bound its ancestors' cells; those roots are kept with
the ancestor (`LevelInfo.roots`, `pathRequests`), so they are isolated once, at
the ancestor's covering. A covering therefore runs one isolation per family
member, not one per point and request. Paired timings are in
[the performance report](../../reports/hex-coverings-performance.md).

The search and the export run in a caller's monad and call the caller's
`tick` before each sample, root isolation, sign, factorization, Brown step of
`pscsM`, resultant evaluated through `Poly.pscM` (and inside its Brown's sequence
before each step, coefficient product and exact division other than sign changes; see the checkpoints of the projection below), exported point, root-count fact, child, atom and required
family (and, in a required family's resultant certificates, before each step, coefficient product
and exact division of Brown's sequence other than sign changes, `Chain.produceM`), before the model export, through the export of an irrational sample of the model
and of each exported point (`exportSampleM`: through the presentation's
coordinate recovery (`QAdjoin.ofAlgebraicsM`) and its primitive-element search
(`QAdjoin.commonM`), neither of which runs when the coordinates are read off, and before
each isolation refinement and each coordinate; a rational sample's export does
not tick; with `tick = pure ()` in `Id` it is `exportSample`,
`exportSampleM_id`), before each atom's sign witness in it (`modelCertM`), and before the model check's sample check and each of its atom
sign checks (`checkModelM`).
The refutation check is `Covering.checkRefutationWithM`, a copy of
`checkRefutationWith` with a tick at every cover, node, chain point, projection
member and resultant. With `tick = pure ()` in `Id` it is
`checkRefutationWith` (`checkRefutationWithM_id`), so a native pre-check that
runs to completion returns the kernel replay's verdict; the tactic's tick may
still stop it first. The pure `search` and `solve` use `Id` and do nothing. The `nra` tactic's tick is
`Core.checkSystem "nra"`, so a long search stops at the heartbeat limit or on
cancellation instead of after it returns. The tactic
calls the compiled entry point `solveEIO` at `EIO`, not `solveM` at `MetaM`,
which would be specialized into the tactic's module and interpreted
([SPEC/benchmarking.md](../benchmarking.md#compiled-solvers-called-from-tactics)). In paired
AB/BA trials the tick costs nothing measurable: the paired ratios are 0.89 to
0.99 on a 75–250 s search and 0.92 to 1.04 on the tactic tests
(`pairs-tick.jsonl`). Those trials called `solveM` at `MetaM`. Across the 53-instance
`rcf` scoreboard at default heartbeats, the `EIO` entry point keeps every
`nra` verdict and changes paired wall time by a geometric mean of 0.97
against the `MetaM` call; the kissing_2_5 and kissing_2_6 declines take
17 s instead of 58–63 s.

The search evaluates an atom's sign at a sample with a single irrational
coordinate `γ` in `ℚ(γ)`, by the sign of the reduced value in `γ`'s real
embedding, rather than by canonical arithmetic on its terms; a sum of
canonical numbers can cost far more than its value suggests. At a section of
an atom's own factor the sign is zero and is not evaluated. For
`∃ x : ℝ, x ^ 5 - x - 1 = 0` the search evaluated the atom at its root twice,
47 s each, in the partial sum `(-1 - r) + r⁵` of two degree-5 numbers; in
paired AB/BA trials `nra` now proves it in 20–24 s of `lake lean` wall time,
most of it startup, instead of exceeding the heartbeat limit after 110–116 s
(`pairs-sign.jsonl`). The tactic tests of both libraries keep their times,
`cad` still declines the goal, and `hexcad_bench`'s QE
benchmarks return the same answers at 0.85 to 1.00 times their medians
(`cad-sign.jsonl`).

Exact evaluation at such a sample (`Sample.eval`, used by `specialize`)
computes the value in `ℚ(γ)` as well and converts it to a canonical number
once. Integer polynomials, both rational specializations and eliminants, are
isolated by irreducible factor (`realRootsZ`): a factor whose Sturm count of
real roots is zero is skipped, because canonical construction isolates and
exactifies every complex root before the real ones are selected.

Over a prefix with two or more irrational coordinates, the real roots of the
eliminant that interval evaluation does not exclude are filtered by counting,
not by evaluating the specialization at each candidate. The number of distinct
real roots of the specialization (`specializationRootCountM`) is the generalized
permanences minus variations of the signed principal subresultant coefficients
of `f` and `∂f/∂x_k`, where `f` is the factor truncated to the specialized
degree `d` in `x_k`, so that its leading coefficient is nonzero at the prefix
and its coefficients specialize to the specialization's (Basu, Pollack and
Roy, Theorem 4.32). The signs `ε` are required: the classical coefficients give
wrong counts. The coefficients come from one ticked Brown run (`pscsM`). Their
signs at the prefix are decided by interval evaluation, ticking before each
round, and, failing that, by exact evaluation (`Sample.signM`), ticking before
each top-level canonical power, product, sum and sign. `refineRootsM` then
doubles the precision of interval exclusion from 1024 bits, ticking before each
round, until that many candidates remain. The lifting search is untrusted: no
checked fact depends on which roots it finds.

At a sample whose coordinates are all rational, `Sample.sign` takes the sign of
the rational value (`evalRat`) and `rootsOver` isolates the integer polynomial of
the rational specialized coefficients directly, so neither builds a canonical
number for the value or for the specialized coefficients (root isolation still
constructs the roots themselves). In paired AB/BA runs on one leased CPU (data in
`reports/data/hexcoverings-ratsample`), `search` on the coefficient family
`B x - (B + 1) ≥ 0 ∧ (B + 1) x - (B + 2) ≤ 0`, `B = 2^b + 1`, takes 0.018, 0.010,
0.008 and 0.013 times main's time at `b = 256, 1024, 4096, 16384` (16.5 s down
to 0.21 s at `b = 16384`), `solve` on the same family 0.07 to 0.10 times (at
`b = 16384` both arms' `solve` returns `unknown`, an export limit, so that ratio
is the time to that outcome; the other sizes are `unsat` in both), and
`solve` on the HexCoverings corpus 0.83 times (0.82–0.84). Export's `bracket`
still compares the sample with `RealAlgebraicNumber.ofRat` of each dyadic
endpoint; HexRealAlgebraic has no comparison of a canonical number with a
rational.

Exact evaluation at a sample with several irrational coordinates (`Sample.evalM`
and `Sample.signM`, used by `specializeM`, the exact fallback of `prefixSignM`,
the search's atom signs and `holdsAtM`) runs `tick` before each top-level
canonical power, product, sum and sign, and inside each power with exponent at least 2,
product and sum through the ticked canonical arithmetic `RealAlgebraicNumber.natPowM`, `mulM`
and `addM` (`HexRealAlgebraic`). A monomial skips coordinates with exponent 0; a power with
exponent 1 gets the tick before it and returns the base with only its reality check, without an
internal tick. For `d` the degree of `a`, a power `a^n` with `n ≥ 2` is converted from the
coordinates of `x^n mod p` in `ℚ(a)`, as `powers?` converts, in one intentionally coarse step
after a tick: the power in `ℚ(a)`, the Krylov orbit of `d + 1` vectors of dimension `d`, at most
`d` row reductions, the `k`-th of a `k × d` rational matrix, the factorization of the resulting
minimal polynomial of degree at most `d`, its root isolation and the refinement of `a`'s
root. Repeated squaring through `mulM` is the
fallback when the conversion fails. Each product
with nonzero operands, and each sum, ticks through its eliminant's Brown run, operand refinement, root isolation and
exactification; the eliminant's square-free core and the factorization of the enclosing
polynomial during exactification each run whole after a tick. `realRootsZM` runs `tick`
before each factor's Sturm count and before its isolation, isolates through the
ticked `ZPoly.realAlgebraicRootsM` (`HexRealAlgebraic`), and runs `tick` before
the final sort, and `eliminantRootsM` computes the specialization eliminant through
`eliminantM`, whose resultants run through `Poly.pscM` and tick inside the Brown runs it selects
(it expands a matrix of at most `2 × 2` directly), and runs
`tick` before each candidate's interval exclusion at 64 and 512 bits and before each candidate's
field-root test. In `EIO`, those Brown runs charge the estimated limb products of their
pseudo-division multiplications to the tactic's heartbeat budget before the corresponding ticks. The
`realRoots` fallback, reached when the bound on the eliminant's degree exceeds
`eliminantCap`, a resultant vanishes identically or a field-root test is
undecided, has a tick on each side. No interruption point lies inside the whole steps of
canonical arithmetic named above, the `realRoots` call (a common field of the
specialized coefficients, then the isolation of the complex roots of each norm),
a single coefficient product or exact division of an eliminant's Brown run, or a sort of
canonical numbers. Ticks inside the `realRoots` call need a monadic seam in
`HexRealAlgebraic` and `HexNumberField`. Two measured single operations were long:
for `∃ x : ℝ, x ^ 5 - x - 1 = 0` the sign at its own root took 47 s in canonical
arithmetic, and for `∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y` the isolation of a
degree-12 projection factor without real roots took about 9 s. The `ℚ(γ)` sign
route and `realRootsZ` remove those operations: both goals prove under
`maxHeartbeats 10000`.

A completeness claim requires a fair fallback: finite Collins projection
closure, exhaustive stacks at each level, terminating sample export, and
progress through finitely many cells. The same checker certifies it. NLSAT
conflict learning alone does not give termination.

### Fallbacks

Total forms of partial helpers in this library, classified under design
principle 8 (SPEC `design-principles`):

- `realRoots` returns `#[]` when `RealAlgebraicPoly.roots` reports the universal
  root set (`finite? = none`). *Unreachable by pipeline invariant*: the branch
  runs only after the guard `cs.all (· == 0)` has failed, and
  `Hex.RealAlgebraicPoly.ofArray_roots_finite` (`HexRealAlgebraicTheory`) proves
  that `(ofArray cs).roots.finite?` is then `some`: a nonzero coefficient survives in
  `ofArray cs` (`coeff_ofArray`), and `RealAlgebraicPoly.roots_all_iff` gives the
  universal root set only for the zero polynomial. The callers are
  `rootsOver.rootsWith`, `rootsWithM` and the HexCAD conformance check
  `liftAgrees`.
- `Enclose.sign` returns `0` when bisection does not settle the sign. *Audited
  emergency value*: `0` is a failure value, not a sign. The checker
  (`LiteralSample.remainderOK`) uses it only when the claimed sign is nonzero, and
  the producers (`valueWitness`, `signWitness`) fall back to a Tarski
  certificate.
- `Chain.mergeImpl`/`Chain.merge` append the rest unmerged when the fuel runs
  out, which can leave the result unnormalized. This is not a fallback value:
  the result denotes the sum for every fuel (`den_mergeImpl`, `den_merge`), and
  `Chain.add`'s fuel `|p| + |q|` suffices to merge inputs already in normal
  form.
- `coverSlots` gives a cell the empty slot range `(1, 0)` when `cellSlots` does
  not find one of its endpoints, which it collects from the same cells.
  *Audited emergency value*: a cell without slots counts as covering nothing,
  so `uncovered` can only report more of the line uncovered (the search then
  samples again), and `pruneCoverM` only deletes such a cell when the counted
  cells already cover every slot; neither can claim coverage that the cells do
  not have.
- `filler` fills witness fields the checker never reads: `Chain.headLead` and
  `Step.nextLead` of an empty polynomial, and the side, sign and point
  witnesses of a fact whose member specializes to zero.

## Kernel replay: candidate encodings to benchmark

Replay encodings are chosen by benchmarking a generous set of candidates on
fixed inputs (paired arms, per [benchmarking](../../SPEC/benchmarking.md)). No encoding
is ruled in or out by prediction, and only measured numbers are reported.
Sources of technique: Bhavik Mehta's kernel-checked certificate developments
[`b-mehta/PrimeCert`](https://github.com/b-mehta/PrimeCert),
[`b-mehta/HighlyAbundant`](https://github.com/b-mehta/HighlyAbundant) and
[`b-mehta/EllipticCurveRank`](https://github.com/b-mehta/EllipticCurveRank),
and the Macbeth–Mehta Newton–Kantorovich certificates in
[`xgenereux/certifying-lmfdb-data`](https://github.com/xgenereux/certifying-lmfdb-data).

General techniques:

- Close `check … = true` by assigning `Lean.reflBoolTrue` directly, instead of
  `decide` or `mkDecideProof`.
- Write kernel checkers as `Nat.rec` / `List.rec` folds over explicit fuel,
  using `Nat.mul`, `Nat.mod`, `Nat.beq`, `Nat.ble`, `Nat.land`,
  `Nat.shiftLeft`, `Int.beq'` and `nat_lit` literals, branching with
  `Bool.rec`, with `rfl` lemmas relating them to ordinary notation.
- Compute expected literals with a compiled twin at elaboration time, so the
  kernel only compares with `beq`.
- Pack bitsets and small fields into one `Nat`.
- Supply inverses and cofactors so the kernel multiplies and compares but never
  divides. Clear denominators: no `Rat` in inner loops, dyadics as an `Int`
  numerator and a shift.
- Flat structures instead of nested `Prod`. `Lean.RArray` lookup tables.
- Split long checks into chained batch theorems, which elaborate in parallel,
  and store large literals once as constants.

Candidates specific to multivariate replay:

- sparse monomials with packed exponents (one `Nat.ble` to compare, one
  `Nat.add` to multiply, with a degree-bound check);
- Kronecker substitution to one large `Nat` or univariate polynomial, so a
  product is one GMP multiplication;
- checking pseudo-remainder and subresultant identities `lc^k · A = Q · B + R`
  modulo several large primes or at evaluation points, against exact
  expansion (sound only with a kernel-checked height bound below the product
  of the primes, or with `deg + 1` points per variable);
- per-cell theorems that reference shared literal constants for projection
  factors;
- sign vectors packed two bits per sign;
- dyadic Horner sign evaluation at interval endpoints, with exactness from a
  supplied Sturm or Descartes count;
- modular prefilters for nonzero leading coefficients;
- supplied refinement depth instead of search in the kernel.

Candidates from Vasily Ilin's
[`Vilin97/breden-swift-hohenberg-lean`](https://github.com/Vilin97/breden-swift-hohenberg-lean)
(`SwiftHohenberg/Breden/Certificate.lean`):

- signed fixed-width coefficients packed into one `Nat` literal, decoded as
  `(code >>> (w * k)) % 2 ^ w - 2 ^ (w - 1)`; each access shifts the whole
  literal, so the cost at certificate sizes is measured;
- the packed literal proved equal to an auditable `Array` literal by
  `∀ i : Fin n, packed i = arr[i] := by decide +kernel`;
- one shared power-of-two scale per certificate instead of a denominator per
  entry, so every check is a cross-multiplied integer comparison and the
  kernel never reduces `ℚ`;
- a structural `sumUp f (n + 1) = sumUp f n + f n` over `ℕ → ℤ`, linked to
  `Finset.sum` by one induction lemma;
- per-index checks stated as `∀ i : Fin n, P i := by decide +kernel`, without
  an obligation list;
- producer-supplied witnesses such as products and cofactors, checked once by
  equality and reused rather than recomputed;
- a producer-supplied table of small per-entry slack bounds, each checked
  locally, with one small sum of them.

Measured against the raw-list encoding (`hexcoverings_encoding_bench`, data in
`reports/data/hexcoverings-encoding-bench`, six
paired AB/BA trials on one pinned CPU, ratios of medians, candidate over raw
list):

- Packed `Nat` coefficients, checking a dense product `p * q = r` of degree
  4–32 with coefficients of at most 8 or 53 bits by decoding each coefficient
  by index inside a structural `sumUp`: 1.30–1.46 times in every case.
- One shared power-of-two scale, for homogenized Horner signs of a degree
  4–16 polynomial at 4–16 dyadic points with precisions up to `2⁻⁷⁷`:
  0.75–0.88 times.
- `∀ i : Fin n, xs[i] < ys[i]` over array literals closed by kernel `decide`,
  against `List.all` over the pairs: 8.2 times at `n = 16`, 32 times at
  `n = 64` and 113 times at `n = 256`.
- A supplied product `∏ fᵢ ^ eᵢ` of 2–4 bivariate quadratic factors, checked
  once by equality and reused in 4–16 identities `c · q = d · ∏ fᵢ ^ eᵢ`,
  against passing the product expression to each identity: 0.93–1.03 times.
  The kernel caches reductions of the identical closed product term within
  one declaration, so this measures the two checks as written, not a forced
  recomputation per identity.

Of the four, only the shared power-of-two scale is faster in every case.

Applied to the checker's root-count facts, with both bracket endpoints over
one shared denominator `2 ^ K` read off the dyadic instead of through `Rat`,
the end-to-end kernel time (`hexcoverings_replay_time`, data in
`reports/data/hexcoverings-replay-time`, the `KernelRefutations` theorems and
a fixed subset of 15 succeeding `nra` goals of `HexCoveringsTheory.Conformance`,
twelve paired AB/BA trials on one pinned
CPU) shows no consistent difference: the median per-trial total is 1.00
times the current checker (0.83–1.26, six trials faster and six slower), 1.00
on the refutations and 1.00 on the goals. The root-count facts of the
`KernelRefutations` certificates already have both endpoints over the same
`2 ^ 8`, so that subtotal does not exercise unequal denominators. The checker
keeps its per-endpoint fractions.

Measured on coverings projection replay (`hexcoverings_det_bench`, data in
`reports/data/hexcoverings-det-bench`, paired
AB/BA runs on one pinned CPU): the Laplace determinant against a
kernel-reducible fraction-free Bareiss elimination on row lists, with a
fuel-bounded exact quotient that reads leading terms off the increasing term
lists. Over the 52 projected families of the corpus refutations the totals
are within 10%: Laplace is 0.92 times Bareiss over six paired trials and 1.03
times in a further single trial; Bareiss is faster on most `2 × 2` families
and slower on most `4 × 4` ones. On a dense bivariate family of main degree
`d`, Bareiss is 1.9 times Laplace at `d = 2` and 2.7 times at `d = 3`, about
equal at `d = 4`, and 0.30 times at `d = 5`, where Laplace takes 564 s. Kernel
replay of the projection keeps Laplace, whose lawfulness is definitional.

Before the kernel check, `nra` and `cad` estimate the Laplace work of the exported
certificate (`HexCoverings.LaplaceWork`, `Hex.CAD.Cert.LaplaceWork`) at every site where kernel
replay expands `SubresultantMinor.det`: the Collins projection, `Covering.cross`, and the
resultants of McCallum's and Lazard's projections and of `primIn` left without an accepted chain
certificate.
The expansion does not evaluate the minor of a zero entry, so the estimate counts the minors a
first-row expansion reaches through nonzero entries, by a dynamic program over column sets that
saturates at `stateCap` sets per matrix, and weighs each by the matrix size plus the cube of the
mean term count of its nonzero entries; it stops, recording a lower bound, past `budget` units
(a hundred times the threshold below), and computes no resultant. A check that recurs with the same level and polynomials
is counted once: one theorem conjoining the Collins projection check of each of the 147 covers
of the explicit-Collins `kahan-centre` certificate checks in 7.0 and 7.2 s, and one conjoining
its 3 distinct families in 6.9 and 7.0 s (davenport-heintz: 130 covers 1.16 and 1.21 s, 4
families 1.18 s). The estimate is traced under `trace.nra.laplace` and `trace.cad.laplace`, and
above `LaplaceWork.laplaceInfo` (10000 units, 3.5 to 12 s of kernel time on the calibration
families) it is reported as information; it never declines a goal or changes what is exported
or checked. Over the corpus, no certificate reaches it: of the 109 `nra` sweep goals
(`reports/data/hexcoverings-laplace-work/sweep.jsonl`), 77 are proved, and only two, both
falling back to Collins' operator, expand any determinant, none larger than `2 × 2`; none of
the 16 `cad` corpus certificates under Lazard's operator, the default, expands one; under
McCallum's, two fall back to Collins' with less than 0.2 s of Laplace work; and under an
explicit `operator := .collins` the largest is `kahan-centre`'s, 6904 units of `4 × 4`
determinants, 7.0 s, while `kahan-axis` exports no Collins certificate within 30 minutes of
search. The kissing-number instances export no certificate (each is satisfiable or
times out in the search), so no export reaches resultants like those of the kissing-number table
below; projected directly, the level-7 family of `kissing_2_5` has `16 × 16` Sylvester matrices, and
estimating it stops at `budget` after 0.1 s. Estimating takes at most 4.5 ms per goal on the
corpus.

The compiled Collins projection computes no determinants. `pscsM`, behind the
search's `collinsRawM` and export's `Cert.projectionM`, lists every principal
subresultant coefficient of a pair from one Brown subresultant run
(`DensePoly.pscs`, SPEC `hex-resultant`): `O((m + 1) (n + 1))` coefficient
operations for degrees `m` and `n`, excluding coefficient growth, so the
compiled Collins projection is polynomial in the main degree. `Poly.pscM`
(pure form `Poly.pscAt`), behind HexCAD's `resultantsM` and `primCertM`,
`Chain.laplaceM`, `Chain.laplace` and the lifting's `eliminantM`, computes the
principal subresultant coefficient `Poly.psc f g (deg f) (deg g) j` of dense
views at their degrees (`Poly.pscM_id`, on all inputs). It expands a matrix of
at most `2 × 2` directly; otherwise, for nonzero views, it computes the
coefficient at the smaller degree in closed form (a power of a leading
coefficient, `Poly.topPsc`) and the resultant by Brown's sequence
(`DensePoly.resultantOrdered`); any other index up to the smaller degree, zero
inputs included, is a matrix of at most `3 × 3` expanded directly or is read
off a Brown run from the top down to the first polynomial of degree at most
`j` (`DensePoly.pscAtM`, SPEC `hex-resultant`), with no pseudo-division below
degree `j`; the direct expansion is used only at `0 < j`. The crossover is measured, single-core, on bivariate views whose
coefficients have degree at most 3 in the base variable (exactly 3 in the
leading coefficient), at indices strictly between
`0` and the smaller degree (data in `reports/data/hexcoverings-psc-single`): the
direct expansion takes 0.35–0.50 times the stopped run at size 3, 0.42–1.48
times at size 4, and 1.8–106 times from size 5 to 8. Above the smaller degree the
coefficient is `0` when its matrix is nonempty (a zero last column,
`DensePoly.coeffMinor_above`), and the empty determinant `1` from the larger
degree on. HexCAD's views are at their degrees by
`Poly.natDegree_toDense`, and the derivative in `resultantsM` has degree `df -
1` by `Poly.natDegree_toDense_derivIn`.

`Poly.detSquare` and `Poly.psc` are kernel-only specifications: they are
`noncomputable`, with no compiled body, and so are the checker's definitions
built on them (`Cert.projection`, `Covering.cross`, `Chain.laplace`,
`collinsRaw` and `crossRaw`). A compiled caller of either fails to compile.
The checker's definitions keep their Laplace bodies for the kernel, and their
compiled code runs Brown runs through `@[csimp]` twins proved equal on all
inputs: `Cert.projection` (`collinsProjectionM`), `Covering.cross` (`pscsM`),
`Chain.laplace` (`Poly.pscAt`), and `collinsRaw` and `crossRaw` (their monadic
twins; `project` through `collinsRaw`). Compiled code reaches `Poly.psc` only
at the views' degrees, through `Poly.pscAt`. At other formal degrees the
coefficient matrix reads the stored coefficients above a smaller bound, so it
is not the coefficient matrix of the inputs at their degrees, and neither a
Brown run nor a closed form computes it. A compiled form at polynomial cost
would then use a general determinant algorithm (fraction-free Bareiss elimination, or a
division-free one such as Berkowitz's) with a Mathlib-free proof that it equals
the Laplace determinant, which the repository does not have. The proofs `pscsM_id`,
`Poly.resultant_eq` and `Poly.pscM_id` keep the exported certificates
unchanged; kernel replay still expands the Laplace determinants (below).
`pscsM` runs `tick` before each Brown step, so one pseudo-division runs
between two of its checkpoints (a zero input returns its closed form without
one); `Poly.pscM` ticks before its Brown resultant sequence and inside it
before each step, coefficient product and exact division other than sign changes (`Poly.resultantM`), before
each step of a run stopped at `j`, and not at all for a matrix it expands
directly, a closed form, or an index above the smaller degree.
`pscsWithM`, `pairPscsWithM` and `Poly.pscWithM` are the same runs with the
coefficient products and exact quotients through `MvPoly.mulM tick` and
`MvPoly.divM tick` (`DensePoly.pscsWithM`, `DensePoly.pscAtWithM`,
`DensePoly.resultantOrderedWithM`), so they also tick inside each Brown step, and so do
the swap signs of reversed inputs, the repeated squaring of `topPsc`
(`DensePoly.powNatWith`) and the direct expansions of matrices of at most `3 × 3`
(`SubresultantMinor.detWith`). Between two ticks there remain one coefficient operation
within the bounds of `MvPoly.mulM` and `MvPoly.divM`, one coefficient addition or
subtraction, and linear passes over a coefficient array. `pscsWithM_id`,
`pairPscsWithM_id` and `Poly.pscWithM_id` state the same values. Observed on one fixture,
`Res(x⁶⁴ + y·x + z, (y² + yz + z² + y + z + 1)·x² + x + 1)` over `ℤ[y, z]`, compiled on the
shared host: `pscsM` has 76–78 s between two of its 3 ticks and `pscsWithM` at most 61 ms
between two of its 336814, and in adjacent ABBA runs the totals are 81.8 and 83.5 s against
84.1 and 85.4 s.
The
closed-form self pairs of a Collins projection (`DensePoly.selfPscs`) run neither
and no tick. In paired
AB/BA runs on one leased CPU (data in `reports/data/hexcoverings-producer`),
the raw projection of the dense family of main degree `d` (`collinsRawM`) takes
99 s at `d = 6` with Laplace for every coefficient, 1.2 s with Brown resultants
and Laplace for the other coefficients (both with a compiled Laplace expansion
that rebuilt each minor), and 2.8 ms with `pscsM` (0.0023 times,
0.0022–0.0023 over six trials); with `pscsM` it takes 0.10 s at `d = 12` and
4.8 s at `d = 24`. Compiled `qe` on the HexCAD corpus and `solve` on the
HexCoverings corpus do not change: their per-trial totals are 1.00 times
(0.986–1.002) and 0.99 times (0.985–0.999) the time with Brown resultants alone.
Neither the
search nor export bounds the determinant size; replay stops at
`maxHeartbeats` like any kernel reduction. McCallum's projection in a
covering certificate is computed with chain certificates where one is
available and accepted; only resultants within `replayDetSize` are left to
Laplace there (`Covering.famCertsM`), and a covering whose larger resultants
have no accepted chain certificate is exported with Collins' projection
instead (`Covering.refutationAuto`).

Resultants also have a certificate that the kernel checks without a
determinant (`HexCoverings.Chain`, soundness `Chain.check_sound`). The
certificate lists Brown's subresultant sequence. The kernel recomputes each
division-free pseudo-remainder and checks it against the listed next
polynomial times Brown's divisor, and checks each listed scale against its
power identity. Exact-quotient uniqueness then identifies the list with
Brown's run, so the checker returns `Poly.psc v w v.natDegree w.natDegree 0`.
The arithmetic is on packed monomials. The Kronecker substitution
`xᵢ ↦ X^(2^(32·(k-1-i)))` turns each term into one `(Nat, Int)` pair, where
comparison is one `Nat.blt` and multiplication is one `Nat.add`. Exponent
entries below `2^16` and degree drops below `2^15` keep both sides of every
identity inside the box where the substitution is injective. Outside these
bounds, or when `deg g = 0`, the packed `check` rejects. A witness checked at an
integer point instead (`Kron.check`) has its own bounds. When one input is linear and the
other has positive degree, both the kernel's `Chain.resultant` and the compiled
`Chain.certify` use the substitution `linearRes` and need no witness. Otherwise the kernel
expands the Laplace determinant when its supplied witness is absent or rejected, and the
compiled path calls `laplaceM` (`Poly.pscM` at index `0`: a direct expansion of at most
`2 × 2`, a closed form, or Brown's sequence) when neither its point
witness (tried when `preferPoint` holds) nor its packed one is accepted.

Kernel replay by `addDecl`, one trial each, on resultants of the kissing-number
instance's level-7 family (8 base variables):

| pair | Laplace | chain certificate |
|---|---|---|
| 8 × 8, 655-term resultant | 1609 s | 111 s |
| 4 × 4, 3200-term resultant | 450 s | 142 s |
| 8 × 8, 1085-term resultant | not run (Bareiss over 40 min) | 423 s |

The same certificates are also checked at an integer point (`HexCoverings.Kron`,
soundness `Kron.check_start`): the listed variables map to `2^(W · b₀ ⋯ b_{j-1})`, with
mixed radices `bⱼ` above every degree the identities reach, and the others to `1`. Each
coefficient becomes one integer, the pseudo-remainder is computed over `ℤ` by the same
`premWith`, and each identity is a list of integer equalities, one GMP operation per
coefficient product. The checker bounds the degree and `ℓ¹` norm of both sides of every
identity from those of the listed polynomials (`‖prem(a, b)‖ ≤ ‖a‖ (‖lc b‖ + ‖b‖)^(δ+1)`)
and refuses unless they fit the radices and `2^(W-1)` (balanced digits), so an integer
identity is a polynomial identity. Both checkers establish the same `Start`, from which
`start_psc` reads the resultant. `Chain.certify` chooses the representation, which never
changes the value or makes a check fail: at a point when the integers have at most `2^32`
bits (`Kron.maxBits`, also enforced by the checker) and at most `2048` bits per unit of
`Σ t²` over the chain's coefficients (`t` their numbers of terms, a measure of the packed
monomial products), otherwise packed, and packed or no certificate (the kernel then expands the Laplace
determinant) when the point rejects.

The compiled callers (`certifyM`, `resultantM`, the McCallum witness search `witnessM`) check
through monadic twins of the checkers (`Chain.checkM`, `Kron.checkM`, `checkForM`), whose `Id`
instances are the pure checkers (`checkM_id`, `Kron.checkM_id`), so the kernel bodies are
unchanged. They run `tick` before each row and each sum of rows of a packed product, before
each round of a pseudo-division and each of its coefficient products, before each evaluation of
a coefficient list at a point and before each step. A degree drop `δ` is at most `deg f`, since
each list is shorter than the last; the power of a leading coefficient such as `1 + y + z` has
`Θ(δ²)` terms, and computing it by repeated multiplication costs `Θ(δ³)` term products. Kernel
replay cannot poll. At a point the integers are as wide as the point, and the work between two
ticks (one evaluation, one sum of a pseudo-division round, a step's scalar identity) runs on
integers that wide.

`Kron.check` accepts any point within `Kron.maxBits` that lists distinct variables, including
every variable the identities use, with radices and width covering the degree and norm bounds it
checks, not only `Kron.pointFor`'s: soundness does not depend on the point, and a
wider one only widens the integers. Compiled `Kron.check` of
`Res(x¹⁶ + y·x + z, (y + z + 1)·x² + x + 1)` takes 1.4 ms at `pointFor`'s point (63580 bits) and
487 s at `2^32` bits. Comparing the point with `pointFor` in the kernel would cost 20–70% of the
kernel check of each of the 29 corpus witnesses (`reports/data/hexcoverings-chainpow`), so the
tactics compare it compiled: `Covering.refutationAutoM` and HexCAD's `proveM` decline a
certificate when one of its witnesses has another point (`Cover.canonical`, the
uninterruptible-evaluation guard `canonicalPointName`), before the compiled checker runs and
before the proof term is built. `pointFor` takes the narrowest radices and width that the
checked degree and norm bounds allow, so the tactics check a certificate only at that point.

Kernel replay of both representations on resultants from the same instance, pinned to one
CPU of the shared host, each pair run point–packed then packed–point:

| resultant terms (variables) | bits | bits / `Σ t²` | packed | integer point |
|---|---|---|---|---|
| 149 (4) | 5.5e5 | 23 | 1.54, 1.32 s | 0.39, 0.39 s |
| 121 (4) | 6.2e5 | 38 | 1.57, 1.45 s | 0.47, 0.34 s |
| 86 (4) | 5.9e5 | 67 | 1.28, 1.26 s | 0.28, 0.27 s |
| 133 (6) | 1.2e6 | 68 | 0.56, 0.51 s | 0.43, 0.41 s |
| 605 (6) | 1.6e8 | 436 | 11.3, 11.8 s | 6.6, 6.3 s |

One trial each at a point on the larger pairs, against earlier packed trials: 655 terms
(four variables), 2.7e7 bits: 4.6 s (packed 173 s and 221 s); 1085 terms, 2.8e7 bits:
10.8 s (packed 460 s); 1085 terms (second pair), 1.9e7 bits: 10.0 s (packed 259 s); 3200
terms (six variables), 1.0e8 bits: 88 s (packed 145 s).

A resultant with a linear input needs no certificate. For `g = a·x + b` and `f` of
degree `n ≥ 1`, `Res(f, g) = Σᵢ fᵢ · bⁱ · (-a)^(n-i)`, which `Chain.linearRes` computes on
the kernel lists of the coefficients by `S(x :: xs) = (-a)^|xs| · x + b · S(xs)` (`subst`);
for linear `f` it substitutes into `f` with the sign `(-1)^(deg g)`. `Chain.resultant`
takes this path whatever witness is supplied, and `Chain.certify` returns no certificate
for it. Lazy reduction makes `g = a·x` cost one product, `(-a)^n · f₀`, since `b · S(xs)`
is empty without `S(xs)`; a zero coefficient skips its product. Soundness goes through the
chain checker's `Start`: `a^n · f ≡ (-1)^n · S` modulo `g` (`P_substR`), so Brown's
pseudo-remainder is `(-1)^n · S`, and the one-step chain `h₂ = a^(n-1)`, `g₃ = [S]` has
last scale `S` (`subst_start`). The substitution is cheaper in the kernel than
`(-1)^n · prem(f, g)` through `premWith`, which multiplies every coefficient in each of its
`n` rounds (1.0 to 1.4 times the substitution end to end on the pairs below with `g`
linear).

Kernel replay by `addDecl` on the level-6 family of the kissing-number instance (main
variable `x₇`, seven base variables), where every resultant pairs a member with `x₇`
itself, and on pairs with a general linear member; one pinned CPU of the shared host,
AB then BA. End to end is `Chain.resultant` on the dense views the projection computed
before it read coefficient lists off kernel lists (below): the substitution, the previous
chain certificate checked by `checkFor`, and Laplace. On literal lists is the substitution
against `Witness.run` of the same certificate, with the views alone for comparison.

| pair | resultant terms | end to end: substitution | certificate | Laplace | literal lists: substitution | certificate | views |
|---|---|---|---|---|---|---|---|
| 6-term quadric × `x₇` | 4 | 0.42, 0.20 s | 0.24, 0.24 s | 0.31, 0.29 s | 7, 3 ms | 18, 15 ms | 0.09 s |
| `x₇` × the same | 4 | 0.19, 0.18 s | 0.24, 0.25 s | 0.31, 0.29 s | 5, 4 ms | 15, 15 ms | 0.09 s |
| 185 terms, degree 4 × `x₇` | 83 | 7.3, 6.7 s | 12.8, 11.8 s | 10.5, 13.4 s | 33, 30 ms | 0.42, 0.35 s | 5.5 s |
| `x₇` × 209 terms, degree 6 | 83 | 7.6, 7.2 s | 11.3, 10.6 s | | 29, 29 ms | 0.37, 0.37 s | 7.6 s |
| 419 terms, degree 8 × `x₇` | 167 | 17.0, 16.0 s | 23.6, 21.5 s | | 66, 65 ms | 1.11, 0.95 s | 20.8 s |
| 998 terms, degree 8 × `x₇` | 368 | 38.0, 48.9 s | 63.9, 70.0 s | | 0.18, 0.14 s | 3.45, 3.44 s | 43.6 s |
| 185 terms × `x₁ - x₇` | 79 | 8.7, 7.8 s | 7.8, 8.1 s | | 0.34, 0.11 s | 0.63, 0.53 s | 6.9 s |
| 419 terms × `x₇ + 1` | 330 | 21.3, 27.0 s | 23.4, 26.7 s | | 0.64, 0.62 s | 1.92, 1.97 s | 20.7 s |
| 185 terms × `(x₀ + 2x₃) x₇ + x₁ - 3` | 939 | 14.2, 13.4 s | 16.1, 16.7 s | | 2.4, 2.6 s | 6.9, 7.3 s | 7.3 s |
| the same linear × 209 terms | 1638 | 20.7, 20.0 s | 31.5, 28.1 s | | 5.1, 5.4 s | 21.0, 21.3 s | 7.9 s |

The substitution itself is 2 to 24 times faster than the certificate check, but computing
the dense views of the members dominated both paths; Laplace was run on the two smallest
pairs only.

The McCallum and Lazard checks therefore read a canonical member's coefficient lists in its
main variable off its kernel list in two passes over the terms (`Cert.split`), a coefficient's
lists in another variable through a coordinate swap and a sort of each coefficient
(`Cert.splitIn`), and the derivative's from the member's (`Cert.deriv`). `Chain.resultant`,
`checkFor` and `linearRes` take coefficient lists, and the Laplace fallback alone builds a
dense polynomial from them (`Chain.Fp`). A noncanonical member's lists are those of its dense
view. The lists are the dense views' coefficient lists (`HexCoveringsTheory.split_eq`,
`splitIn_eq`, `deriv_eq`), so the soundness statements are unchanged. Kernel replay by
`addDecl`, the dense-view checker against the list checker, same host and protocol, AB then
BA; the projection row checks the whole of `mcProjection` with the exporter's certificates.

| check | dense views | kernel lists |
|---|---|---|
| Res(185 terms, degree 4; `x₇`) | 5.87, 5.68 s | 0.11, 0.10 s |
| Res(419 terms; `x₇`) | 15.5, 15.3 s | 0.25, 0.25 s |
| Res(998 terms; `x₇`) | 41.9, 43.2 s | 0.72, 1.29 s |
| Res(185 terms; `x₆² + x₇² - 1`), certificate | 11.2, 11.0 s | 6.6, 6.2 s |
| Res(6-term quadric; `x₆² + x₇² - 1`), certificate | 0.11, 0.15 s | 0.04, 0.03 s |
| `mcProjection` of `x₆² + x₇² - 1` and the 6-term quadric | 0.45, 0.41 s | 0.10, 0.10 s |

On the whole kernel check of a McCallum certificate (`checkQE`, the `HexCADTheory.Replay`
corpus cases) the comparison is inconclusive on the shared host. Over two new, old, old, new
rounds, `circleParabola` took 56.2, 12.5, 13.0, 18.1 s with lists against 24.0, 17.4, 13.1,
14.5 s with views, `kahanCentre` 262, 105, 106, 145 s against 196, 153, 119, 133 s, and the
smaller cases agree within 0.3 s outside the first new run, which coincided with the host's
peak load. The projections are a small part of the check: all of `circleParabola`'s together
take 0.05 s with lists against 0.10 s with views.

McCallum's and Lazard's projections of a family (`mcProjection`,
`lzProjection`, with the primitivity check `primIn`, which certifies primitivity one base
variable at a time and refuses a coefficient of degree above 4 in a base variable
(`replayDetSize = 8`), so a certificate run falls back to Collins' operator for such a
member (hex-cad, "Determinant size"), and the chain certificates
of their resultants, `ResCerts`) are in `HexCoverings.McCallum`, and McCallum's
lifting over a path on which the checked projection members have constant order
(`McSpec`, `McGood`, `McGood.exists_delineation`) in
`HexCoveringsTheory.McCallum`, with `OrderConst` in `HexCoveringsTheory.Order`
and the analytic path cells in `HexCoveringsTheory.Analytic`. The executable
definitions keep the `Hex.CAD.Cert` namespace of the CAD certificates that use
them (hex-cad), the theorems are in `HexCoveringsTheory`, and both sit below
the CAD libraries so that covering certificates can use them too.

Measured on the univariate `rcf` replay
([report](../../reports/hexrcf-kernel-replay.md), harness
`scripts/bench/rcf_kernel_replay.py`, paired against the previous checker):

- `List.rec`/`Int.rec`/`Nat.rec` folds over raw `Int`/`Nat` operations for
  endpoint signs (homogenized integer Horner at `n/2^k`) and Sturm sign
  variations: 0.42–0.93 times kernel time.
- Polynomial identities computed and compared on raw coefficient lists, with
  no trimming, instead of `DensePoly` expressions with `beqCoeffs`: a further
  factor of about two. Together 0.04–0.44 times, the ratio falling with
  degree.
- `Lean.reflBoolTrue` against `mkDecideProof`: 0.92–1.07 times.
- `DensePoly.mk` array literals, raw `Int` constructor literals and
  `Dyadic.ofOdd` literals for certificate data: within a few percent of the
  default quotation.
- After these changes `simp`/`norm_num`/`ring` reification took longer than
  the kernel check. Reflecting each atom side as a `RealExpr` checked by kernel
  evaluation on raw coefficient lists, with the source linked to `denote`
  definitionally, cut `proveGoal` elaboration to 0.03–0.14 times and the whole
  proof's kernel time to 0.50–0.93 times
  ([hex-rcf Performance](../../HexRCF/SPEC/hex-rcf.md#performance)).

## Sample corpus

The [sample-cost report](../../reports/cad-sample-costs.md) gives witness
shapes that the sample format must express:

| Case | Literal sample and sign obligation |
| --- | --- |
| NLSAT paper | `16α³−8α²+α+16=0`, `−1<α<0`; `β<0`, `β²=1−α²`; reduce `α³+2α²+3β²−5` to `α³−α²−2<0` |
| Circle/parabola | `α⁴+α²−1=0`, `α>0`, `β=α²`; check `β−α<0` and `β²+β−1=0` |
| Two circles | `α=1/2`, `4β²−3=0`, `β>0`; check `β−α>0` |
| Kahan specialization | `t²=2`, `1<t<2`; `α=(1+t)/4`, `β=t/8`; residue `(5t²+8t−60)/64<0` |
| Sphere section | `t⁴−10t²+1=0`, `3<t<4`; `α=(t³−9t)/4`, `β=(11t−t³)/6`; `2α²=1`, `3β²=1` |
| Tower 4 / Tower 8 | `t⁴=2` / `t⁸=2`, `t>1`, `β=t`, `α=t²`; `β−α<0` |

For `(x−y)² < 0`, a forced covering run uses the full projection (coefficients
`1, −2y, y²` and the PSCs of all reducta), splits the base at `y = 0`, and
covers each fibre by the section `x = y` (sign zero) and two sectors.

Measured in the same report: canonical level-2 lifts took about 3.4 ms to
5.54 s, and kernel checking of one supplied sign certificate had medians of
81.3 to 1335 ms. Seven Z3 runs produced 0 to 10 explanations, 0 to 7 learned
clauses and 0 to 5 projected factors per explanation (Z3's own projection,
not Collins').

## Performance evidence

Compiled benches are Mathlib-free. Proof probes are fresh `lake build`
modules with matched imports. Measure search, lifting, export, projection
witness production, certificate bytes and kernel replay separately, and
with the LRAT path (#11383) report LRAT replay separately from cell checking. Use independent ladders for
variable count, atom count, degree and coefficient size, and include sparse
and dense inputs, repeated projection support, rational and algebraic
samples, repeated roots, degree drops and variable orders. Z3 and cvc5
timings are orientation for a different, uncertified obligation.

### Coverage sweep

`scripts/bench/coverings_sweep.py` with the manual exe `hexcoverings_sweep`
runs `nra` on the smallest instances of the SMT-LIB 2026 QF_NRA families
meti-tarski (160), hycomp (50), zankl (50) and kissing (15), on the 15
smallest hycomp instances whose Boolean cases leave real arithmetic, and on
every case of the search fixture `conformance-fixtures/HexCoverings/search.jsonl`;
data in `reports/data/hexcoverings-sweep`. Each
instance is the goal `∀ x, ¬ (assertions)`; Boolean variables, an artifact of
the SMT-LIB encoding, are case-split by the driver and folded. Z3 is the
oracle, and every decided instance agrees with it.

The recorded run covers 343 instances, with 53 search-fixture rows. With a 300 s
budget per instance, 299 of the 343 are decided: 182 refuted by a
counterexample, 67 proved, and 50 hycomp instances false on their Boolean
structure alone. The rest are, by frequency: the reifier's node budget or
recursion depth (27, zankl matrix problems and hycomp with 6–18 variables),
not finishing within the budget, which covers elaboration, search and kernel
checking (14: kissing 8 and zankl 5 with 9 or more variables, and one
hycomp instance), goals too large for the translation (2) and a failed refutation
export (1). One further hycomp instance, counted under the
reifier, declined some Boolean cases and ran out of time on the rest. No instance reached the determinant, degree, cell or sample
budgets.

Rechecking a proved goal in the kernel took a median 37% of its elaboration
time. `hexcoverings_replay_profile` splits a refutation's kernel check into its
parts (these figures are for root counts checked at the literal sample, `Fact.check`): on
`zankl/gen-15`
(`x² = 2 ∧ y² = 3 ∧ x = y`) root-count facts took most of the component time,
and 424 of the 556 values they check with a nonzero remainder had constant
remainders, each signed through a Tarski certificate. Signing those directly
gives, over the 63 instances the baseline proved, in paired AB/BA trials, 0.66
times the kernel time and 0.85 times the elaboration time (medians), and up to
2.2 GB less peak memory. The remaining replay cost includes Tarski checks of
nonconstant remainders.

Signing a linear remainder directly when its signs at both endpoints agree and
are nonzero was measured the same way and left the kernel time unchanged (0.99
times, median of 189 pairs), although the profile timed the 32 such checks on
`gen-15` at 7 ms instead of about 75 ms each. A check timed in isolation
overstates its share of the whole refutation check, so a candidate change is
judged on the whole check, not on the profile.

Signing nonconstant remainders by bisection and a Taylor bound, with the
Tarski certificate as fallback and no certificate exported when the bisection
succeeds, was measured in paired AB/BA trials:
- **Whole kernel check:** fresh processes on one leased CPU, timed by CPU time.
  `imo1964p2` took 0.75 times the baseline (4 pairs, 49–59 s down to 38–40 s)
  and `vsd476` took 0.92 times.
- **Coverings sweep:** 73 instances, 3 trials, 209 pairs that both arms proved.
  Kernel time was 0.975 times the baseline (median; 0.935 as a ratio of
  sums), elaboration time 0.984 times, and outcomes and peak memory were
  unchanged.
- **Replay-time suite:** its `KernelRefutations` certificates keep their Tarski
  certificates, so this measures the bisection attempted before the fallback.
  Its time was unchanged (1.005 times, median per case).

In profiles of `imo1964p2` the Tarski query chains of the nonconstant
remainders had cost about 7 s of the kernel check.

The 27 reifier declines (21 at the proof-node budget, 6 at the recursion depth)
were not limits of the goals. Each atom's proof was charged in full although
the atoms share their context: on `zankl/matrix-1-all-11` the charges reached
1,085,660 against a final proof of 31,864 distinct nodes. Matching an atom's
proof to its semantics by definitional equality unfolded the atom's
polynomial. With the semantics composed by a stated lemma, shared nodes charged
once and one valuation equality per scope, paired AB/BA trials (three per
instance, 300 s) give 0.93 times the elaboration time on the 63 proved
instances (median; 970 s to 862 s in total) with unchanged kernel time and
outcomes. Of the 27, 3 are proved, 2 refuted by a counterexample and 15 run out
of the budget in search; 7 still declined, 3 hycomp goals at a source-size
budget since removed and 4 zankl goals whose ring batch charged its proofs as
unshared trees.

After the reifier change and shared ring-batch charges, 33 of the 39 instances
still undecided ran out of the budget in search, and almost all of that time
was in multivariate factorization, of atoms and of projection members. The
factorizer's cost grows with the number of variables of its ring, absent ones
included: the 3-term atom `x₁₀x₁₆ − x₁₀x₁₂ − x₂x₃` of a 19-variable zankl goal
took 20–28 s to factor, and takes 2 ms over its 5 coordinates.
The factorizer therefore factors in the coordinates a polynomial uses
(`MvFactor.factorWith`, [hex-mv-factor](../../HexMvFactor/SPEC/hex-mv-factor.md));
the checker verifies only the products of the factors, so the change does not
touch replay. In paired AB/BA trials of the compression as first done in
`Poly.factors` (three per instance, 300 s) the 70
proved instances keep their outcomes, elaboration and kernel time (medians
1.00 and 0.99 times). Of the 37 undecided instances that translate, 1 is
proved, 5 are refuted by a counterexample and 8 decline within the time budget
instead of timing out. The remaining factorization cost is in the factorizer
itself, for example 75 s for a multilinear cubic in 16 variables and 122 s for
a dense quartic in 5 (`factor-timings.csv`).

Of the 8 that decline, 7 exhausted the former 2,000-cell budget and one the
former determinant budget. Without either budget, every one of the 53
real-tactic sweep instances that `nra` decided at those budgets is still
decided, and `zankl/matrix-1-all-01`, `-11`, `-33`, `-34` and
`zankl/matrix-2-all-23` and `-25` are decided as well (SPEC `hex-real-tactic`).

`zankl/matrix-1-all-50` was refuted by the search and declined in export: the
search then bounded the determinant size of the families it projected, and the
family of `x₀` is never projected, but export applied the bound to it too.
That projection is now neither stored nor checked. In paired AB/BA trials
(three per instance, 300 s) the instance is proved in 93–95 s, and the 70
proved instances keep their outcomes with 0.91 times the kernel time and 0.94
times the elaboration time (medians; 277 s to 240 s of kernel time in total).
Of the two goals over the driver's former 20,000-character limit, one runs
out of time in search. The other, like three hycomp goals, declined in the
reifier on a budget for the size of the source counted as a tree: their 50,000
to 112,000 tree nodes are 890 to 1,424 distinct ones. That budget is removed.
Every walk of the source now caches by pointer or by structural hash, so it
costs the size of the source as a DAG, and the reifier's own tree walk polls
`Core.checkSystem`, so `maxHeartbeats` bounds it (see `SPEC/hex-reflect.md`).
In paired AB/BA trials (four per instance, 300 s) all four
`simple_ballistics_reach` goals are now admitted: the two `lemmas_global_0`
goals are proved in 28 to 47 s, and the two `global_2` goals are proved in 149
to 191 s in 5 of 8 trials and run out of time in the other 3. The 18 proved
control instances keep their outcomes, with 1.01 times the elaboration time and
1.04 times the kernel time (medians; 51.0 s to 50.6 s of elaboration in
total).

## Conformance and manual

Search fixtures record the normalized formula, variable order, Lean's verdict
and the seed, and for a model its exact coordinates and the literal sample of
its certificate with each atom's scale, remainder and sign (not the quotients
or Tarski certificates). The hand-derived verdicts of the named cases are
checked in the conformance module (`Corpus.Case.sat`), and each oracle driver
pins its tool version. Literal refutations run from
kilobytes to megabytes, so a fixture records a refutation's operator, size and
hash, and a generated module of the conformance target replays a representative set
of them in the kernel. A second stream carries each certificate's content
without the checker's internal witnesses, and python-flint recomputes its root
counts, cells, coverage, atom signs and factorizations, and the projection of
the required families under the certificate's operator, McCallum's or
Collins', with its product identities. Verdicts are compared with pinned
Z3 `nlsat` or cvc5 (`if_available` in `ci`, at least one `required` in the
`local` campaign), and univariate residues with python-flint, through
`scripts/ci/run_oracles.sh` (see [testing](../../SPEC/testing.md), [CI](../../SPEC/CI.md)).
`unknown` is not a disagreement. Negative mutations must reject: omitted PSC,
wrong normalization sign, omitted reductum, specialized degree in place of the
fixed bound, wrong conjugate, missing root, wrong multiplicity, finite root
index for a zero polynomial, stale atom ID, zero sign from an enclosure,
missing endpoint in a cover, base change without inclusion evidence, and cyclic
sharing. With the LRAT path (#11383), an LRAT clause without a checked
explanation must also reject.

The manual shows a universal inequality and an existential algebraic model in
the shared syntax, backend choice, one covering and why coverage certifies
nonexistence, plus an export guard's decline that leaves the goal open. It
also documents the compiled library: the search, the solver and its outcome
and budget, the projection, the literal samples and model certificates, and
the two certificate checkers, with the boundary between them and the kernel
(on the `nra` proof path the kernel evaluates `checkModel` or
`Covering.checkRefutationWith` on the quoted certificate, after their
compiled copies have accepted it). With
the LRAT path (#11383) it also shows one cell explanation with its learned
resolvents.

## References

- Jovanović, de Moura. *Solving non-linear arithmetic.* IJCAR 2012.
  Model-constructing conflict search.
- Brown, Košta. *Constructing a single cell in cylindrical algebraic
  decomposition.* JSC 2015.
- Nalbach et al. *Levelwise construction of a single cylindrical algebraic
  cell.* JSC 2024.
- Ábrahám, Davenport, England, Kremer. *Deciding the consistency of non-linear
  real arithmetic constraints with a conflict driven search using cylindrical
  algebraic coverings.* JLAMP 2021.
- McCallum. *An improved projection operation for cylindrical algebraic
  decomposition.* In *Quantifier Elimination and Cylindrical Algebraic
  Decomposition*, Springer 1998.
- Collins. *Quantifier elimination for real closed fields by cylindrical
  algebraic decomposition.* 1975.

Of the reduced projection operators, covering refutations use McCallum's
(McCallum 1998), which rests on Tau Ceti's McCallum lifting theorem, and
`cad`'s Lazard operator rests on Tau Ceti's Lazard lifting theorem (§ The Tau
Ceti lifting theorems). See also the
[alignment analysis](../../reports/decision-procedures-alignment.md#nlsat-mcsat-and-cylindrical-algebraic-coverings).
