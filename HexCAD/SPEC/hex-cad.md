# hex-cad

Quantifier elimination over `ℝ` with arbitrary quantifier alternation, and
exploration of semialgebraic sets, by cylindrical algebraic decomposition
(CAD). The governing text is
[future-work § Cylindrical algebraic decomposition](../../SPEC/future-work.md#cylindrical-algebraic-decomposition).
[hex-coverings](../../HexCoverings/SPEC/hex-coverings.md) handles satisfiability and universal goals
without alternation by certifying only the cells a search visits; hex-cad
builds the decomposition the quantifier folds need. The two share the
formula language, the Collins projection, the lifting primitive and the
Hex-local glue to the Tau Ceti theorems.

The theory companion `hex-cad-theory` is specified in
[hex-cad-theory](../../HexCADTheory/SPEC/hex-cad-theory.md).

## Placement and dependencies

`HexCAD` is a Mathlib-free library over `HexCoverings`: it imports the
recursive views, `Coverings.project`, `rootsOver`, `ratBetween`, `holdsAt`
and the three-valued `evalK` from there. On top of them it has its own
projection sets (`Projection.buildFromM`: Collins', McCallum's and Lazard's
operators, with the squarefree-basis and primitivity checks `resultantsM`,
`discResM` and `primCertM`) and its own stacks (`stackOfM`, with Lazard
evaluations of nullified members by `lazardExps`), since a full decomposition
needs operators and stacks that the covering search does not. A primitive
both libraries need is added to `HexCoverings`. `HexCADTheory` (Mathlib, Tau Ceti) holds the certificate
soundness theorems and the `cad` tactic.

`HexCAD` sets `precompileModules`: `cad` runs projection, lifting and
certificate construction during elaboration, and without the flag the `cad` tactic
tests take 1.44 times and the conformance checks 2.09 times as long
([measurement](../../reports/20261216-real-arith-precompile.md)).

## Formula language

Input is `Hex.RealFormula.Prenex n`: `n` free coordinates `x_0, …, x_{n-1}`,
then one coordinate per binder in prefix order, the outermost first. This is
already the CAD variable order: projection eliminates the innermost binder
(the highest coordinate) first, and the free coordinates are the lowest
levels. Output is a `QF n`.

## Compiled pipeline

- **Projection** (`Projection.build`). The normalized factors of the matrix
  polynomials are filed by main variable. The factorizer is bounded and may
  return reducible factors; a decomposition sign-invariant for every level is
  still sign-invariant for the input family. For `k = N - 1, …, 1`
  the factors with main variable `x_k` are projected by
  `Coverings.project k` (Collins' operator over all reducta, then
  factoring), or by McCallum's or Lazard's operator when requested (see
  Projection variants), and the factors of the result are filed at their levels. The
  augmented projection (Hong 1990) also closes the factor sets of the free
  levels under the factors of successive derivatives before they are
  projected.
- **Base phase and lifting** (`liftStack`). Over a sample prefix of length
  `k` the level-`k` factors are specialized and their distinct real roots
  sorted; cell `2i` is the sector below root `i`, cell `2i + 1` the section
  at it. Sectors are sampled at the simplest rational in the gap
  (`ratBetween`), sections at the canonical `RealAlgebraicNumber` root. The
  base phase is the stack over the empty prefix. Roots over an irrational
  prefix come from `HexCoverings.rootsOver`: real roots of the integer
  eliminant, kept when interval evaluation does not exclude zero and an exact
  test confirms it.
- **Factor signs.** Each cell records the signs of its level's factors at its
  sample. A factor vanishes there exactly when it is nullified over the
  prefix or the cell is a section at one of its roots, both known from the
  stack construction; every other sign is nonzero and found by interval
  evaluation at doubling precision, with exact evaluation as fallback.
- **Truth and folds.** When every atom polynomial is a nonzero constant times
  a product of powers of projection factors (the usual case, since the
  factors of the atoms are projection factors), atom signs are products of
  recorded factor signs; otherwise a full sample evaluates the matrix exactly
  (`holdsAt`). A cell of a bound coordinate is true when some (`∃`) or every
  (`∀`) cell of its stack is true. In partial mode (Collins and Hong 1991),
  the default, a bound-level cell whose matrix value is already fixed by the
  atoms of level at most its own is not lifted, and a stack fold
  stops at the first deciding cell. Free levels are always lifted to full
  stacks. `Mode.full` lifts everything.
- **Solution formula** (`solution`). Each free cell has a signature: the
  signs of the free-level projection factors at its sample. When no true and
  false cell share a signature the decomposition is projection-definable
  and the answer is a disjunction of sign conditions over true signatures.
  The construction follows Brown (2001): factors are dropped while the true
  and false signatures stay distinct, each true signature's conjunction is
  widened one factor at a time while it admits no false signature (unrealized
  signatures are don't-cares), conjunctions covered by the rest are removed,
  and the complementary formula over the false signatures is used when it is
  smaller. If the plain projection is not projection-definable, `qe` retries
  with the augmented projection. The answer is re-evaluated at every free
  sample before it is returned.
- **Exploration** (`decompose`). The full sign-invariant decomposition of
  `ℝᴺ` for a family, with its samples and per-level cell counts.

All of this is untrusted producer code. One guard bounds a run's sizes:
before a level's raw projection is factored, `Projection.buildFromM`
declines it under every operator when a member's dense coefficients exceed
`Options.projectionSize` (`projectionName`; the `cad` tactic sets it to
`Hex.Reflect.denseLimit` of the `maxHeartbeats` option, see
[hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#search-termination-and-fall-through)),
and certificate export (`Cert.proveM`, `Cert.certify`) makes the same check
with the same limit on the projection members it recomputes before it
factors them, failing the export with the decline.
No other budget bounds a run: the compiled loops run a `tick` (in the tactic, `Core.checkSystem`) before each
projection level, factorization, Brown step of a Collins pair's coefficient
list (`pscsM`; self pairs are in closed form and run none), resultant evaluated
through `Poly.pscM` (and inside its Brown's sequence before each step, coefficient product and exact division other than sign changes), lifted stack member and cell,
re-evaluated free cell, step of answer synthesis (`solutionM`), and exported
sample, root-count fact, stack root isolation, resultant certificate (and
inside it before each Brown step, coefficient product and exact division of Brown's sequence
other than its sign changes, `Chain.produceM`), member and cell, so `maxHeartbeats` and cancellation stop a long run. Free-cell
collection ticks before each tree node. Exact evaluation at a sample with several irrational
coordinates (specialization, Lazard evaluation, the exact fallback of a factor's sign and
formula evaluation at a sample) ticks before each top-level canonical power, product, sum and
sign, and inside each power, product and sum as described for `Sample.evalM` in
[hex-coverings](../../HexCoverings/SPEC/hex-coverings.md). No tick lies inside a sign, the
square-free core of an eliminant, the factorization during exactification,
the `realRoots` fallback
([hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#search-termination-and-fall-through)),
or the sorting and indexing of a stack's roots.

Three numeric limits remain, none of them a bound on the size of a run (the
canonical-point check on resultant certificates, `nonCanonical`, is a
separate named decline):

- **`exportDegree`** (`Coverings.Budget.exportDegree`, default 64,
  `exportDegreeName`). For a sample with an irrational coordinate, export
  bounds the degree of the field it evaluates in. It declines a sample with
  a coordinate of degree above the guard. When the field of the coordinate
  of largest degree does not contain the others, it also declines a sample
  whose coordinate degrees have a product above the guard, before the search
  for one number field containing them. When the product exceeds the guard,
  it looks for the others in that field only when its degree is at most
  `Coverings.towerDegree` (16), since the recovery's cost grows steeply with
  that degree, and above that it declines the sample by the product even
  when that field contains the others, unless every coordinate is that
  coordinate itself or rational, when export reads the coordinates off. The
  error names the guard, its value and the degree that exceeded it.
- **`exportFuel`** (`Coverings.Budget.exportFuel`, default 12,
  `exportFuelName`). Export refines a sample's isolating interval, and
  brackets a sample coordinate among the other roots, at most this many times,
  starting at 8 bits and doubling the precision after each failure, because
  each refinement is one uninterruptible compiled call. The error names the
  guard and its value.
- **`replayDetSize`** (8). A McCallum or Lazard level is certified only when
  no coefficient of a member has degree above `replayDetSize / 2` in a base
  variable (`primCertM`, the producer's form of the checker's
  `primIn`). Otherwise the operator is refused and the run falls back to
  Collins' operator. This is a downgrade, not a decline: the `cad` tactic
  traces it (`trace.cad`, `fell back from … to …`, with
  `Cert.fallbackCauses`) and names the fallback operator in a later failure
  message.

The `cad` tactic runs export with the default `Budget`, so it uses the first
two at their defaults.

## Certificates for quantifier elimination

A checked answer must establish `∀ x : Fin n → ℝ, Q y. φ (x, y) ↔ ψ x`. The
certificate is the producer's decomposition with literal evidence for each
step; the kernel replays it and nothing is recomputed by search.

1. **Projection witnesses.** Each cover stores its level's family. Every
   nonzero member `q` of `collinsProjectionWith` of the family (the list form
   of Tau Ceti's `Finset.collinsProjection` up to the sign of each member, in
   `HexResultant/Collins.lean`,
   with the Laplace determinant) satisfies `c · q = d · ∏ fᵢ^{eᵢ}` for nonzero
   integers `c`, `d` and members `fᵢ` of the ancestor families, checked by
   multiplication. Sign-invariance of the ancestor families on the base cell
   gives sign-invariance of the projection there, which is the hypothesis of
   Collins delineability.
2. **Cells.** Each child is a root-index cell (`root k a` or `sector lo hi`
   over family members) with a literal sample point in it
   ([hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#literal-samples-and-checked-export)).
   Root-count facts at the point and at the chain's boundary points, for the
   cover's own family only, certify that the cell is valid at the point.
   Below the root, each such point is **linked** to the parent's sample `P`:
   integers `r ∈ ℤ[θ]` and `e > 0` with sign witnesses at the point showing
   that `r(θ)/e` is a root of `P`'s defining polynomial in `P`'s isolating
   interval, hence `P`'s generator, and that each of `P`'s coordinates equals
   the point's. So the point extends the parent's point and lies in every
   ancestor cell, with no root-count facts for ancestor families
   (`HexCADTheory.sampleIn_of_linked`). Delineability then makes it a stack
   cell over the whole base (glue R and C of hex-coverings), connected, with
   every member of its subfamily sign-invariant on it.
3. **Coverage.** Unless the fold has a witness (item 5), the children are
   assigned to every cell of a chain of boundary points, so they cover the
   cylinder (glue V).
4. **Signs.** Each leaf's atom signs, of level at most the leaf's, are exact
   sign witnesses at its point. Each atom is factored over the path, so its
   sign is constant on the cell.
5. **Folds and answer.** A leaf's value is the Kleene value of the matrix
   from those signs. A bound cover folds its children's values; a true child
   under `∃` or a false child under `∀` decides the fold without coverage. At
   the last free coordinate, `ψ` evaluated from checked, path-factored atom
   signs equals the node's value.

Soundness: every point of `ℝⁿ` lies in some checked cell of the last free
coordinate. `ψ`'s atoms are sign-invariant on that cell, so `ψ` is constant
there and equal to the node's value. By induction over the bound levels, the
quantified matrix is also constant on the cell and equal to the fold, since
each bound child is nonempty over every point of its base. The construction
needs only the delineability theorem that the coverings glue already
consumes, not the CAD existence theorems.

**Checker** (`HexCAD/Cert.lean`; McCallum's and Lazard's projections in
`HexCoverings/McCallum.lean`). The certificate is a tree in the
format of hex-coverings' refutation certificates (`Hex.Coverings.Cert`:
root-index `Cell`s, `Point`s with root-count `Fact`s, `Prod` identities
for every member of `collinsProjectionWith` of each level's family, chains
of boundary points and assignments of chain cells to children), with three
changes:

- A leaf carries a truth value: the signs of the atoms of level at most the
  leaf's, checked at its point and factored over the path, must fix the
  matrix to that value by Kleene evaluation (a full sample, or a truncated
  cell of partial mode).
- A cover of a bound coordinate returns the fold of its children's values.
  A witnessing child (true under `∃`, false under `∀`) fixes the fold
  without coverage, because a valid cell is nonempty over the whole base;
  otherwise, and at every free coordinate, the children must cover the
  chain. So partial-mode stacks that stop at a deciding cell certify as
  they are.
- Below the root, a cover lists one link per chain point and one per child
  (`chainLinks`, `childLinks`), in place of the coverings check that a
  point's facts place it in every cell of the path. Export emits facts for
  the cover's own family only; any further facts are still checked.

Every node of the last free coordinate also carries sign evidence for the
atoms of `ψ`, which must evaluate to the node's value. A matrix of arity 0
is compared with the answer by their constant atoms; with no free
coordinates, the answer's constant value must equal the root covering's
value. `certify` runs `qeRun` under `certOptions` of the requested operator
and exports the certificate from the run's decomposition. A McCallum or Lazard
run whose operator is refused, or that is not projection-definable, is
rerun under Collins' inside `qeRun`; one whose certificate fails to export
or to pass the compiled check is rerun under Collins' by `certify`. Other
elimination errors are not retried.
`checkQE` replays the certificate under every operator.

**Soundness** (`HexCADTheory/Cert.lean`, `HexCADTheory/McCallum.lean`,
`HexCADTheory/Lazard.lean`; the lifting steps in `HexCoveringsTheory/McCallum.lean`
and `HexCoveringsTheory/Lazard.lean`).
`checkQE_sound`: if `checkQE S cert = true` then for every `x : Fin S.n → ℝ`,
`Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x`, where `Holds` folds
the prefix over the bound coordinates. `checkQE_sound_prenex` restates it for a
`φ : Prenex n` and `ψ : QF n` through `Prenex.toProp` and `QF.toProp`, under
any operator, the form the `cad` tactic replays; `checkQE_formula` restates it
for Mathlib's first-order formulas. The
proof reuses the per-level glue of refutation soundness. The induction
(`checkQE_sound_of`) is generic in the operator: a `LevelSound op Good` gives
an invariant `Good` of the checker's path and a semantic path, implying
`SemGood` and holding on the empty paths, that a checked projection carries
to each valid child, together with stacks of the roots of the subfamilies the
operator admits (`RootStack`: a delineation, or the real-root parts of a
Lazard delineation). The checker's path records each level's family and the
child's subfamily, whose members are the path factors that projection and
answer witnesses use; the
semantic path has the same cells, read for the family whose root counts the
cover checks (`fibreFamily`), and its set is the base cell. The two paths
coincide except under Lazard's operator. Collins' operator is sound with
`PathGood` (`levelSound_collins`), McCallum's with `McGood`
(`levelSound_mcCallum`), Lazard's with `LzGood` (`levelSound_lazard`).

**Determinant size.** The kernel replays each level's Collins projection
through Laplace determinants of Sylvester matrices, whose cost grows
factorially in the size. The compiled projection computes the same
coefficients without determinants beyond `2 × 2` (`pscsM` and `Poly.pscM`, SPEC
`hex-coverings`), in `O((m + 1) (n + 1))` coefficient operations per pair of
degrees `m` and `n`, so only replay pays that cost. Neither export nor the
checker bounds the determinant size: replay is ordinary kernel reduction and stops at `maxHeartbeats`. Soundness
does not depend on a bound. The one bound left is in `primIn`, which refuses
a coefficient of degree above 4 in a base variable (`replayDetSize = 8`)
before expanding its determinants; a McCallum or Lazard cover with such a
member is not accepted, so certificate runs (`certOptions`) refuse that level
before projecting it and fall back to Collins' operator. Before the kernel check, `cad` estimates
the Laplace work of the certificate (`Hex.CAD.Cert.LaplaceWork.qe`), traces it under
`trace.cad.laplace`, and reports it as information above `LaplaceWork.laplaceInfo`; the
calibration and the corpus census are in SPEC `hex-coverings`.

Collins' projection is not checked over `ℝ⁰`: a cover of the first
coordinate exports no Collins projection, and `projOK` accepts it at
`k = 0`, as `Covering.projOK` does, since every polynomial is
sign-invariant on a point. The kernel therefore computes no principal
subresultant coefficient of the first-level family.

**Resultant certificates.** The resultants of McCallum's and Lazard's
projections, and those of `primIn`, are computed by
`Hex.Coverings.Chain.resultant`: by substitution when one input is linear in
the main variable (`Chain.linearRes`, SPEC `hex-coverings`), which needs no
certificate; otherwise from a subresultant-chain certificate
(`Hex.Coverings.Chain.Cert`) when the cover supplies one and `check` accepts
it, and otherwise by the Laplace determinant. The
inputs are coefficient lists read off canonical members' kernel lists
(`split`, `splitIn`, `deriv`; SPEC `hex-coverings`), and a noncanonical
member's are those of its dense view. The
certificate comes with the inputs' coefficient lists (`Chain.Witness`), which
the kernel compares with the computed coefficients once: it evaluates lazily,
so checking against the computed coefficients directly would recompute them
at every use (on a level-7 `kissing_2_5` pair, 169 s instead of 12 s). Each cover
carries its certificates (`ResCerts`): one per resultant argument (`mcArgs`),
and per member and base variable one per coefficient pair that `primIn`
reads (`pairs`). The value is the Laplace resultant whatever is supplied
(`resultant_eq`), so certificates choose only how the kernel computes it:
`projOK_certs` removes them from the soundness argument, and a missing or
wrong certificate never makes a check fail. The exporter produces them with
`Chain.certify`, which produces none for a linear input, keeps a certificate
only if the compiled check accepts it, and chooses whether the kernel checks
it at an integer point or in packed monomials (SPEC `hex-coverings`); the
choice only changes how long the kernel takes. Collins' projection uses principal subresultant coefficients of
every index, which the certificate does not give; in the kernel it stays on the
Laplace determinant, while the compiled projection reads them all off one Brown
run (`DensePoly.pscs`).

**Tactic** (`HexCADTheory/Tactic.lean`). `cad` proves a first-order goal
over `ℝ` with alternating quantifiers; the real variables of the local
context are parameters. A goal `P ↔ R` with `R` quantifier-free is checked
as the elimination of `P` with answer `R`; any other goal `G` is eliminated
with answer `True`. Hypotheses of the local context that reify
quantifier-free over the parameters are used: `G` is proved as `H → G`, and
an equivalence as `(H → P) ↔ (H → R)`, which is pointwise equivalent to
`H → (P ↔ R)`, so no hypothesis changes what is asked. A hypothesis that
does not reify is dropped; a false verdict reached without it reports the
goal undecided and names the hypothesis and the reifier's reason, since the
goal may hold under it. The elimination and
export run compiled (HexCoverings and HexCAD are precompiled), the compiled
checker vets the certificate before it is quoted, and the kernel evaluates
`checkQE`. The compiled check is `checkQEM`, a copy of `checkQE` with a tick at
every cover, node, chain point, projection member and resultant. At `Id` with
the no-op tick it equals `checkQE` (`checkQEM_id`). The tactic runs it in `EIO`,
where a tick either returns or throws (cancellation, heartbeats), so when the
compiled check returns `false` the kernel's `checkQE` is `false` too. A proof
still has the kernel evaluate `checkQE` itself. A free cell at whose sample
the stated answer differs from the run's answer shows that the stated answer
is wrong, so a false goal, a goal false at some parameter value, or a wrong
answer is reported by name, separately from a certificate the checker
rejects. This report is a compiled diagnosis, not a proof: it waits for the
compiled check (`checkQEM`) of a certificate of the run's own answer, and
when that certificate fails to export or check, the tactic fails as for any
other failure, and the front end goes on to the next method. Agreement at
every free sample does not make the stated answer right, because the free
cells are sign-invariant only for the projection of the left side; the
certificate decides it. A certificate states the answer through those
projection factors, so the answer's atoms must be products of them. When
they are not (`answerUnfactored`), the tactic tries to prove the whole
equivalence true instead, which projects both sides; that attempt can itself
decline, at a named limit, or report the goal false. An equivalence whose right-hand side
is not quantifier-free is proved true. Kahan's ellipse problem with a free centre
checks in the kernel in several minutes, so it is the manual target
`HexCADTheoryKahan`, outside CI.

Encodings are chosen by measurement among the candidates of
[hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#kernel-replay-candidate-encodings-to-benchmark).

## Theory plan (`hex-cad-theory`)

In dependency order:

- **T1. Semantics bridge.** A `Prenex n` denotes a formula of Mathlib's
  `Language.ring.sum Language.order` with the free coordinates as
  parameters (`Prenex.formula`), and `Formula.Realize` of it is
  equivalent to `Prenex.toProp` at every valuation (`Prenex.realize_formula`;
  likewise for `QF`). This states
  the main theorem in the shape of Tau Ceti's `exists_isQF_realize_iff`.
- **T2. Projection witnesses.** Product witnesses over the factor table give
  the hypothesis of `nonempty_delineation_of_signInvariant_collinsProjection`
  at each level; reuses glue P (`HexResultantTheory/CollinsMv.lean`).
- **T3. Cells.** A checked child is valid for its subfamily at the base point of its sample
  (`child_valid`), hence a stack cell over the whole base by the subfamily's
  root stack; it extends a good path (`PathGood.snoc`), meets
  the fibre over every base point (`child_nonempty`), and the assigned
  children cover the cylinder (`exists_assigned`).
- **T4. Folds.** A leaf's Kleene value holds on its whole cell
  (`evalAt_sound`), and so does the quantified matrix (`holds_of_const`). A
  bound cover's fold is the quantified value on the base cell, from a
  witnessing child or from coverage (`cover_sound`).
- **T5. Answer.** At the last free coordinate, `ψ`'s value at the point is
  its value on the cell, which equals the node's value (`agrees_of_answer`,
  `checkQE_sound`).
- **T6. Main theorem.** A checked certificate gives `ψ.IsQF` and
  `∀ v, φ.Realize v ↔ ψ.Realize v` (`checkQE_formula`), a witness of
  `exists_isQF_realize_iff` (`exists_isQF_realize_iff_of_checkQE`). The
  witness is the formula of the certified answer `ψ`, but its terms are
  chosen by `Classical.choose` (`term`), so it is not computed.
- **T7. Decompositions** (deferred: absent from Lean and tracked by #11096,
  as recorded under Deferred in `HexCADTheory/SPEC/hex-cad-theory.md`).
  The specification of `decompose` is a soundness theorem: a checked full
  decomposition, after coordinate reversal, is a `TauCeti.IsCAD` on each of
  whose cells every input is sign-invariant. Tau Ceti's
  `exists_isCAD_signInvariant` proves that such a decomposition exists; its
  conclusion is the property the theorem would establish for the computed
  one. This needs its own certificate. A QE certificate is not a
  decomposition: a child is a cell of a subfamily, children may overlap,
  and a deciding child ends a fold early. A decomposition certificate
  links the inputs to the certified factors by a scaled product identity
  for each nonzero input (zero inputs are sign-invariant everywhere). At
  every level its sample chain contains every distinct root of the
  members whose specialization at the sample is nonzero (a member such as
  `x·t + y` vanishes identically over `(0, 0)`), checked by root counts,
  and the children correspond one to one with
  the chain's sections and sectors, so they are the stack cells of the
  family's delineation. Their root functions are semialgebraic
  (`Delineation.isSemialgebraicStack` over a semialgebraic base), and the
  stacks assemble by `IsCAD.succ`. Tau Ceti's `IsCAD` splits off the first
  coordinate (`Fin.tail`) where Hex appends the last, so the statement is
  about the image of the cells under coordinate reversal.
- **T8. McCallum soundness.** `checkQE_sound` for `Statement.operator =
  .mcCallum` (`levelSound_mcCallum`), by the argument of "Certifying
  McCallum answers" below.
- **T9. Lazard soundness.** `checkQE_sound` for `.lazard`
  (`levelSound_lazard`), by the argument of "Certifying Lazard answers"
  below.

T1 and T6 (`HexCADTheory/Formula.lean`) use
`exists_isQF_realize_iff`'s statement shape only; soundness of a checked
certificate does not depend on it. It, `exists_isCAD_signInvariant`, and the
McCallum and Lazard lifting theorems are all at the current Tau Ceti pin.

## Projection variants

McCallum's operator (`Operator.mcCallum`, McCallum 1998) is available to the
producer as `Options.operator`: the coefficients in the main variable,
the discriminant of each factor and the resultants of distinct factors,
factored. Its decomposition is order-invariant only for a squarefree basis
that is well-oriented. The bounded factorizer may return coarse factors, so
`Projection.build` refuses a level with a zero discriminant or resultant; the
lifting refuses a stack in which any factor is nullified over the prefix
(stricter than well-orientedness, which only excludes nullification over
cells of positive dimension; since the coefficients are projection factors,
nullification at a sample is nullification over its cell). On either refusal
`qeCore` reruns the attempt with Collins' operator. `Result.operator`
records which operator produced the answer.

Lazard's operator (`Operator.lazard`; Lazard 1994, proved by McCallum,
Parusiński and Paunescu 2019) keeps the leading and trailing (lowest
nonzero) coefficients of each factor besides the discriminants and
resultants, and needs no well-orientedness. Over a sample `α` a factor that
is nullified contributes the roots of its Lazard evaluation `lazardEval α f`
to the stack: for `j = 0, 1, …` in turn, `f` is replaced by its
lowest-order derivative in `x_j` that does not vanish identically at
`x_0 = α_0, …, x_j = α_j` (dividing by `(x_j - α_j)^v` and substituting is
`1 / v!` times the `v`-th derivative). The decomposition is
Lazard-valuation-invariant, hence sign-invariant, for every squarefree
basis; a nullified factor's sign is zero on every cell of the stack. As for
McCallum, a level that is not a squarefree basis falls back to Collins.

The squarefree-basis check accepts a level when every factor is primitive
in its main variable (the gcd of its coefficients is constant) and every
discriminant and pairwise resultant is nonzero. With `certified`,
primitivity is the checker's resultant form (`primCertM`), and the gcd is not
computed. Under either smaller
operator, a run that is not projection-definable even after augmentation is
also rerun with Collins': factors nullified over a free cell can leave cells
with equal signatures that Collins' projection separates.

Collins remains the default of `Options`; the `cad` tactic tries Lazard's
first (`Cert.proveM`) and falls back to Collins'. Under `trace.cad` it traces the operator of a
certificate once the compiled checker accepts it, before the kernel replays it
(`certified under …`). A certificate records its operator
(`Statement.operator`): `checkQE` accepts Collins', McCallum's
(`mcProjection`) and Lazard's (`lzProjection`).

### Certifying McCallum answers

The variant consumes Tau Ceti's
`Finset.IsSquarefreeBasis.exists_delineation_orderAt_eq_of_mcCallumProjection`:
over a preconnected analytic submanifold `S` on which every member of
`F.mcCallumProjection B` has constant order (`orderAt`), a squarefree basis
`B` with no fibre nullified on `S` has a delineation. Its stack cells are
analytic submanifolds on which every member of `F` has constant order.
Order-invariance implies sign-invariance, so the rest of the QE soundness
argument is unchanged.

- **One operator per certificate.** The producer chooses one operator for
  the run, so the certificate carries one operator tag and every level of a
  McCallum certificate is a McCallum level. `Projection.build` with
  `certified` checks primitivity one base variable at a time (`primCertM`,
  the producer's form of the checker's `primIn`) before computing the
  level's resultants, and the certification entry point (`certify`)
  reruns with Collins' operator if export or
  replay of the McCallum certificate is refused (`qeCore` returns before
  export, so it cannot see that refusal).
- **Full stacks.** The lifting theorem gives order-invariance only on the
  cells of the whole family's stack. A Collins child may be a cell of a
  subfamily, which can cross roots of other members (over a point, a child
  for the empty subfamily can be the whole line, across the root of `t`).
  At a McCallum level every child is defined by the whole family, and the
  certificate checks that it is a section or sector of the full chain. A
  deciding branch still exports only the cells it needs.
- **Path invariant.** For a McCallum level, `PathGood` is strengthened: the
  base cell is a preconnected analytic submanifold (shared with Lazard:
  `isAnalyticSubmanifold_pathSet_nil` and `exists_stackCell_pathSet_append`
  in `HexCoveringsTheory/Analytic.lean`), and every member of
  every lower family has constant order on it. The lifting theorem
  re-establishes both on each child, for the members of the new family.
  Members of lower families keep their order through the padding of
  coordinates (`orderAt_rename`). Tau Ceti lifts the first coordinate where
  Hex appends the last, so each child is transported along the coordinate
  permutation.
- **The basis.** The level's family is its own basis (`F = B`), so the
  content terms of `mcCallumProjection` are units. The certificate checks
  that each member has positive degree in the main variable, that its
  discriminant and the resultant of each pair are nonzero polynomials, and
  that it is primitive, one base variable `x_j` at a time (`primIn`): some
  nonzero coefficient is free of `x_j`, or two coefficients have a nonzero
  resultant in `x_j`, so no common divisor of the coefficients has positive
  degree in any base variable. The checks read the coefficient lists of
  the denoted polynomial in the main variable (`members`), so a
  noncanonical term list cannot fake a degree or a coefficient
  (`mcProjection`). Primitivity over `ℝ[base]`
  makes a nonzero discriminant give squarefree and a nonzero resultant give
  relatively prime: over the fraction field the polynomials are coprime,
  and constant divisors of a primitive polynomial are units
  (`HexResultantTheory/Primitive.lean`, no unique factorization needed).
- **Non-nullification.** Below the root each cover carries, for every
  member, a sign witness at the parent sample for a nonzero coefficient
  (`Fibre`, `fibreFamily`). Every coefficient is a projection member, so it
  has constant order on the base cell, so it is nonzero throughout, and the
  member is nullified nowhere on the cell, which is `hfiber`. Over `ℝ⁰` a member of
  positive degree is its own nonzero fibre. A member nullified over the
  sample makes export fail, and the run falls back to Collins.
- **Projection glue.** Constant order transfers to `F.mcCallumProjection B`
  from the lower families. Order is additive over products, so a member
  that is a `Prod` witness of lower family members has constant order.
  The remaining terms do not match syntactically. Tau Ceti takes every
  coefficient up to the actual degree, including zero ones, which have
  infinite order everywhere; Hex projects `Res(f, f′)` for degree at least
  two, where `Res(f, f′) = ±lc(f) · disc(f)` and the finite constant order
  of the leading coefficient cancels; a linear member's discriminant is a
  unit; contents are units; and resultants of swapped pairs agree up to
  sign. Degrees are those of the denoted polynomials.
- **Replay cost.** Each discriminant resultant `Res(f, f′)` and pairwise
  resultant is computed once and serves both the basis check
  (`Res(f, f′) ≠ 0`) and the projection witness. The basis checks apply at
  every level, including the first, over `ℝ⁰`, where the base is a point
  (a 0-dimensional analytic submanifold) and the projection members are
  integer constants; one lifting theorem then serves every level. The
  producer does not project the first level, so a first-level family that
  is not a squarefree basis is found at export and the run falls back to
  Collins'.

### Certifying Lazard answers

The variant consumes the squarefree-basis form of Tau Ceti's Lazard lifting
theorem (`nonempty_lazardDelineation_of_lazardProjection` with
`IsSquarefreeBasis` in place of `IsIrreducibleBasis`). Over a preconnected
analytic submanifold `S` on which every member of `F.lazardProjection B` has
constant Lazard valuation, a squarefree basis `B` has a Lazard delineation,
whose stack cells are again such submanifolds with every member of `F`
Lazard-valuation-invariant. Valuation-invariance implies sign-invariance.

- **One operator per certificate**, as for McCallum, with the same fallback
  to Collins'.
- **The basis.** As for McCallum, without the constant coefficient: each
  member has positive degree, `Res(f, f′)` and each `Res(f, g)` are nonzero,
  and each member is primitive in the main variable, certified one base
  variable `x_j` at a time (`primIn`): some nonzero coefficient is free of
  `x_j`, or two coefficients have a nonzero resultant in `x_j`. Then no
  common divisor of the coefficients has positive degree in any base
  variable, so it is a unit over `ℝ`. A constant coefficient certifies
  every variable at once. No non-nullification is needed.
- **Full stacks and path invariant.** Children are cells of the whole
  family's Lazard stack. The path invariant (`LzGood`) is constant Lazard
  valuation of every lower family member on the base cell, the analogue of
  McCallum's constant order. The base cell is the set of the semantic path,
  whose levels carry the Lazard evaluations the cover's counts were read
  for, while the path factors stay the family members.
- **Fibre evidence.** Every cover below the root carries one `Fibre` per
  family member, in family order. For a member that is not nullified at the parent sample
  the exporter emits no exponents and one nonzero-coefficient witness for the
  fibre (the checker also accepts all-zero exponents with no zero
  obligations). For a nullified member the cover replays its Lazard evaluation
  (`lazardOf`): for each base coordinate `x_j` in turn, the order `v_j` of
  the lowest divided derivative (`1 / v!` times the `v`-th derivative) that
  does not vanish identically at the sample, with a sign-zero witness at
  the parent sample for every coefficient, in the later coordinates, of the
  lower ones, and a nonzero-coefficient witness for the final evaluation.
  Differentiation in `x_j` commutes with substituting the earlier
  coordinates, so the evaluation is the specialization of the mixed
  divided derivative of orders `v`, an integer polynomial. The cover's root
  counts are read for the evaluation in place of the member
  (`fibreFamily`). The final nonzero witness makes each `v_j` the largest
  power removed, and since every member has an entry no evidence can be
  omitted. The obligation for `x_j` has the `j + 1` coordinates
  `x_0, …, x_j`, at most as many as the sample, whose sign check reads only
  the coordinates it uses. The Lazard delineation
  fixes the removed exponents over the whole base cell, so at every point of
  the cell the specialization of the divided derivative replayed at the
  sample is the Lazard evaluation there (`lazardOf_sound`, `lazardFibre_eq`). Cells
  valid for the Lazard evaluations at a sample are cells of the Lazard
  stack (`HexCADTheory/LazardStack.lean`, `HexCADTheory.LazardDelineation.isStackCell`):
  the real-root part `∏ (X - θᵢ)^{mᵢ}` of each evaluation has the same real
  roots and a constant degree, so it is delineated by the stack's root
  functions.
- **Replay cost.** The checker groups the coefficients of each lower
  derivative by filtering once per distinct exponent in the later coordinates
  (`coeffsAfter`). For a nullified member of `t` terms in `n` coordinates with
  orders `v`, grouping costs `O(|v|₁ · t · g · n)` kernel list operations,
  where `g ≤ t` is the largest number of those exponents in any lower
  derivative; that is `Θ(t²)` for a dense member whose first order is
  proportional to its degree. Forming the lower derivatives adds
  `O(t · Σ_j v_j²)` binomial steps. Each zero obligation also costs a sign
  check at the parent sample, which substitutes the sample into every term of
  the obligation and depends on the sample and the witness.
- **Valuation order.** Lazard valuations are taken in the producer's order
  `x₀, x₁, …` of Hex coordinates. Tau Ceti's lifting theorem takes each
  member with the lifted coordinate last (`finSuccEquivLast`), and states
  valuation-invariance on its stack cells with the coordinates read in that
  order (`lazardValuation_snoc_eq_of_mem_stackCells`); a plain reversal of
  Hex coordinates would reverse the producer's valuation order.
- **Projection glue.** As for McCallum, with constant Lazard valuation in
  place of constant order (`ValConst`), and the leading and trailing
  coefficients, the first and last nonzero coefficient lists, in place of
  every coefficient (`LzSpec`).

## Conformance

`conformance/HexCAD/Conformance.lean` checks projection sizes, hand-counted
cell counts of full decompositions, solution-formula construction and
refusal, and every committed elimination against its hand-derived answer at
rational points. `hexcad_emit_fixtures` emits the corpus answers under
each of Collins', McCallum's and Lazard's operators requested;
`scripts/oracle/cad_z3.py` proves each answer equivalent to a committed
reference answer with pinned Z3 (quantifier-free `nlsat`) and also asks Z3's
quantified procedures for a counterexample to `φ ↔ ψ`, counting their
`unknown`s.

The corpus (`conformance/HexCAD/Corpus.lean`) holds the standard small
examples: Collins' circle and parabola, Kahan's ellipse in the unit circle
with free centre, the Davenport–Heintz formula
`∃ c ∀ b ∀ a. (a = d ∧ b = c) ∨ (a = c ∧ b = 1) → a² = b`, the general
quadratic, and sentences and eliminations with `∀∃` and `∃∀` alternation.

## Benchmarks

`hexcad_bench` registers the standard examples as fixed benchmarks and the
full decomposition of `n` lines in general position as a parametric family
(`Θ(n⁴)`: each cell records one sign per factor of its level, so the
`Θ(n²)` base cells over `Θ(n²)` base factors and the `Θ(n³)` stack cells
over `n` lines each give `Θ(n⁴)`; isolating and sorting each stack's roots is
`O(n log n)`, counting rational operations as unit cost).
Kahan's ellipse with free centre and free axis (four coordinates, two
bound) and the Davenport–Heintz family `Φ_k` beyond `k = 1` are the
doubly exponential stress cases. They are fixed registrations, with no
scaling claim: Kahan's ellipse under McCallum's and Lazard's operators and
`Φ_2(x, 1)` under Lazard's. Collins' operator on Kahan's ellipse takes about 25 minutes, and
the projection of `Φ_3(x, 1)` exceeds the 32G memory cap under Collins' and Lazard's operators
([hexcad-performance](../../reports/hexcad-performance.md)).
A `compare` group runs `qe` under Collins', McCallum's and Lazard's operators on the corpus cases
where none falls back and checks that the answers agree at fixed rational points. The certificate
path of the `cad` tactic (`Cert.certify` under Lazard's operator) has fixed registrations on
Kahan's ellipse with free centre and on `Φ_2(x, 1)`, representative observations with no scaling
claim.
On Kahan's ellipse the cost is in the lifting shared by all operators, not in Collins'
projection (19 ms). A stack over a prefix with several irrational coordinates is specialized by
canonical arithmetic and gets an eliminant of the product of the coordinate degrees, so a few
such stacks dominate. Lazard's projection keeps this case at a degree product of at most 4, and
evaluation in the number field of the prefix is #11849
([hexcad-performance §Known limits](../../reports/hexcad-performance.md#known-limits)).

## References

- G. E. Collins, Quantifier elimination for real closed fields by
  cylindrical algebraic decomposition, 1975.
- G. E. Collins and H. Hong, Partial cylindrical algebraic decomposition for
  quantifier elimination, J. Symbolic Comput. 12 (1991).
- H. Hong, An improvement of the projection operator in cylindrical algebraic
  decomposition, ISSAC 1990.
- C. W. Brown, Simple CAD construction and its applications, J. Symbolic
  Comput. 31 (2001); Improved projection for CAD's of `ℝ³`, ISSAC 2001.
- J. H. Davenport and J. Heintz, Real quantifier elimination is doubly
  exponential, J. Symbolic Comput. 5 (1988).
