# hex-cad

Quantifier elimination over `ℝ` with arbitrary quantifier alternation, and
exploration of semialgebraic sets, by cylindrical algebraic decomposition
(CAD). The governing text is
[future-work § Cylindrical algebraic decomposition](../future-work.md#cylindrical-algebraic-decomposition).
[hex-coverings](hex-coverings.md) handles satisfiability and universal goals
without alternation by certifying only the cells a search visits; hex-cad
builds the decomposition the quantifier folds need. The two share the
formula language, the Collins projection, the lifting primitive and the
Hex-local glue to the Tau Ceti theorems.

This document also specifies `hex-cad-theory`.

## Placement and dependencies

`HexCAD` is a Mathlib-free library over `HexCoverings`: it imports the
recursive views, `Coverings.project`, `rootsOver`, `ratBetween`, `holdsAt`
and the three-valued `evalK` from there and adds no second projection or
lifting implementation. A primitive both libraries need is added to
`HexCoverings`. `HexCADTheory` (Mathlib, Tau Ceti) will hold the
certificate soundness theorems; it does not exist yet.

## Formula language

Input is `Hex.RealFormula.Prenex n`: `n` free coordinates `x_0, …, x_{n-1}`,
then one coordinate per binder in prefix order, the outermost first. This is
already the CAD variable order: projection eliminates the innermost binder
(the highest coordinate) first, and the free coordinates are the lowest
levels. Output is a `QF n`.

## Compiled pipeline

- **Projection** (`Projection.build`). The normalized irreducible factors of
  the matrix polynomials are filed by main variable. For `k = N - 1, …, 1`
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

All of this is untrusted producer code. `Budget.cells` bounds the number of
cells of each lifting run; exhaustion is an error, never an answer.

## Certificates for quantifier elimination

A checked answer must establish `∀ x : Fin n → ℝ, Q y. φ (x, y) ↔ ψ x`. The
certificate is the producer's decomposition with literal evidence for each
step; the kernel replays it and nothing is recomputed by search.

1. **Projection witnesses.** The literal factor table `P_0, …, P_{N-1}`. For
   each level `k ≥ 1`, every member `q` of
   `collinsProjectionWith det (P_k as univariate polynomials)` (the list form
   of Tau Ceti's `Finset.collinsProjection`, in `HexResultant/Collins.lean`)
   is zero or satisfies `q = c · ∏ fᵢ^{eᵢ}` for a nonzero integer `c` (the
   signed content) and factors `fᵢ` of lower levels, checked by
   multiplication; a nonzero constant member has the empty product. Each
   matrix polynomial carries the same kind of product witness over the factor
   table. Sign-invariance of the factors gives sign-invariance of the
   products. This generalizes the scaling witnesses of
   `signInvariant_collinsProjection_of_scaled` from a single stored
   representative to a product of stored factors.
2. **Cell tree.** Each cell carries its literal sample coordinate (a rational
   or a minimal polynomial with an isolating interval, as in
   [hex-coverings](hex-coverings.md#literal-samples-and-checked-export)) and
   each lifted stack the complete sorted root list of its level's factors
   over the sample, with a Sturm or Thom-encoding count over `ℚ(α)` proving
   that the list is complete. By Collins delineability applied to the checked
   projection, applied level by level, the root counts and order are constant
   over the base cell, so the stack cells partition the cylinder (glue items
   R, C and V of hex-coverings).
3. **Signs.** The sign of every atom polynomial at every full sample (for
   unlifted cells of partial mode, of the atoms that fix the matrix value) and
   of every free-level factor at every free sample, as exact sign
   certificates over the sample's field.
4. **Folds.** The quantifier folds and the solution formula's agreement with
   the signature table are Boolean computations on the replayed data
   (`Term.admits` on literal signatures), checked by reflection.

Soundness: every point of `ℝⁿ` lies in exactly one free cell; every
free-level factor is sign-invariant on it, so `ψ` is constant there and equal
to its value at the sample; every bound-level stack over it is delineable, so
the quantified formula is constant there and equal to the fold. The answer
therefore agrees with the formula on each cell. The construction needs only
the delineability theorem the coverings glue already consumes, not the CAD
existence theorems.

**Checker** (`HexCAD/Cert.lean`). The certificate is a tree in the
format of hex-coverings' refutation certificates (`Hex.Coverings.Cert`:
root-index `Cell`s, `Point`s with root-count `Fact`s, `Prod` identities
for every member of `collinsProjectionWith` of each level's family, chains
of boundary points and assignments of chain cells to children), with two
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

Every node of the last free coordinate also carries sign evidence for the
atoms of `ψ`, which must evaluate to the node's value. A closed matrix is
compared by its constant atoms. The theorem to prove is
`checkQE S cert = true → ∀ x, (Q y. φ (x, y)) ↔ ψ x`, reusing the per-level
glue of refutation soundness. `certify` runs `qe` under Collins' operator
and exports the certificate from the run's decomposition (`Result.problem`,
`Result.tree`).

Encodings are chosen by measurement among the candidates of
[hex-coverings](hex-coverings.md#kernel-replay-candidate-encodings-to-benchmark).

## Theory plan (`hex-cad-theory`)

In dependency order:

- **T1. Semantics bridge.** A `Prenex n` denotes a formula of Mathlib's
  `Language.ring.sum Language.order` with the free coordinates as
  parameters, and `Prenex.realize` agrees with `Formula.Realize`. This states
  the main theorem in the shape of Tau Ceti's `exists_isQF_realize_iff`.
- **T2. Projection witnesses.** Product witnesses over the factor table give
  the hypothesis of `nonempty_delineation_of_signInvariant_collinsProjection`
  at each level; reuses glue P (`HexResultantTheory/CollinsMv.lean`).
- **T3. Stacks.** Glue O, R, C and V from hex-coverings, applied to the cell
  tree: the replayed stacks partition each cylinder into sign-invariant
  cells.
- **T4. Folds.** Partial-mode truncation (the matrix value fixed by atoms of
  level at most `k` is constant on the cylinder over a level-`k` cell) and
  the quantifier folds over a partition of the fibre.
- **T5. Solution formula.** Agreement on the signature table implies
  agreement on every free cell.
- **T6. Main theorem.** A checked certificate gives `ψ.IsQF` and
  `∀ v, φ.Realize v ↔ ψ.Realize v`, a concrete witness of
  `exists_isQF_realize_iff`. `exists_isCAD_signInvariant` is the
  specification of `decompose`: a checked full decomposition is an `IsCAD`
  adapted to the family.

T6 consumes `exists_isQF_realize_iff` and `exists_isCAD_signInvariant` only
as statement shapes; soundness of a checked certificate does not depend on
them. Both are on Tau Ceti `main` but not at the current pin `1c497c3`
(they first appear in `74f8bed` and `c8119ff`). The monorepo moves to Tau
Ceti `main`, with its Mathlib, once Tau Ceti is on Lean `v4.37.0-rc2`; that
bump is done monorepo-wide, separately from this library. T1 and T6, and the
McCallum and Lazard certificate variants, start on the new pin. T2–T5 use
only the delineability theorem at the current pin.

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
discriminant and pairwise resultant is nonzero. Under either smaller
operator, a run that is not projection-definable even after augmentation is
also rerun with Collins': factors nullified over a free cell can leave cells
with equal signatures that Collins' projection separates.

Collins remains the default, and certificates remain Collins-only.
Certifying McCallum answers is a separate variant (see the governing text):
the certificate must carry order-invariance evidence and the
well-orientedness checks. Certifying Lazard answers needs Lazard valuations
at the samples and the reversed coordinate order of
`lazardValuationReindex Fin.revPerm` (the valuation above is taken in
`x_0, x_1, …`, the order in which Hex coordinates are eliminated last to
first). Their Tau Ceti theorems are on `main` only and need the same repin.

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
(`Θ(n³ log n)`: `Θ(n²)` base cells with stacks of `2n + 1` cells).
Kahan's ellipse with free centre and free axis (four coordinates, two
bound) and the Davenport–Heintz family `Φ_k` beyond `k = 1` are the
doubly exponential stress cases.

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
