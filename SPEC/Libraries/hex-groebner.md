# hex-groebner

Finite-field Gröbner bases by Faugère's F4 algorithm, with a production
implementation in Lean, specialized native operations, and independently
checkable certificates. The target is a state-of-the-art F4 implementation:
the fastest fully open-source implementation over finite fields, and ideally
the fastest implementation available, including proprietary systems.

This is a continuing performance requirement. A correct implementation that
matches a textbook algorithm, or beats an obsolete comparator, does not
complete the performance objective. Useful implementations may ship before
that objective is reached. Preserve the outstanding comparisons and measured
obstacles in the implementation issue. Revisit representations, generated
code and native operations as Lean compiler and runtime improvements ship.
Do not lower the objective to match a temporary compiler limitation.

## Scope and library placement

`HexGroebner` is Mathlib-free. Its namespace is `Hex.Groebner`. It depends on
`HexBasic`, `HexArith`, `HexModArith` and `HexMvPoly`, with `HexGFqField` and
`HexGF2` supplying extension-field adapters. `HexGroebnerTheory` depends on
`HexGroebner`, `HexMvPolyTheory`, `HexModArithTheory` and `HexGFqTheory`, plus
Mathlib. This document specifies both libraries.

The executable F4 implementation, field adapters, packed storage, monomial
tables, matrix construction, elimination, certificate data and Boolean
checkers belong in `HexGroebner/`. Native sources belong in
`HexGroebner/ffi/`. Mathlib ideal semantics, the Buchberger criterion,
correspondence proofs and certificate soundness belong in
`HexGroebnerTheory/`. State elementary executable invariants without Mathlib
where practical. Do not duplicate ideal theory in the executable library.

Provide these capabilities:

- Reduced Gröbner bases of finitely generated ideals over finite fields,
  including homogeneous, inhomogeneous, positive-dimensional and inconsistent
  systems.
- Direct F4 in degree reverse lexicographic, graded lexicographic,
  lexicographic and elimination block orders. Degree reverse lexicographic
  order is the primary performance target.
- Signature-based F4 candidate production alongside plain F4, with degree
  reverse lexicographic order over prime fields as its primary target.
- Deterministic elimination and accelerated probabilistic candidate
  computation, with a checked complete-result interface.
- Polynomial division, canonical normal forms against a completed basis,
  and separate positive and negative ideal-membership certificates.
- Reusable computation state, reproducible random state, work counters,
  bounded execution and independently bounded certificate construction and
  checking.

Rational reconstruction over `ℚ`, FGLM, Gröbner walks, root enumeration, and
general module and noncommutative bases are separate extensions. Keep
monomial tables and F4 traces reusable by those consumers. Signature module
monomials are internal labels of the signature-based route, not a module
Gröbner-basis API.
An implementation over a finite extension field is in scope, not a promise
to compute over the rationals by pretending a large prime is characteristic
zero.

Ordinary polynomials over `𝔽₂` are in scope. They satisfy neither `x² = x`
nor `x^q = x` as formal polynomial identities. The specialized Boolean
quotient representation and Boolean F4 library described in
[future work](../future-work.md#boolean-polynomial-systems) remain separate.
Here field equations participate only when explicitly supplied as generators.

## Coefficient fields and input contracts

The algebraic algorithms require executable lawful field operations and
decidable equality. Reuse `Lean.Grind.Field K` and existing Hex field
instances. Finite-field metadata and optimized encoding are additional
explicit data, not a second incompatible field hierarchy. An adapter records
the characteristic, extension degree, defining polynomial or other exact
field presentation, canonical element encoding and its inverse. Prove that
encoding preserves equality and the arithmetic used by the implementation.
Do not enumerate a field merely to establish its cardinality.

The first optimized domain is `ZMod64 p` for prime `2 ≤ p < 2^31`, matching
`ZMod64.Bounds`. Support all those primes, including characteristic two,
using coefficient-width specializations rather than forcing every residue
through a 64-bit heap object. Require actual primality evidence for field
operations. Composite moduli are invalid field inputs, even when a particular
matrix happens to have invertible pivots. Raw input can accept supplied
prime evidence or use Hex's checked primality facilities within a budget.
No unchecked Boolean flag stands for primality.
For `p < 2^31`, `Hex.Nat.isPrimeTrial` and its soundness/completeness
theorems in `HexArith` provide checked trial division. Using that
route requires no additional primality-library dependency.

Provide generic adapters for the quotient fields in `HexGFqField` with
supplied irreducibility evidence, and the packed characteristic-two fields
in `HexGF2`. Conway tables are conveniences, not a bound on supported field
presentations. Preserve the defining polynomial and basis in serialized data
and comparisons. Equal cardinalities do not make coefficient encodings
interchangeable. Every extension modulus must have positive degree as well
as supplied irreducibility evidence. Reject constant moduli, including `1`:
`GF2Poly.Irreducible 1` holds, but its quotient is the trivial ring. The
`GF2nPoly` adapter must install `GF2nPoly.fieldOfDegreePos` from the
positive-degree proof. The `HexGFqField` adapter retains the corresponding
`hf` parameter. Reject reducible moduli and invalid presentations too.

The performance programme includes larger machine-word primes and specialized
extension-field arithmetic. Add a lawful carrier or widen the existing
carrier with proofs before advertising larger modulus support. Do not
silently bypass `ZMod64.Bounds`. A generic lawful finite-field adapter remains
usable when no specialized kernel applies, with the selected route reported.
Primes `p ≥ 2^31` are supported only through the generic prime adapter
`Adapter.primeOf`, whose natural residue codes present `ZMod p` for every
prime with supplied evidence. Below `2^62` the adapter installs a native
residue elimination kernel on 64-bit words (`Extension.Field.prime`); from
`2^62` on it takes the portable route, for any prime. Both are the unchecked
extension-field producer with independent certificate checking, and neither
claims to be competitive with the optimized route below `2^31`.
No unimplemented shared finite-field interface is a prerequisite for the
prime-field F4 implementation.

Deliver the optimized prime-field route first, then extension-field adapters
and wider-prime optimizations without changing the meaning of completed
results. Partial field coverage must be explicit in release documentation
and performance claims. It does not complete the finite-field scope.

Input fixes the number and ordering of variables, field presentation and
monomial order. Raw terms are checked for arity and coefficient range,
combined on repeated monomials, stripped of zero coefficients and sorted.
Conversions to and from `Hex.MvPoly` preserve every coefficient. Validate
serialized counts, indices, lengths and size arithmetic before allocation.

For `n = 0`, nonzero generators are constants and generate the unit ideal.
Empty or all-zero generators have the empty reduced basis. The unit ideal
has basis `[1]`. Zero generators and duplicates require no special caller
precondition. A reduced basis has no zero polynomial, every leading
coefficient is one, no monomial of one basis polynomial is divisible by the
leading monomial of another, and the polynomials are sorted by decreasing
leading monomial. These conventions make output canonical for fixed input
field and monomial order.

## Monomial orders and packed polynomials

Use `Hex.MvPoly` and its kernel term lists for interchange and certificate
semantics. The F4 hot representation is a separate compact sparse format.
Do not use `ExtTreeMap`, lists of arbitrary-precision exponents or generic
boxed coefficient arrays as the intended production representation.

An order carries the faithful total-order, multiplication compatibility,
zero-minimality and well-foundedness laws of `IsMonomialOrder`. A transitive
comparator alone is insufficient. Define block orders from ordered disjoint
variable blocks with lawful component orders, with explicit block precedence
and complete variable coverage. Reject local orders. Weighted orders require
positive weights and the corresponding laws before use. Internal column
sorting must agree exactly with the selected mathematical order.

Provide packed exponent storage with checked width selection, monomial
hash-consing, integer monomial identifiers, cached degree and hash data, and
fast divisibility tests. Hash collisions require full equality checks.
Divisibility masks may reject impossible divisors but never certify an
unverified divisor. LCM, quotient and product operations must check their
exponent bounds. Widen and re-encode, or return explicit representation
exhaustion, before overflow. Never wrap exponents or confuse a hash-table
slot with a stable monomial identifier after rehashing.

Store supports and coefficients in compact contiguous buffers, with metadata
separate where that improves access. Reuse arenas across F4 rounds. Preserve
stable identifiers across growth and clearly delimit the lifetime of
round-local identifiers. Sort supports once when constructing canonical rows
instead of repeatedly converting through the interchange representation.
Keep immutable basis data borrowed and mutable workspaces uniquely owned.

The monomial table must support batched insertion of multiplied supports,
cached product hashes where valid, reserved capacity and efficient reducer
lookup. Reducer choice considers sparsity and degree. Cache multiplied
reducers when measured reuse justifies the memory, including F4's Simplify
optimization. All caches include the field, order and basis identity needed
to prevent reuse under incompatible inputs.

## Public operations and resource limits

The names below describe the intended API under `Hex.Groebner`. Concrete
records may evolve without weakening these contracts.

| Operation | Result and contract |
| --- | --- |
| `computeWith` | A candidate reduced basis or explicit exhaustion, with advanced random state and computation statistics. A candidate is not a certificate. |
| `certifyWith` | Check a candidate against the original generators and construct a complete certificate, or report rejection or exhaustion. |
| `basisWith` | Compute and certify. Success contains the reduced basis and its accepted certificate. |
| `divideWith` | Quotients and a remainder satisfying the reconstruction identity, with every remainder monomial irreducible by the supplied divisors. |
| `normalFormWith` | The unique normal form against a certified basis. |
| `memberWith` | Membership with cofactors, nonmembership with a certified basis and nonzero normal form, or exhaustion. |
| `checkBasis` | Boolean replay of a complete basis certificate tied to the field, order and original generators. |
| `checkMember`, `checkNonmember` | Independent Boolean checks for the two membership certificate kinds. |

Invalid input, exhausted resources and rejected certificates are distinct.
An incomplete basis, an unfinished degree batch or a probabilistically
missed pivot is never a completed answer. Candidate APIs are explicitly
named and documented as unchecked. No coercion upgrades them to certified
results. Independent candidate checking must accept correctly formed results
without relying on the producer's seed, heuristics or internal state.

Limits cover memory, monomials, pairs, matrix entries, rounds, arithmetic
work, random retries, certificate size and replay work. State each unit.
Check multiplication and addition of allocation sizes for overflow. Charge
nested operations to the remaining parent allowance rather than resetting
their limits. Native bulk calls have a bounded work quantum so cancellation
and exhaustion can be observed between calls. Wall-clock cancellation is an
operational interruption, not mathematical evidence of absence.

Partial results may expose a resumable state but must retain unresolved
pairs, order/field identity and advanced random state. Resumption with
incompatible inputs is invalid. No hidden unbounded fallback follows an
exhausted call. Termination of unbounded mathematical execution is a property
of the reference F4 of
[§Reference F4 and executable refinement](#reference-f4-and-executable-refinement),
not a promise about any finite allowance.

## F4 algorithm and invariants

Implement the executable operations described by Faugère's F4 algorithm.
Maintain the evolving basis, its leading monomial ideal, a critical-pair
queue and the dependency information needed by pair criteria.

1. Normalize input generators and eliminate initial redundancies without
   changing their ideal. Create the initial critical pairs. Before
   normalization, `computeWith` may apply a gated unit saturation. If a
   generator `b = c + a·m` has a nonzero constant `c`, every variable `z`
   dividing `m` is a unit modulo the ideal. A generator `f` may then be
   replaced by `(f − s·b)/z^k` when `s` cancels its constant. The gate is a
   heuristic: grevlex, and the rewrite lowers the degree of at least two
   generators and at least half of them. The equality of ideals is proved.
2. Select a degree or sugar-degree batch. Make batch size and pair limits
   configurable and report them. Fair selection must eventually process or
   soundly discard every outstanding pair.
3. Construct multiplied basis rows for selected pairs. Symbolic
   preprocessing closes their supports under required reducers and assigns
   columns in decreasing monomial order. Share repeated monomials and rows.
4. Reduce the resulting Macaulay matrix by specialized finite-field linear
   algebra. Extract rows whose leading monomials add information beyond the
   existing reducer rows. Zero reductions add no polynomial.
5. Normalize new polynomials, update the basis and pair queue, and apply
   sound redundancy and pair criteria. Each accepted new leading monomial
   lies outside the preceding leading monomial ideal.
6. When the queue is resolved, remove redundant generators, interreduce,
   make the result monic and sort it canonically.

Implement Buchberger's product and chain criteria and the Gebauer-Möller
pair installation strategy. Prove the conditions under which each pair is
discarded. Deleting a basis polynomial must preserve both ideal generation
and the unresolved-pair obligations. Degree selection and a heuristic
decision that a row is probably redundant cannot substitute for those laws.

The key algebraic invariants are preservation of the generated ideal,
correct polynomial meaning of every matrix row, correspondence of column
indices with monomials, and completeness of the resolved-pair information.
Prove strict growth of the leading monomial ideal at an insertion and use
Dickson's lemma, together with fair finite processing between insertions,
for termination. Finiteness of the coefficient field alone does not prove
termination of a polynomial algorithm. The reference F4 proves them for its
own rounds. The executable's rounds differ, so its termination applies the same
growth argument to the executable rounds.

Inhomogeneous systems support documented fair total-degree and sugar-degree
strategies, with an explicit choice retained across resumption. Total-degree
selection uses the actual critical-pair LCM degree; sugar labels remain separate
propagated metadata. A new pair may have lower degree than an earlier batch.
Neither scheduling strategy replaces pair coverage, the Gröbner-property proof
or independent final certification. Verified homogenization and dehomogenization
is another permitted route. If homogenization is used, prove the
order compatibility and dehomogenization result. Do not assume that a basis
computed in one order remains a basis after reordering the output.

## Signature-based F4

Provide signature-based F4 as a second candidate route beside plain F4. It
follows the framework of the Eder–Faugère survey: each round is an F4 Macaulay
matrix whose rows carry signatures, and signature criteria can avoid building
many rows that would reduce to zero. The route shares the field adapters,
packed polynomials, monomial arena, reducer lookup, symbolic preprocessing,
matrix kernels, final interreduction and result types of plain F4. Degree
reverse lexicographic order over the optimized prime-field route is its
primary target. Other lawful orders and fields may use it once they have the
same conformance coverage.

Input normalization brings the generators to reduced row echelon form by
deterministic elimination, which preserves the ideal, discards zero rows and
sorts the remaining rows by increasing leading monomial. The results
`f₁, …, fₘ` are the indexed generators; their indices are fixed for the rest
of the computation. A labelled polynomial is a pair `(u, g)` of a module
element `u = Σⱼ aⱼ eⱼ` and its image `g = Σⱼ aⱼ fⱼ`. Its signature `sig(u)` is
the leading module monomial of `u`; different lifts of the same polynomial can
have different signatures. The implementation stores only `g` and `sig(u)`.
The signature order is a fixed well-founded total order on module monomials,
compatible with multiplication by monomials and restricting to the selected
monomial order on each component. The reference route uses the Schreyer
order: compare `t·lm(fᵢ)` with `s·lm(fⱼ)` in the selected monomial order, then
the indices, with `eᵢ > eⱼ` for `i > j`. Any other signature order is a
separately named strategy, retained in results and continuations. For
labelled polynomials `(u, g)` and `(v, h)` with nonzero images, the ratio
comparison `ratio(g) < ratio(h)` holds when `lm(h)·sig(u) < lm(g)·sig(v)`;
equal ratios are the singular case.

The labelled basis starts with the indexed generators `(eᵢ, fᵢ)`. Maintain it
together with one minimal set of syzygy signatures per index and the pending
signatures. Each element added to the basis, including each generator, is
paired with every earlier element, including earlier elements added in the
same round. A pair of distinct ratios is regular: its pending signature is the
larger of its two multiplied signatures. Pairs of equal ratio are not formed.
Syzygy signatures consist of:

- for generators `fᵢ` and `fⱼ`, the larger of `lm(fⱼ)·eᵢ` and `lm(fᵢ)·eⱼ`,
  from their Koszul syzygy; in the Schreyer order this is `lm(fⱼ)·eᵢ` for
  `j < i`;
- for each new element `(u, g)` and generator `fⱼ`, the larger of
  `lm(fⱼ)·sig(u)` and `lm(g)·eⱼ` when they differ, from the principal syzygy
  `fⱼ·u − g·eⱼ`; nothing is inserted when they are equal;
- the signatures of regular pairs with coprime leading monomials;
- the signatures of rows reduced to zero.

Each round proceeds as follows.

1. Select the pending signatures of least selection degree, the degree of
   the Schreyer monomial `t·lm(fᵢ)` of `t·eᵢ`. When the batch limit caps a
   degree class, select its increasing-signature prefix, counting only the
   signatures the syzygy criterion of step 2 keeps where that criterion is
   applied to the whole class first. The selection degree
   must be compatible with the signature order. For monomial orders that are
   not degree compatible, select by signature alone.
2. Apply the syzygy criterion: discard a pending signature divisible by a
   syzygy signature of the same index.
3. Apply the rewrite criterion: a signature `s` yields at most one row,
   `a·g` for the basis element `(u, g)` of largest ratio with `sig(u)`
   dividing `s`. Among equal ratios the reference prefers the larger `sig(u)`,
   then the earlier element. When no element of the basis at the start of
   the round whose leading monomial divides `lm(a·g)` has strictly smaller
   ratio than `g`, `a·g` admits no regular top reduction by that basis, and
   `s` may be consumed without a row. This does not make the basis a
   signature Gröbner basis below `s`: a pair installed later can yield an
   element of smaller signature that regularly top-reduces `a·g`. A rule that
   keeps the row more often, for example when a new element of the round
   regularly top-reduces `a·g`, is an optimization.

   The argument for this rule is the cover criterion of Gao–Volny–Wang. Let
   `G` be a finite set of labelled polynomials, each with its exact
   signature, containing the indexed generators `(eᵢ, fᵢ)`. For a regular
   pair of `G` of signature `T`, let `L` be the LCM of the two leading
   monomials, so its J-pair is the multiple of the larger-ratio element with
   leading monomial `L`. The pair is covered by `G` when some `(v, h)` in `G`
   with `sig(v)` dividing `T` has `lm((T/sig(v))·h) < L`. If every regular
   pair of `G` is covered or has a signature divisible by the signature of a
   genuine syzygy, `G` is a signature Gröbner basis.

   Apply this to a run whose labelled phase ends because no pending
   signature remains, with every round's elements and pairs installed. A
   constant found earlier gives the basis `[1]` by ideal membership, and a
   handover leaves the result to plain F4. Fix a regular pair `(x, y)` of the
   final basis, with `x` of larger ratio and signature `T`. If installation
   records its signature as a syzygy signature or finds one dividing it, the
   syzygy alternative holds. Otherwise `T` became pending after both `x` and
   `y` were installed, so both are in the basis at the start of the round of
   the last selection of `T`. The rewriter `g` of that selection has ratio at
   least that of `x`, so `lm(a·g) ≤ L`. At that selection:
   - a syzygy discard or a zero reduction makes `T` divisible by a syzygy
     signature;
   - a new element `h` of signature `T`, from the selected row, covers the
     pair when `lm(h) < L`. When `lm(h) = L`, `h` and `y` form a regular pair
     of signature `T`. Its installation either finds a syzygy signature
     dividing `T`, and the syzygy alternative holds, or makes `T` pending
     again, so this is not the last selection;
   - a signature consumed by this rule, with or without a row in the matrix,
     has `lm(a·g) < L`. Equality would give `g` the ratio of `x`,
     and then `y`, of strictly smaller ratio and with `lm(y)` dividing `L`,
     would regularly top-reduce `a·g`. So `g` covers the pair.

   The argument assumes exact labels: the selected row, which comes first
   among rows of its signature, is reduced only by pivots of strictly
   smaller signature. It needs every regular pair formed and either kept
   pending until it is selected or discarded by a syzygy signature. It does
   not need signatures selected in increasing order, or each selected only
   once. It is a conditional argument, not a proof. It says nothing about
   termination and does not guarantee that certification accepts the
   candidate.
4. Symbolic preprocessing adds, for each support monomial, at most one reducer
   row: a multiple of a basis element of least ratio whose leading monomial
   divides it, with a documented tie-break. A reducer row whose signature is
   not below the largest signature of the rows selected in step 3, computed
   before preprocessing, is not added. Every reducer row carries its own
   signature. Among rows of equal signature, a row selected in step 3 takes
   precedence over reducer rows, and otherwise the first reducer row in the
   documented order enters the matrix. Document why a column whose reducer is
   dropped this way retains the reductions the round requires.
5. Sort the matrix rows by increasing signature and reduce them in that order.
   Each row is reduced, in leading and tail terms, only by pivots of rows with
   strictly smaller signature. A row reducing to zero adds its signature to
   the syzygy signatures. Every other row becomes a pivot. It also becomes a
   new labelled basis element, unless it is a reducer row whose leading column
   was free before reduction.
6. Install the pairs and syzygy signatures of the new elements before testing
   for completion. The labelled phase ends when no pending signature remains
   or a constant appears. Then remove redundant elements, interreduce, make
   monic and sort as in step 6 of plain F4, and return the result as a
   candidate. Only certification establishes that a completed result is the
   reduced basis.

State each criterion with its exact condition beside its implementation.
Buchberger's chain criterion and Gebauer–Möller retirement are not part of
this route unless the implementation documents why the remaining signatures
still cover the omitted pairs. A wrong deletion can make certification reject
the candidate; it never makes a completed result wrong.

Signature elimination keeps the row-space contract of the elimination
interface for the rows actually placed in the matrix, and adds an order
contract: rows are processed in the supplied signature order and each pivot
application requires a strictly smaller pivot signature than its row.
Known-pivot, grouped, delayed-reduction and multithreaded kernels may serve
the route only when they preserve that contract.

A handover policy may stop the signature route and run plain F4 from the
indexed generators when measured work shows that signatures do not pay off,
for example a low proportion of zero reductions among new rows, most new
leading monomials divisible by older ones, or sharp growth of matrix work. It
may also hand over before the first round on documented features of the
indexed generators. The policy also hands over when the labelled phase reaches
a fixed number of committed rounds with signatures still pending. The cap is a
constant, independent of the input and of every allowance, set far above the
labelled rounds of every corpus and held-out run, with the measured maximum
documented beside it, so it changes no corpus result or cost. It bounds the
labelled phase, so a termination proof for the handover route reduces to one
for plain F4 restarted from the indexed generators.
The signature run that never hands over fails with the route error at the same
cap, as on an unsupported context: the cap is not an allowance, and resumption
cannot pass it.
The route and handover policy are explicit computation options, fixed when
the computation starts; any default is a documented rule on the order and
field. The default route is signature-based F4 with handover (`.auto`) on
supported contexts and plain F4 on the others. Part (1) of
`computeWith_refines` (output correctness) covers every route, including
`.auto`; part (2) (settling under large allowances) covers only
`route := .f4`. The policy is deterministic and its thresholds are documented. A
signature run that never hands over is available for testing. The chosen
route, any handover round and its reason, and the counts of signatures,
syzygies, rewritten and singular signatures and zero reductions are part of
the result statistics.

The deterministic reference behaviour is a pure function of the validated
input, field, order, signature order, selection degree, tie-breaks, batch
limits and handover policy. Native, portable and multithreaded kernels produce
the same rows, labels, syzygies, handover decisions and counters. Random
combinations do not carry signatures. A probabilistic route may use them only
to test whether a run of consecutive rows reduces to zero, against a fixed
set of pivots admissible for every tested row. A zero random combination does
not show that each row is zero. Syzygy signatures inferred this way remain
probabilistic producer state, and the result follows the seeded retry and
verification contract of
[probabilistic computation](#probabilistic-computation-and-traces).

A trace learned by a signature run records the supports, leading monomials
and order of the indexed generators, the signature order, the selected
signatures, symbolic rows and pivots. Replay recomputes the indexed generators
over the replay field, compares their order, supports and leading monomials,
and validates the recorded pivots with the new coefficients under the
[trace rules](#probabilistic-computation-and-traces); changed coefficients can
change the echelon generators and their indices. A signature
run may also supply plain F4 with pair hints that record their originating
pairs. Hints change only plain F4 scheduling, never its fair pair coverage,
and a plain trace is learned from the pivots of the actual plain run.
Equality of final bases on the learning input does not validate the
intermediate pivots of a replay. Replay follows the recorded schedule,
including the handover decision: a handover test that reads coefficient-dependent
measurements, such as multiply-add counts, is not retested, so a fresh run over
the replay coefficients may hand over at another round. A trace whose run
handed over may record only the plain run from the indexed generators and
replay as a plain trace. Certification decides the replayed candidate in every
case.

Budgets and resumption follow the plain route. Each round is an atomic
checkpoint holding the indexed generators, labelled basis, syzygy and pending
signatures, route, signature order, tie-breaks, batch and handover policy,
and whether the computation is in its signature or plain phase. Exhaustion
restores the algebraic state of the last checkpoint, preserving every pending
signature, while charged work and the advanced random state persist.
Resumption with a different route, signature order or handover policy is
invalid. A handover charges the abandoned signature work, and plain F4
continues within the remaining allowance.

The route produces an unchecked candidate with the same contract as plain F4.
Signatures are untrusted producer data. `basisWith` may use the signature
route to produce its candidate, but the acceptance decision of `certifyWith`,
`basisWith` and `checkBasis` neither reads nor requires signatures. A
certificate for a signature candidate establishes the same four obligations
against the original generators, through the derivations of the echelon
generators from them. Whether a rejected candidate is reported or followed by
plain F4 is an explicit policy option. A plain continuation is charged after
the production and certification work already spent, and its candidate is
certified within the remaining allowance. A rejected candidate is never
repaired by trusting signatures. Consequently `checkBasis_sound` and
`basisWith_sound` cover every completed result of this route, and no separate
signature soundness theorem is required. `f4_spec` remains the termination and
correctness theorem of plain deterministic F4. Documentation must not claim
that the signature route terminates, or that its candidates always pass
certification, without proofs of the signature Gröbner-basis criterion and of
termination for the chosen rewrite rule.

Conformance includes signature runs with handover disabled that produce new
basis elements, compared with plain F4 on the whole canonical basis, and a
forced handover with exhaustion and resumption on both sides of the handover
round, checking the basis and counters, and the round cap reached on both
signature routes.

## Specialized linear algebra and arithmetic

The elimination interface consumes rows with a fixed, ordered monomial
column map. Its deterministic contract is equality of input and output row
spaces and echelon form relative to that column order. Row operations may
permute rows. Column permutations must be tracked and restored before
interpreting leading terms. Rank alone is insufficient for extracting new
polynomials. Preserve enough row provenance for certification without
materializing a dense transformation matrix on every production call.

Exploit the known reducer pivots and the partially triangular block
structure of F4 matrices. Support sparse reducer rows, dense accumulators,
compact pivot tables and blocked dense operations. Choose sparse-to-dense
conversion and block sizes from measurements. A generic dense RREF call on
the entire matrix is not the intended implementation. Reuse workspaces and
avoid clearing untouched portions of a dense accumulator unnecessarily.

Specialize residue storage by modulus width. Keep coefficients in a
consistent Montgomery or Barrett representation across a round. Hoist
modulus parameters and inverse computations out of coefficient loops.
Delayed reduction must carry explicit bounds on the accumulator, the number
of products between reductions and the normalization range. Test these
bounds at width and batch boundaries. Include wide multiplication and
carry operations when the modulus needs them. A small-prime kernel must not
silently run outside its supported range.

SIMD implementations may use integer or exact floating-point arithmetic.
Floating-point kernels must specify why conversion, multiplication,
accumulation and reduction are exact for their admitted ranges. Record FMA
and rounding assumptions. Disable transformations that invalidate the proof,
including unsafe reassociation. A modular answer obtained by approximate
real arithmetic without a verified correction is not an exact kernel.

Provide multithreaded elimination with owned workspaces and bounded task
granularity. Synchronize pivot publication and preserve the algebraic result
despite scheduling differences. Single-thread performance remains a separate
requirement. GPU support is an optional route to the overall performance
goal, justified by full-call measurements including transfer and setup costs.
It must not become a dependency of the portable library.

## Probabilistic computation and traces

Provide deterministic elimination as a complete reference and production
fallback. Accelerated candidate computation may reduce random combinations
of row blocks to exploit low rank and avoid repeated reductions to zero.
Use explicit reproducible pseudorandom state, advance it across retries,
and record parameters and seeds. Correctness of a certified result is
independent of any probability estimate or assumption about the generator.

For probabilistic row selection, output rows remain in the input row space
but need not span it. Expose that weaker contract honestly. Certify that no
necessary relation was omitted, or verify the resulting basis independently.
On rejection, retry with advanced state, enlarge sampling, or use
deterministic elimination within the remaining allowance. `basisWith` must
never return a probabilistic candidate as certified success. A Las Vegas
route requires exact final verification. A Monte Carlo route remains only
in the explicitly unchecked candidate API.

The error-bound and Las Vegas constructions in Demin's paper in the
references are implementation references. State the actual sampling model
before applying a probability bound. Do not infer rank preservation from one
zero random combination or import a guarantee for uniform samples into an
unrelated pseudorandom distribution.

Support learning and applying F4 traces for repeated systems with compatible
support, including later multi-modular consumers. A trace records selected
pairs, symbolic rows, monomial maps and usable pivot information. Check
field/order/support compatibility and every algebraic condition whose failure
would invalidate reuse. Unlucky pivots, changed cancellations and new support
require rejection or renewed symbolic work. A trace from a successful run is
neither a Gröbner certificate nor a proof for another input.

## Certificates, checking and headline theorems

Let `F` be the original generators and `G` the proposed reduced basis,
interpreted in `K[x₁, …, xₙ]` in the chosen global monomial order. A complete
basis certificate establishes all of the following:

1. Every `g ∈ G` is a polynomial combination of `F`.
2. Every `f ∈ F` is a polynomial combination of `G`.
3. Every S-polynomial of two distinct nonzero members of `G` reduces to zero
   by `G`, using the LCM and leading coefficients in the chosen order.
4. `G` satisfies the reduced, monic, sorted output conventions above.

The two containment directions are essential. S-pair checks alone accept a
basis of the wrong ideal. Containment alone does not establish that division
decides membership. Checking solutions at some or all finite-field points
does not establish equality of formal polynomial ideals.

Represent polynomial identities by cofactors or a shared acyclic derivation
of add, scale and monomial-multiply operations. Validate node order, every
index and every referenced polynomial. S-pair witnesses may be leading-term
division traces: each step checks the nonzero divisor, leading monomial
divisibility, coefficient quotient and exact subtraction, terminating at
zero. An S-pair entry may also name only the pair and a step bound and leave
the division to the checker, which divides the S-polynomial by the basis with
a fixed divisor rule and checks the quotients it obtains as an explicit
quotient row. An alternative standard representation must enforce the monomial
bounds required by Buchberger's criterion. An arbitrary ideal-membership
identity for an S-polynomial is insufficient, since such an identity always
exists even for a non-Gröbner generating set.

The initial independent checker may inspect every final S-pair. Compressed
pair-criterion certificates and shared zero-reduction traces may avoid that
cost only with their own soundness proofs. Do not claim that candidate
production time includes complete verification when it does not. Derivation
recording, backward slicing and a separate certificate pass should avoid
carrying expanded cofactors through every arithmetic operation. Certificate
size and proof replay are performance requirements in their own right.

`checkBasis` is a pure Boolean function of explicit literal data. Its kernel
path uses ordinary field encodings, exponent lists and polynomial term lists
with transparent arithmetic. It must not call a native-only provider or
rerun F4. Native acceleration of its compiled execution does not replace
kernel reduction when constructing a proof. Use a proved `@[csimp]` equality
when runtime and kernel implementations differ, except for the explicitly
approved native primitives below. Preserve a kernel-reducible specification
body for every such primitive used by replay.

The correspondence with Mathlib includes the order, not just the polynomial
ring. Construct `toMonomialOrder : MonomialOrder (Fin n)` from each
`Hex.IsMonomialOrder cmp`, using `HexMvPolyTheory.monoEquiv` on exponent
vectors. Prove that `cmp a b = .lt` exactly when
`toMonomialOrder.toSyn (monoEquiv a) < toMonomialOrder.toSyn (monoEquiv b)`.
Prove agreement of leading monomials, leading coefficients, divisibility,
LCMs and S-polynomials under the polynomial conversion. The existing ring
equivalence alone does not establish these order-dependent statements.

Supply `IsGroebnerBasis` for the converted polynomial family and order: every
nonzero polynomial in the generated ideal has leading monomial divisible by
the leading monomial of some nonzero family member. Prove its equivalence
with Buchberger's S-pair criterion and prove reduced-basis uniqueness. Reuse
Mathlib's monomial-order division results where applicable. Obtain the
ascending-chain condition for monomial ideals from Dickson's lemma, using
the `Finsupp` partial-well-order results. These are explicit obligations of
`HexGroebnerTheory`, not consequences of the ring equivalence.

`HexGroebnerTheory` supplies the following named theorem contracts, with all
field, order and representation hypotheses explicit:

- `checkBasis_sound`: acceptance implies that `G` is the reduced Gröbner
  basis of the ideal generated by `F` in `MvPolynomial (Fin n) K`.
- `basisWith_sound`: every successful checked computation satisfies that
  same postcondition, with no producer-provenance hypothesis.
- `f4_spec`: the reference plain F4 over `MvPolynomial σ K`, for a Mathlib
  `MonomialOrder σ` with finite `σ`, terminates and returns the reduced
  Gröbner basis of the ideal generated by its input.
- `computeWith_refines`: every successful executable result, on every route,
  denotes the reference F4 output for the same field, order and generators,
  and with sufficiently large limits on the plain F4 route
  (`limits.route = .f4`) the executable ends in success or a hard
  representation cap only. Its output clause follows from executable
  soundness and `f4_eq`; see
  [§Reference F4 and executable refinement](#reference-f4-and-executable-refinement).
- `normalForm_spec`: division by an accepted basis gives the unique
  irreducible representative modulo the input ideal.
- `checkMember_sound`: accepted cofactors prove ideal membership without
  requiring a complete basis.
- `checkNonmember_sound`: an accepted complete basis, exact reconstruction
  `h = Σ qᵢ gᵢ + r`, irreducibility of `r` and `r ≠ 0` prove nonmembership.

Prove or reuse the Buchberger criterion, reduced-basis uniqueness and the
monomial-ideal termination results in the theory library. Consult the pinned
Mathlib and upstream work before developing missing results. Transport through
the existing `HexMvPolyTheory` equivalence instead of introducing another
meaning for the same polynomials. Checkers reject malformed certificates and
never accept based only on a native success bit. No new axiom or
`native_decide` is allowed.

For end-to-end proof production, apply the soundness theorem to an explicit
certificate and a kernel-checked proof that its Boolean check is true.
Provide resource bounds before constructing large proof terms. If replay
exceeds its budget, report proof-production exhaustion while retaining any
separately identified native result. Native checking alone is not a Lean
kernel proof. Kernel examples and replay benchmarks must import only the
modules required by their actual result.

### Reference F4 and executable refinement

F4 correctness is specified at two levels: a mathematical reference F4 in
`HexGroebnerTheory`, and the executable `computeWith`, whose successful results
equal its output on every route.

The executable cannot satisfy an unconditional termination contract. Its
packed representation has hard caps that are not `Limits` fields and that no
allowance raises: each exponent is at most `2^32 − 1`, total degree is below
`2^64`, the monomial table holds at most `2^32 − 1` monomials, and every
allocation is below `USize.size`. These caps are reachable by inputs whose
reduced basis exceeds them. Over `𝔽₇` in lex order with `x > y`, the
generators `x − y^(2^31)` and `x²` have reduced basis
`{x − y^(2^31), y^(2^32)}`. Symbolic preprocessing needs the product
`y^(2^31) · (x − y^(2^31))`, so `computeWith` with any limits large enough to
reach it returns `.representation .exponent`, and resumption with larger
limits returns it again. A theorem that `computeWith` succeeds with the reduced
basis is therefore false, so `f4_spec` is about the reference F4. The
executable statement is `computeWith_refines`.

**(b) Reference F4.** It lives only in `HexGroebnerTheory`, over
`MvPolynomial σ K` for an arbitrary field `K` and a Mathlib
`MonomialOrder σ` with `[Finite σ]`. Exponents are unbounded and there are no
budgets, packing or native operations. It is a deterministic function of the
order and an input list `F`, with the F4 steps of
[§F4 algorithm and invariants](#f4-algorithm-and-invariants). It discards zero
inputs and creates the initial pairs. Each round selects pending pairs and
forms the two multiplied rows of each selected S-polynomial. Symbolic
preprocessing closes their supports under basis reducers in decreasing monomial
order. Gaussian elimination turns the rows into nonzero rows with pairwise
distinct leading monomials and the same `K`-span (row-echelon form up to row
order). The new
polynomials are the echelon rows whose leading monomials are not leading
monomials of preprocessed rows. Pairs for new polynomials are installed
subject to Buchberger's product and chain criteria. When no pairs remain,
redundant generators are removed and the rest are interreduced to the monic
reduced basis. Degree and sugar scheduling are not part of the reference. The
selection rule is fixed and processes every outstanding pair.

```lean
theorem f4_spec {σ K : Type*} [Field K] (m : MonomialOrder σ) [Finite σ]
    (F : List (MvPolynomial σ K)) :
    IsGroebnerBasis m {g | g ∈ f4 m F} (Ideal.span {f | f ∈ F}) ∧
      IsReduced m {g | g ∈ f4 m F}
```

Termination is a theorem, not fuel: the one-round relation is well-founded.
A round with a new polynomial strictly enlarges the leading monomial ideal
(Dickson's lemma). A round without one empties the pair queue. Correctness is
pair coverage: every pair is reduced by a round, discarded by the product
criterion, or discarded by the chain criterion through a middle basis member
under a well-founded measure. `reduced_unique` then identifies the output with
every reduced Gröbner basis of `Ideal.span F`.

**(a) Executable refinement.** Let the generators be valid for `context`, let
`m` be `toMonomialOrder` for the context order, and denote raw polynomials in
`MvPolynomial (Fin n) (ZMod p)` through the existing interpretation.

Part 1 holds on every route, including the default `.auto`. Part 2 assumes
`limits.route = .f4`: settling on the default `.auto` route is not yet
proved, and `route := .f4` selects the route on which both parts hold.

1. If `computeWith context limits generators randomState` returns
   `.candidate c _`, then the denotations of `c.polynomials` form the set
   `{g | g ∈ f4 m F}`, where `F` lists the denoted generators. The array is in
   strictly decreasing leading-monomial order, so its list of denotations is
   determined by that set.
2. For each `context`, `generators` and `randomState` there are allowances
   `L₀` such that for every `limits` whose `Nat` allowances, including
   `batchSize`, dominate those of `L₀` componentwise, with any `scheduling`,
   Boolean flags and `batchProbe`, the result is `.candidate` or `.representation` with a
   hard-cap `MonomialError` (not `.work`, `.monomials` or `.packedBytes`). It
   is never `.exhausted`, `.internal` or `.invalid`.

The executable does not run the reference rounds. Degree and sugar batches
select fewer pairs per round, the inputs are echelonized before pairs are
installed, and Gebauer–Möller retirement removes installed pairs, so the
intermediate bases differ. Part (1) is proved at the level of outputs: the
denoted candidate is a reduced Gröbner basis of `Ideal.span F`, by
`repBelow_of_mem` for each executable matrix, `groebner_of_cover` for the
executable pair queue, and minimization and full tail reduction at
finalization; `f4_eq` then gives the set equality. Part (2) applies the
leading-monomial growth argument (`extends_wf`) to the executable rounds and
bounds every allowance by quantities of that executable run. It does not
exclude `.representation` for inputs whose reduced basis fits the caps, since
intermediate products can exceed them.

## Approved native operations and compiler evolution

Useful `@[extern]` implementations are explicitly allowed for this library.
The authorization covers the operation families below, including their
batched, blocked and parallel variants. It is not restricted to scalar
arithmetic, and does not require waiting for a compiler improvement.
This is the explicit family-level authorization recognized by
[the project proof policy](../SPEC.md#project-wide-proof-policy).
Bindings within these families need no separate SPEC amendment or approval.
Document each binding's precise contract alongside its implementation.

| Operation family | Native contract | Portable behavior |
| --- | --- | --- |
| Packed buffers | Allocate, reserve, read, write, copy and fill typed contiguous scalar storage. Preserve logical elements and ownership. Validate lengths and offsets. | Lean definitions over the logical sequence, with byte-backed or other portable compiled storage. |
| Monomial operations | Packed comparison, equality, divisibility, product, quotient, LCM, hashing and batched table insertion. Respect exponent bounds and exact collision handling. | The same exponent-vector and table operations in Lean. |
| Finite-field arithmetic | Wide products, carry operations, exact SIMD multiply-add, normalization, delayed reduction, inversion and extension-field operations. Respect the admitted field and range. | Lawful Lean field operations and bounded accumulators. |
| Matrix operations | Sparse scatter, scaled row addition, dense block update, pivot search, triangular solve and exact block or matrix elimination. Preserve the declared row-space and column-order contracts. | Deterministic sparse/dense elimination in Lean. |
| Probabilistic matrix operations | Form combinations and propose pivots or reduced rows. Return data satisfying only the stated candidate contract until checked. | Lean computation of the same proposals, followed by the same exact verification. |
| Allocation and scheduling | Aligned arenas, workspace reuse, prefetch hints, CPU feature dispatch and parallel bulk execution. Preserve observable mathematical results. | Ordinary allocation, no-op hints, scalar kernels and serial execution. |

Each binding must document its exact argument and result representation,
range preconditions, aliasing rules, platform assumptions and fallback. Pure
operations have actual kernel-reducible Lean bodies. Resource-owning IO/ST
buffers require a logical sequence interpretation and checked lifetime rules.
A C implementation's agreement with its Lean body is an audited native
implementation obligation, not established merely by proving a theorem about
the Lean body. Include native-versus-portable conformance tests. A bound
whose native violation could corrupt memory must be enforced before the call.

An explicitly seeded probabilistic algorithm can be a pure function with a
Lean body. Its native implementation must agree with that logical function,
including the returned data and advanced random state. Producing a different
echelon matrix with the same row space is not by itself agreement with a pure
Lean function's result. Use an explicit IO operation or an untrusted candidate
provider when implementation-dependent choices require that distinction.

An optional external provider that proposes candidates without implementing
a specified Lean function follows the project's untrusted-dispatch rule:
its hook is `opaque`, returns data only, and is absent from the kernel replay
path and all proof assumptions. Validate its ABI and returned shapes. Its
output reaches a completed result only through `checkBasis` and
`checkBasis_sound` (or the membership checker and soundness theorem for that
result kind). Absence or rejection uses the native Lean algorithm within the
remaining budget. Never assert equality with a pure fallback merely because
both outputs are candidates. Seeded pure kernels are not automatically
optional-provider hooks.

Bulk mutation acquires unique ownership once and borrows immutable inputs.
Overlapping views require explicitly supported semantics or rejection. Do not
invoke undefined C aliasing, alignment or integer-overflow behavior. Dispatch
by actual CPU features and retain a scalar route on unsupported machines.
GPU absence, unavailable SIMD and unavailable huge pages are ordinary
capability choices, not invalid mathematical input.

Keep F4 selection, symbolic preprocessing policy and basis management in Lean.
All shipped native sources and required build inputs must be available under
the project's compatible open-source licensing. Calling a proprietary F4
engine, or merely wrapping another complete F4 executable, does not meet the
implementation objective. Native row or matrix kernels are allowed. No extern
may manufacture a proof or merely trampoline into its Lean fallback.

Follow [the FFI conventions](../../PLAN/Conventions.md#ffi) for native carrier
modules, `moreLinkObjs`, exported symbols and Windows linkage. A native
carrier owns declarations binding the symbols and must not create a cyclic
import into its consuming library. Enable `precompileModules` only for the
executable library or carrier that needs these externs loaded during
elaboration. Never enable it on the Mathlib theory companion.

Packed scalar arrays, efficient borrowed slices and unique mutation, bulk
SIMD access, wide arithmetic intrinsics, and generated-loop optimization are
the compiler/runtime requirements to pursue. Keep their use behind stable
library operations so each can replace a local native implementation without
changing the algebraic API or certificates. Record upstream requests and
reproducible generated-code or allocation examples in the implementation
issue. On compiler upgrades, compare before and after on unchanged inputs,
remove native workarounds when the replacement is measured to be competitive,
and retain native kernels where they remain useful. Upstream delivery is
not assumed to make all remaining performance differences disappear.

## Conformance and adversarial cases

Use [the shared conformance framework](../testing.md). Add
`conformance/HexGroebner/{Conformance,EmitFixtures}.lean`, committed fixtures
under `conformance-fixtures/HexGroebner/`, and independent oracle code under
`scripts/oracle/`. Extend the existing oracle runner and existing CI job.

The `core` profile has oracle `none` and mode `always`. Singular is the
independent basis oracle. Use the shared CI job's Singular dependency.
Use mode `if_available` for the CI oracle profile, recording a skip if it is
absent, and mode `required` for manual oracle validation. Declare these modes
and covered operations in the conformance module docstring. No Sage or Julia
installation is required by this library's CI checks.

Use Singular to compute canonical reduced bases over prime and explicitly
presented extension fields. Additional msolve and Groebner.jl correctness
comparisons run manually alongside their comparator sweeps, with their
requirements checked explicitly. Transport coefficients through an explicit
presentation isomorphism for extension-field comparisons. Oracle comparison
includes the whole canonical basis, division identities and normal forms,
not just dimension, leading degrees or sampled zeros. Add small exhaustive
finite-field cases without confusing equality of functions with equality
of polynomials.

Required families include homogeneous and inhomogeneous systems, positive
dimension, elimination blocks, sparse and dense inputs, empty and unit ideals,
zero variables, duplicate and zero generators, nonmonic inputs, and changes
of term order. Cover `p = 2`, small odd primes, 16-bit boundaries and primes
near `2^31`, plus odd- and even-characteristic extension fields.

Adversarial checks must corrupt each certificate obligation independently:
wrong input ideal, missing S-pair, unbounded S-pair representation, nonreduced
output, false membership, false nonmembership, cyclic derivation, bad index,
incompatible field/order and stale trace. Include the generating set
`[x² - y, x*y - 1]` in degree reverse lexicographic order with `x > y`:
the S-polynomial of these two generators is an input-ideal combination, but that fact alone
does not make the two generators a Gröbner basis.

Force hash collisions, table growth, exponent widening, maximal accumulation
lengths, sparse/dense crossover, random rank loss, retries, cancellation and
every exhaustion category. Compare native and portable kernels, deterministic
and checked probabilistic results, and single- and multithreaded results.
Kernel tests use downstream modules with literal certificates and ordinary
`decide`. Exercise prime-field and extension-field soundness theorems and
audit their axiom dependencies.

## Performance evidence and acceptance

Follow [benchmarking](../benchmarking.md). Use lean-bench for Hex scaling and
fixed inputs, with Mathlib-free drivers under `bench/HexGroebner/`. Use manual
cross-system sweeps for external comparisons. CI runs bounded correctness
verification, not timing-sensitive scientific campaigns.

Measure the following independently where the result informs a decision:

- Monomial insertion, multiplied-support construction, divisibility lookup
  and symbolic preprocessing, including allocation and rehashing costs.
- Sparse/dense row updates, delayed reduction and blocked elimination,
  varying matrix shape, density, rank defect and modulus width.
- Full F4 candidate production through the canonically interreduced basis.
- Certificate production, independent native checking and kernel proof
  checking. Report their costs separately and in complete checked calls.
- Repeated compatible systems with trace reuse, extension-field arithmetic,
  and parallel scaling at explicitly fixed thread counts.

Do not claim a polynomial time law in the number of variables for general
F4. State kernel operation-count models in dimensions, nonzeros and rank,
and use fixed full-system problems for comparisons whose matrix sequence
cannot be predicted independently of the computation.

The corpus includes cyclic, Katsura, eco, noon, Reimer and MinRank families,
random dense quadratic systems, sparse structured systems, and elimination
and positive-dimensional examples. Include the hard public GamBa examples
when feasible, including cyclic-9/10, Katsura-14/15 and eco-14/15. Compare
small primes such as 32003 and large primes such as `2^31 - 1` separately.
Specify input files, seeds, variable order, monomial order, basis reduction
conventions and source hashes. Fix the balanced corpus and measurement
protocol before tuning against it. Keep additional held-out inputs to detect
overfitting.

The minimum external comparator set is msolve, Groebner.jl, Giac and Singular
for their supported routes, supplemented by any faster fully open-source F4
or signature-based implementation. GamBa, Magma and FGb are performance targets wherever usable.
Verify licensing and source availability for the exact compared version.
A partially published implementation remains a speed comparator even when
it cannot qualify as fully open source. Published author timings motivate
tests but are not substitute measurements on the same host.

Compare msolve with its signature dispatch left at its default for the
matched basis-output task. Its plain F4 forced by `--signature-f4 0` is a
secondary comparison, reported separately and never substituted for the
default. Leadership against msolve means leadership against the default
configuration, whichever Hex route produced the result. Record the msolve
version and, where it reports them, whether each run started signature F4,
handed over or used plain F4 directly.

Use matched coefficient fields, outputs, thread counts, instruction-set
availability and comparable deterministic or probabilistic guarantees.
Report candidate-only Monte Carlo comparisons explicitly alongside checked
results. Never compare a competitor's entire solving pipeline with Hex's
grevlex basis production alone. Include conversion, parsing and setup costs
consistently, or state and measure the separately excluded costs. Compare
optimized builds of supported versions and retain the invocation and flags.

The fastest-open-source milestone requires no reduction in solved-instance
coverage under matched resource limits and a family-balanced geometric mean
of paired runtime ratios strictly below one against each fully open-source
comparator on the fixed suite. For each comparator, compute the geometric
mean of Hex/comparator time ratios on jointly solved inputs within each
family, then the geometric mean of those family values with equal family
weights. This is the primary speed criterion. Report per-family and
per-instance results, total elapsed time and solved-count and cactus
summaries as secondary evidence, including all failures. A geometric mean
that hides timeouts is not success. Report substantial losses and peak
memory separately.
No finite corpus establishes universal dominance. State the precise domain
and hardware for every leadership claim.

The overall-fastest goal applies the same discipline to GamBa, Magma, FGb
and future competitors. Single-thread leadership and equal-thread parallel
leadership are separate claims. Beating a single-thread competitor with
more threads is useful but does not establish single-thread leadership.
Performance targets move with competitors and compiler releases. Keep the
implementation issue open until correctness, finite-field scope and the
fastest-open-source milestone are demonstrated. Record remaining gaps when
useful intermediate PRs land, including the gap to the overall-fastest goal.
Subsequent regressions or a faster comparator require renewed work rather
than weaker comparisons. Report paired variability and do not claim leadership
from inconclusive differences.

Collect on the shared host with automatically selected CPU affinity when
supported. Adjacent comparisons alternate AB/BA. Retain every completed
sample, host activity and all seeds. Allow at most one unchanged repeat
after an inconclusive run. Do not use best-of-three selection, quiet-core
preflights or contamination-based sample removal. Commit comparator-sweep
records under `reports/bench-results/`, with content fingerprints and
measurement manifests following
[figure freshness](../benchmarking.md#figure-freshness). Published figures
must identify the records and source fingerprints used to generate them.
Declare any mechanically enforced figure family under that shared policy.
Written reports under `reports/` are optional. Retain source, toolchain,
compiler and ISA identity, elapsed time, peak memory, round/pair/matrix
counts, reduction work and certificate sizes. Attribute unexpected gaps before choosing between
algorithm changes, representation changes and compiler/runtime requests.

## Documentation and completion

Document the field and order contracts, unchecked versus checked results,
budgets, native assumptions, portability and reproducibility. Include a
prime-field example computing a basis and checking membership and
nonmembership, an explicit finite-extension example, and an elimination
example. Show a case where omitting a final S-pair would give a wrong answer.
Theory examples begin with Mathlib polynomial and ideal statements and keep
the conversion to Hex data inside the proof.

Implement incrementally with actual F4 operations and intended complexity.
Follow the project phase checks. Useful intermediate functionality may ship
with explicit measured limitations.
Correctness completion requires the headline theorems and the conformance
suite. Performance completion additionally requires the evidence above.
Neither a placeholder Buchberger loop nor permanently delegating the whole
computation to another CAS meets this SPEC.

## References

- Faugère, [A new efficient algorithm for computing Gröbner bases
  (F4)](https://doi.org/10.1016/S0022-4049(99)00005-5), 1999.
- Faugère, [A new efficient algorithm for computing Gröbner bases without
  reduction to zero (F5)](https://doi.org/10.1145/780506.780516), 2002.
- Eder and Faugère, [A survey on signature-based algorithms for computing
  Gröbner bases](https://doi.org/10.1016/j.jsc.2016.07.031), 2017, for the
  signature framework, rewrite criteria and termination.
- Roune and Stillman, [Practical Gröbner basis computation](https://doi.org/10.1145/2442829.2442860),
  2012, and Arri and Perry, [The F5 criterion
  revised](https://doi.org/10.1016/j.jsc.2011.05.004), 2011.
- Eder, [An analysis of inhomogeneous signature-based Gröbner basis
  computations](https://doi.org/10.1016/j.jsc.2013.08.001), 2013, and Lairez,
  [Axioms for a theory of signature bases](https://doi.org/10.1016/j.jsc.2023.102275),
  2024.
- Faugère and Lachartre, [Parallel Gaussian Elimination for Gröbner bases
  computations in finite fields](https://hpac.imag.fr/gbla/data/bib/FaLa10.pdf),
  2010, and [GBLA](https://github.com/ederc/gbla) for specialized matrix
  representations and elimination.
- Berthomieu, Eder and Safey El Din, [msolve: A Library for Solving
  Polynomial Systems](https://arxiv.org/abs/2104.03572), and
  [msolve sources](https://github.com/algebraic-solving/msolve).
- Demin and Gowda, [Groebner.jl: A package for Gröbner bases computations
  in Julia](https://arxiv.org/abs/2304.06935), and
  [Groebner.jl sources](https://github.com/sumiya11/Groebner.jl).
- Demin, [Probably correct row echelon form in the F4
  algorithm](https://arxiv.org/abs/2609.14433), for probabilistic elimination,
  error bounds and a Las Vegas construction.
- [GamBa](https://github.com/gblanco92/gamba), including its public
  monomial, matrix and field implementation and benchmark inputs.
- [Magma's Gröbner-basis implementation](https://magma.maths.usyd.edu.au/magma/info/topic_gb)
  and [dense F4 and Boolean options](https://docs.magma-maths.org/CommutativeAlgebra/GrobnerBases/groebner.html).
- [Lean boxing](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Boxing/),
  [reference counting](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/)
  and [FFI](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/).
