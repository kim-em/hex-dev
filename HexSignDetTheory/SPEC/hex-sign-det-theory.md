# hex-sign-det-theory

Exact sign-table semantics, literal replay soundness and Thom root identity
and ordering for [hex-sign-det](../../HexSignDet/SPEC/hex-sign-det.md).

## Scope and dependencies

`HexSignDetTheory`, in namespace `Hex.SignDet`, proves correspondence of the
actual sign-table, replay and selected-root algorithms with mathematical roots.
It uses `HexSignDet`, `HexSturmTheory`, `HexPolyTheory`, `HexMatrixTheory`
and `HexRankTheory`, together with the Tau Ceti foundations specified below.
The finite support, linear algebra and root correspondence proofs live in
`HexSignDetTheory/` and are built by the normal `HexSignDetTheory` target.
The public umbrella exports the root/table producers, selected signs, Thom
ordering, coefficient conversion and prepared handles. Consumers may also
import individual correspondence modules. This layout does not introduce a
dependency on the real-closure tower implementation. The companion remains
unreleased; these development imports do not establish publication eligibility.

The owner Phase-4 attestation in
[#10861](https://github.com/kim-em/hex-dev/pull/10861) and the
[proof acceptance](../../reports/sign-det-proof-acceptance.md) establish complete
proofs and passing conformance. The companion's independent
[proof/API and manual acceptance](../../reports/sign-det-declaration-review/theory-acceptance.md)
completes Phases 6–7. The computational library's
[acceptance](../../reports/sign-det-declaration-review/core-acceptance.md) completes
its own Phases 6–7; publication eligibility is separate.

[hex-sturm-theory](../../HexSturmTheory/SPEC/hex-sturm-theory.md) supplies
query, domain and exact coefficient correspondence through the shared
hex-real-roots-theory primitive. Do not duplicate Sturm–Tarski here. The
matrix companions supply representation, rank and rational linear algebra;
their computational libraries remain Mathlib-free.

No computational library imports a companion or Tau Ceti. Existing
polynomial, rational-function, real-root and real-algebraic
libraries remain inputs with no reverse family dependency. Exact coefficient
carriers supply ordinary operations and total sign; field/order instances
belong to their canonical or semantic interpretations;
this companion does not import tower implementations. Tower field laws,
persisted splitting (`Split.model`, over a supplied suffix and frame), multiplicities, real-closure
existence and sector realization belong to hex-real-closure-theory.
CAD, coverings, tactic integration and nonstandard-analysis claims are
outside this library.

## Semantic parameters and representations

Root correspondence uses an arbitrary ordered real closed field `R`:

```text
[Field R] [DecidableEq R] [LinearOrder R]
[IsStrictOrderedRing R] [IsRealClosed R]
f : E → R
```

The stored coefficient type `E` supplies ordinary total operations and a
canonical zero; it need not have a ring or field instance. The interpretation
`f` reflects zero and preserves one, addition, subtraction, multiplication,
natural casts and the explicit executable sign. Producer success also uses
preservation of negation and inverse; comparison uses preservation of division.
These hypotheses are explicit arguments to the correspondence theorems.
`f` need not be injective. Semantic polynomial equations use zero differences;
integer matrix identities and literal context bindings retain actual equality.

Interpretation-law argument names distinguish natural casts (`hnat`), negation
(`hn`), positivity (`hpos`) and full sign agreement (`hsign`). Conversion laws
prefix the source and target names with `f` and `g`. Theorems retain their own
minimal hypotheses and positional order; named applications should use the
names in their source-derived statements.

A coefficient field `K` may be interpreted in `R` by an order-preserving field
homomorphism `ι : K →+* R`. Compose its coefficient interpretation with `ι` to
instantiate the interface above. Existence of such `R,ι` is a separate family
foundation. Neither `K` real closed nor `R=ℝ` is required. No Archimedean,
metric, ordinary connectedness or rational-separation hypothesis is allowed.
`Descriptor.root_map` and `Descriptor.root_comp` express preservation of
selected roots between ordered real closed ambient fields.

Canonical coefficient fields use HexPolyTheory's polynomial correspondence.
Canonical-zero representations use the
[execution contract](../../SPEC/real-closure-execution.md): interpret
`DensePoly E` coefficientwise in `R`, preserving degree, semantic equality and
sign. Prove correspondence for the actual shared Sturm/BKR algorithms, not a
parallel algorithm over the semantic field. Signs are integers in `{-1,0,1}`,
translated explicitly to `SignType.sign`.

The tower companion supplies selected-root interpretation and zero reflection
by induction on predecessor levels. A squarefree reducible `p` does not make
`K[X]/(p)` a field. No field instance on representatives is used. Real-constant
sign correctness follows from caller approximation laws and relative
transcendence; its separate progress proof justifies executable search.

Result replay binds coefficient interpretations, embeddings and exact inputs.
A tactic proves the coefficient identities and signs needed by each Tarski
replay using total kernel computation or supplied theorems for those facts.
A compiled comparison alone is not proof evidence; no certificate need trace
every arithmetic operation used by the producer. Nested query/sign proofs
are finite and acyclic, with lower-level facts established before use.
Changing a defining polynomial or coefficient context requires denotation-
preserving transport, including selected-root and user-oracle identities.

The interpretation preserves natural casts as well as arithmetic and the
explicit executable sign. Establish semantic polynomial identities via zero
reflection; do not infer semantic inequality from distinct representatives.
This does not weaken the integer matrix identity `M*c=t` or the requirement
that the reduced candidate support contain every realizable condition.
Transport proves both the selected root/sign-table meaning and the new
context binding, including when the raw query polynomial is unchanged.

## Domains, counts and literal data

Consume hex-sturm's `Domain(P;I)`: nonzero squarefree `P`, an open interval
`I=(a,b)` with `a<b`, endpoints in the embedded coefficient field or `±∞`,
and no root at either finite endpoint. Let `Z=Roots(P;I)` be its finite
set of distinct roots. Its membership predicate is evaluation zero and
strict endpoint inequalities; `#Z≤P.natDegree`. Root zero is included.

For an ordered list `Q` of length `s`, put `Sign={-1,0,1}` and define

```text
signs(Q,α)[i] = sgn(Qᵢ.eval α),
c(σ) = #{α ∈ Z | signs(Q,α)=σ} : Nat,       σ ∈ Signˢ.
Support(Q,Z,S) := ∀ α∈Z, signs(Q,α)∈S.
```

`S` is a finite set of candidate sign vectors, serialized as a distinct
ordered array. It may contain unrealized conditions. A complete sparse
`SignTable` retains exactly the positive counts, with distinct well-shaped
rows and total lookup zero on omitted conditions. Its semantic contract is
`∀ σ, T.count σ=c(σ)`, so every omitted condition is unrealizable,
`∑ T.count=#Z`, and there are at most `#Z` rows. Serialization order on
sign vectors is distinct from root order.

Duplicate, zero and constant query polynomials are valid indexed queries.
For `s=0` the only condition is the empty vector, whose count is `#Z`.
A nonzero constant head or root-free domain gives the empty sparse table.
Check domain guards before any empty/zero shortcut:
zero/nonsquarefree heads, equal/reversed intervals and root endpoints are
invalid even with no queries.

A table replay carries bound input literals, complete child tables, moment
exponents, query evidence, count vectors, selected row/column indices,
integer inverse witnesses and pruning evidence as specified by hex-sign-det.
Counts are natural numbers; rational solver output requires exact
integrality and nonnegativity before conversion. Check lengths, distinct
columns, exponent ranges and every index before arithmetic or allocation.

## Imported foundations and ownership

Follow the [family audit and ownership table](../../SPEC/future-work.md#proof-ownership-and-public-surface)
and the dependency pins in [the manifest](../../lake-manifest.json).
The companion consumes Tau Ceti foundations through the shared interpretation
interface; it must not import a concrete real-closure tower implementation.
The pinned Tau Ceti supplies the required Thom identity/order foundations.
The shared query semantics and finite BKR bridge are also proved; no named
admission exception remains. Producer completeness and certificate interfaces
still require proofs about their actual implementations.
The root-identity and order bridge consumes `Polynomial.thomEncoding_injOn`,
`Polynomial.exists_derivativeSign_ne` and `Polynomial.lt_iff_derivativeSign`
from `TauCeti.Algebra.Polynomial.Thom`. The polynomial Rolle premise is discharged
by `TauCeti.RealClosure.polynomialRolle_of_isRealClosed` from
`TauCeti.FieldTheory.RealClosure.AbstractRolle`, using the interpreted field's
real-closedness. These foundations apply without an Archimedean assumption.
Their absence from a dependency pin leaves the corresponding proofs unfinished;
it permits neither axioms nor a claim that executable availability supplies them.

For finite BKR counting, `Function.mulVec_occCount` and
`Function.eq_occCount` in `TauCeti.Data.Matrix.OccCount` supply the restricted
moment identity and count recovery. Candidate columns must be injective and
cover every observation independently of the supplied inverse. The companion
identifies observations with list positions, so repeated sign conditions
retain their multiplicities; it transports the actual ordered integer matrices
and supplied scaled integer inverse interpreted over the rationals without
changing indices or rounding counts.
The corresponding full-table and polynomial forms are
`TauCeti.Geometry.RealAlgebraic.SignDetermination.Moments`,
`TauCeti.Geometry.RealAlgebraic.SignDetermination.Polynomial` and
`TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots`. The restricted
observation identity and recovery suffice for the per-node companion bridge;
the polynomial moment contract also requires correspondence with evaluation
of the actual query products.

Ordered real-closure existence is a Tau Ceti input for the real-closure
companion. Real and rational-algebraic specializations must reuse their
existing proved interpretations and `IsRealClosed` instances; they do not
require those concrete representations as imports here.

Existing total polynomial arithmetic comes from hex-poly and its companion.
The shared query/replay implementation belongs to hex-real-roots and the
field frontend to hex-sturm; their companions establish query soundness.
This companion owns literal matrix interpretation, support induction,
descriptor completion and re-encoding correspondence. Writing this SPEC does
not assume those implementations or Tau Ceti proofs have landed.

### Actual-count moment identity

Import the following abstract identity for finite `Q` and `Z` as above.
For `e∈{0,1,2}ˢ`, define

```text
Fₑ = ∏ᵢ Qᵢ^eᵢ,
t[e] = ∑ α∈Z, sgn(Fₑ.eval α) : Int,
M[e,σ] = ∏ᵢ (σᵢ : Int)^eᵢ,       0^0=1.
t[e] = ∑ σ∈Signˢ, M[e,σ] * (c(σ) : Int).
```

In particular, for **any** selected rows and candidate set `S` with
`Support(Q,Z,S)`, the restricted actual-count vector satisfies `M*c=t`.
There is no restriction to invertible matrices in this identity. Include
empty lists/products, empty root sets, zero query values and common roots.
Actual counts are defined from `Z`, independently of the proposed solution.

### Recursive support-preserving BKR reduction

Consume the finite BKR foundation in the recursive reduction with these
explicit premises and conclusions:

- The empty-list support is `{()}` and singleton support is all three
  signs. Both cover every root's condition.
- Complete child supports for ordered sublists `Q₁,Q₂` on the **same**
  root set give support `S₁×S₂` for their concatenation.
- Given complete candidate support, actual moments, an injective square
  moment matrix and a solution `v` of `M*v=t`, the solution equals the
  restricted actual counts. Removing exactly its zero columns preserves
  support. All positive columns remain.
- Induction over the finite split tree yields exact counts and complete
  support at every retained node, not only at the root.

Producer completeness additionally uses invertibility of the tensor product
of the children's retained matrices, giving a parent system with concatenated
exponent rows. Restricting an invertible matrix to the positive columns
preserves column independence; a square row basis then exists and retains
the corresponding moment equations. These existence facts justify production
of the next certificate. Checker soundness instead uses each supplied
inverse identity directly. The certificate format requires square matrices
and validation of the retained row basis even though count uniqueness alone
needs only a left inverse. A failed retained-basis check rejects the supplied certificate; a
successful check prepares the next node without adding a root-count premise.

These are abstract mathematical premises on finite matrices and counts,
not assumptions that an untrusted replay satisfies them. Any additional
pre-solve pruning rule must have a proved implication from complete input
support and explicit reduction premises to complete retained support;
local replay must discharge every premise. A final reduced solve cannot
justify its own discarded columns. Row-basis existence uses ordinary
linear algebra from the matrix companions, not another real-algebra
foundation. Hex proves the elementary root restriction to child sign
vectors and the literal-to-abstract recursion correspondence locally,
consuming the imported finite BKR identities and count-recovery theorem at the
corresponding solve steps, rather than introducing a second BKR algorithm.

### Thom injectivity and order

For nonzero `P` of degree `n>0`, define the full encoding of a root `α` by
`θP(α)[j]=sgn(P⁽ʲ⁾.eval α)` for `1≤j≤n`, using formal iterated derivatives.
Import injectivity of `θP` on roots of `P`. Also import the order rule:
for distinct roots `α,β`, let `k` be the largest index with unequal signs.
Then `k<n`, the common sign `u` at `k+1` is nonzero, and

```text
α<β ↔ (u=+1 ∧ θP(α)[k]<θP(β)[k]) ∨
       (u=-1 ∧ θP(β)[k]<θP(α)[k]),
```

where sign order is `-1<0<1`. Equal full encodings are equivalent to equal
roots. The highest derivative sign is retained even though it is constant.
These statements concern realized encodings of the same polynomial;
Thom injectivity does not supply existence of a root for an arbitrary vector.

## Local checker correspondence

Prove `Replay.check_domain`, `Replay.check_support` and `Replay.check_counts`
by induction over the actual accepted replay.
Acceptance includes the domain and coefficient guards; no producer-success
hypothesis is needed. The proof must follow this order at each node:

1. Establish support before solving. At leaves use the full ternary set
   (or empty-vector set). At a combination, invoke child soundness and
   the root-restriction lemma, checking exact query-list concatenation,
   candidate Cartesian product, context, head and interval agreement.
2. Interpret every moment through hex-sturm-theory's
   `HexSturmTheory.check_sound`. Validate factor indices and
   exponents. For reduced moments, check each identity
   `u*(Gprev*F)=B*P+v*Gnext`, with `u,v>0` and `Gnext=0` or
   `degree Gnext<degree P`, where `F` is the next certified query factor.
   Consume HexSignDet's literal extraction `ReductionStep.check_eq` and
   prove `ReductionStep.check_sign` and `Reduction.check_sign` in the companion
   using the shared coefficient interpretation; induction from
   `Gprev=1` identifies the final query with `Fₑ`'s moment.
   It need not preserve values. Constants use certified zero root count
   rather than a degree-negative remainder. No expanded high-degree
   product is needed to replay a reduction chain.
3. Map the literal matrix and vector into integer/rational matrices,
   respecting all row/column permutations. Check `A*M=d*Id`, `d≠0`,
   and `M*v=t`. The imported moment identity gives `M*c=t` on the
   already established complete support. Hence `d*(v-c)=0` and `v=c`.
   The existing [RankCert](../../HexRank/Cert.lean) checks a right-inverse
   identity `B*adj=denom*Id` on a selected minor, as well as a rank
   factorization. Prove its permutation and left-inverse adapter or
   check `A*M=d*Id` directly; never identify the formats by fiat.
4. Apply abstract reduction correctness with these discharged premises.
   Remove only certified zero counts, retain every positive column and
   check the selected square row basis for reuse by the parent. Establish
   both exact retained counts and support for the next step.

An empty candidate set requires independent `#Z=0` evidence, from an
accepted complete child/leaf or a root-count query. The `0×0` system is
vacuous. Neither inverse identities nor agreement of total counts replaces
support induction. The computational library proves finite checks and
conditional invariants; this companion supplies their semantic premises.
No theorem may depend on unfinished computational proofs across the boundary.

## Descriptors, completion and changed polynomials

A raw descriptor `d` contains its coefficient context, `p,I`, distinct
indices `J⊆{1,…,n}` and the corresponding signs `τ`, where
`n=P.natDegree` agrees with the exact `DensePoly` degree. Define

```text
Selected(d) = {α∈Roots(P;I) | ∀ j∈J, sgn(P⁽ʲ⁾.eval α)=τ[j]},
Valid(d) := valid inputs ∧ Domain(P;I) ∧ wellFormed(J,τ) ∧
            Selected(d).card=1.
```

Define `root(d,hd) : R` only for `hd : Valid(d)`, as the unique selected
root; there is no default root for invalid syntax. Prove its membership,
uniqueness and independence of the validity proof. Validation's complete
table on the selected derivatives equates the claimed count with this
cardinality. Count zero and count greater than one are distinct invalid
cases. Constants have no valid descriptors. Empty `J` is valid exactly
when the interval contains one root; it does not mean missing signs are zero.

Completion determines all formal derivatives, filters by the original
constraints and returns the unique matching full encoding with count one.
Prove equality of selected roots and every returned derivative sign.
**Complete partial descriptors before applying Thom order.** A sign-at-root
call uses joint sign determination on the selected derivatives and query
`q`; filtering to the descriptor's count-one condition proves the returned
sign is `sgn(q.eval root(d))`. A singleton-interval Tarski shortcut needs
`#Roots(P;I)=1`, not merely `Selected(d).card=1`.

For equal polynomials over the same field, completed encodings compare by
the imported rule, even across different valid intervals. Polynomial equality
is decided by the lawful exact coefficient equality. For different polynomials,
including nontrivial scalar multiples, use joint re-encoding. Construct a squarefree union polynomial
`U=P₁*P₂/gcd(P₁,P₂)`, up to a certified nonzero scalar, and prove its root
set is the union. Check gcd/exact-division identities and squarefreeness;
a product with common factors is not an admissible head.

On the whole line determine signs of all derivatives of `U`, both old
heads, their selected derivatives and `X-a,X-b` for every finite old
endpoint. Filter for the old head zero, descriptor signs and strict
endpoint signs. Prove each filtered set is precisely `Selected(dᵢ)`, so
its unique full `U` encoding denotes the same root. The whole-line domain
avoids an old endpoint being a root of the other head. Comparison of the
two new encodings then establishes all three order cases.

The separate `Descriptor.buildReencoding d h a b` contract requires a valid target domain
and proves that the selected source root belongs to `Roots(H;I')`, where
`H` interprets the target `h`. Prepare the target domain `(H,I')` and build
one joint sign table for its full derivatives followed by the source
constraints: the source head `P`, its selected derivatives and strict finite
source-endpoint polynomials. Filter the table to the source constraint signs.
This selects exactly the target roots satisfying the source descriptor;
source uniqueness makes the selected row count one precisely when its root
belongs to the target domain. The row’s derivative prefix gives the full
target encoding, without a union-polynomial gcd. On success the new descriptor
has the same root and the derivative signs of target `h`, rather than reused
signs of `P`.
Failure of target domain or membership returns `.ok none`, with its exact
mathematical meaning proved by `Descriptor.buildReencoding_isSome`. Internal
errors use the diagnostic `Except` layer and are excluded by producer success
and the invalid-domain and absent-root theorems under lawful interpretations.
This is the bridge used when a dynamic split changes the defining
polynomial. Hex-real-closure-theory proves preservation of every value and
polynomial of the old final context under that split (`Split.model`), for a
supplied suffix and frame; it is not a field law on descriptor syntax.

## Headline correspondence and completeness

The single headline correctness theorem is `Hex.SignDet.determine_correct`:
an actual returned table establishes the domain and exact counts for every
sign word, including omitted words. The other declarations below are
independently justified public contracts for replay, selected-root operations
and transport; they refine the computational SPEC in `Hex.SignDet`.
Conclusions use the exact coefficient interpretation in the supplied ordered
real closed field. Producer theorems concern the actual diagnostic builders;
replay theorems quantify over arbitrary accepted certificates.

| Declaration | Correspondence or completeness statement |
| --- | --- |
| `determine_correct`, `determinePrepared_correct` | Every returned count is the number of roots with that sign word, including omitted conditions. |
| `Replay.check_domain`, `Replay.check_support`, `Replay.check_counts` | Accepted literal replay establishes the domain, complete support and exact counts without trusting the producer. |
| `Descriptor.validate_success_iff`, `Descriptor.build_success_iff` | Success is equivalent to literal context agreement, a well-formed encoding, a valid domain and selected count one. |
| `Descriptor.complete_correct` | Total completion preserves the root and gives all derivative signs; `buildCompletion_success` excludes its fallback. |
| `Descriptor.signAt_correct`, `Descriptor.signAt_success` | The total single-query operation gives the mathematical evaluation sign and agrees with a successful `buildSigns` computation. |
| `Descriptor.compare_correct`, `compare_lt_iff`, `compare_eq_iff`, `compare_gt_iff` | The actual total comparison agrees with the three mathematical root relations. |
| `Descriptor.buildReencoding_isSome`, `buildReencoding_invalid`, `buildReencoding_absent`, `buildReencoding_success`, `Reencoding.root_eq_source`, `target_constraints` | Success iff the target domain contains the selected root; success preserves that root and records the target derivative signs. |
| `Descriptor.buildRoots_roots`, `buildRoots_ordered`, `buildRoots_coverage` | On a valid domain the actual builder returns valid descriptors for every root exactly once, in strictly increasing order. |
| `Descriptor.rootsFrom_coverage`, `Descriptor.rootsFrom_ordered` | Supplied accepted full replay and extraction of its complete actual table give root-set equality and no duplicate root values. Any successful extraction, including partial rows, is strictly ordered by interpreted root values. No native producer equation is assumed. |
| `determine_isSome`, `Descriptor.buildRoots_isSome` | Actual success is equivalent to the root domain, including the empty list for a nonzero constant. |
| `Descriptor.root_map`, `root_comp`, `convert_success`, `convert_root` | Ordered ambient field embeddings and checked coefficient/context conversions preserve the selected root and descriptor validity. |
| `determine_convert_isSome`, `Descriptor.buildRoots_convert_isSome`, `determine_convert_counts`, `Descriptor.convert_signAt`, `convert_compare`, `buildRoots_convert_roots` | Value-preserving coefficient conversion preserves actual success, all table counts, selected-root signs, comparison results and ordered mathematical root lists. |

The last two rows give the result-congruence contract. Coefficient conversion
need not preserve operations as literal representations: source and target
operations must satisfy their respective interpretation laws. The converted
descriptor is checked in its new context; copied evidence has no validity
presumption. Results concern counts, signs and denoted roots, rather than
literal equality of certificates produced by different representations.

Enumeration completeness follows by applying table completeness to all
`n` derivatives: every root has an encoding, injectivity makes each positive
count one, and Thom comparison sorts these encodings. This proof uses no
numerical isolation. Rational specialization must agree with the existing
hex-real-algebraic root identity, signs and order under their embeddings;
put integration tests downstream so this obligation creates no reverse import.

## Validity, termination and replay

The input predicates are `Domain` for tables and root enumeration; `Valid(d)`
for descriptor validation; and a valid target domain with selected-root
membership for re-encoding. They define exactly the `none` cases of option-valued APIs and the `.ok none`
cases of diagnostic root-list and re-encoding builders. Completion, sign-at-root and comparison on validated descriptors
are total. All coefficient operations are ordinary total operations on `E` satisfying
the stated interpretation laws.
Singular chosen matrices or negative/nonintegral solved counts on valid inputs
are ruled out by the producer proof, not reported as mathematical invalidity.

Structural recursion splits nonempty query lists strictly, with explicit empty
and singleton bases. Derivative, product, row-selection and sorting loops have
finite bounds; polynomial gcd/division and Tarski calls terminate by degree.
There is no rational-separator search and no user threshold. Row-basis existence
and the tensor-product argument discharge the exact linear-algebra calls needed
by producer completeness. Theorems requiring total coefficients cannot be
instantiated with a bounded approximation attempt instead of an ordered field.

Replay checks supplied finite mathematical identities, support derivations and
sign facts; it does not rerun row search, gcd search or isolation. The ordinary
exact checker may invoke coefficient comparison; a tactic supplies kernel proofs
of those same coefficient facts to avoid repeating their approximation search. Validate dimensions/indices and reject cyclic, forward or missing
references. Same-level recursion decreases query-list length; nested coefficient
sign proofs refer to lower field levels. Accepted proofs of coefficient facts
must identify their exact subjects and interpretation. This is certificate
composition at the query/result boundary, not a global resource protocol or
a certificate per coefficient operation.

The computational [production and checking bounds](../../HexSignDet/SPEC/hex-sign-det.md#production-and-checking-bounds)
apply: `2s-1` nodes for `s>0`, retained support at most `N=#Z`, combination
dimension at most `N²`, and leaf dimension three. For candidate dimension `r`,
inverse checking uses `O(r³)` integer operations and `M*c=t` uses `O(r²)`.
Constructing entries also depends on sign-vector length. Include coefficient
arithmetic and sign costs and operand sizes; these are not bit-cost bounds.
Nested unshared replay satisfies `Tℓ≤Tℓ,local+bℓ*max Tℓ₋₁`, with the analogous
size recurrence. Sharing requires exact subject/context identity and accounting
for every reference. Top-matrix size alone is not a bound for the whole proof.

## Conformance and Phase-4 evidence

Follow [testing](../../SPEC/testing.md) and the computational owner's exact fixtures.
Bridge probes instantiate universal correspondence and check ordinary kernel
replay plus final theorem axiom sets. Planned foundations must stay visibly
separate from existing declarations; neither `axiom`, `native_decide` nor
unfinished core proofs may substitute for the correspondence.

`conformance/HexRCF/SignDetFieldProofs.lean` instantiates each
producer correctness theorem (selected signs, completion, query handles, root
coverage, tables, comparison, absence, refinement, re-encoding, conversion and
root transport along order embeddings) once at the actual cubic field ℚ(∛2)
with its selected real embedding, or at a noninjective coefficient carrier
without a field instance, and checks their axiom sets. The corresponding
computations run in hex-sign-det's compiled `hexsigndet_field_checks`.

Required positive and adversarial cases include:

- `P=X²-1`, `Q=[X,X-1]`: exactly `(-1,-1)` and `(1,0)`, count one each.
  Include repeated/zero/constant queries, empty query lists, `P=X`, nonzero
  constant heads and `P=X²+1`. Test invalid heads and endpoints even on
  shortcut branches and exact leading-coefficient cancellation.
- Omitted support with matching totals: for `P=X²-1`, `Q=[X]`, candidate
  `{+1}`, row `{0}`, count/moment `2`, `M=A=[1]`, `d=1` satisfies both
  matrix identities and the total. Reject the absent support derivation.
  Also reject empty support without zero-root evidence, altered child
  products/domains/contexts, missing or reordered query positions,
  unjustified zero pruning and deletion of positive columns.
- Wrong exponent/`0^0`, row permutations, dimensions, inverse witnesses,
  negative/nonintegral counts, bad reduced-product identities and zero or
  negative scales. Reduced and unreduced moments must agree semantically.
- Full unrealized encodings, partial encodings selecting zero or two roots,
  valid empty constraints on singleton intervals and invalid empty ones on
  larger intervals. For `P=X³-X`, roots `-1,0` have vectors `(+,-,+)` and
  `(-,0,+)`: lexicographic comparison is wrong. Include negative leading
  coefficients and completion before comparison.
- `X-1` and `X-2` have equal derivative vectors but different roots;
  `X²-2` and `(X²-2)(X-3)` share roots and require gcd removal.
  Include overlapping/disjoint descriptor intervals, endpoints that are
  roots only of the other head, distinct raw literals denoting equal
  polynomials, scalar multiples, successful changed-head re-encoding and
  failed target membership. Test stale derivative/context evidence.
- Truncated/cyclic evidence, missing coefficient-sign proofs and nested
  valid/rejected result certificates. Reject forged coefficient facts even
  when matrix arithmetic is internally consistent.

Rational fixtures use pinned python-flint exact signs and the existing
hex-real-algebraic API; small lists compare recursive BKR with the full
ternary solver. Record oracle versions, seeds and provenance. Downstream
extension fixtures use pinned Z3 RCF and the corrected
[de Moura–Passmore example](https://www.cl.cam.ac.uk/~gp351/infinitesimals.pdf)
`P=(εX²−1)(εX³−1)`. For positive infinitesimal `ε`, the ordered roots are
`−ε^(-1/2), ε^(-1/3), ε^(-1/2)`; on `(0,+∞)`, `Q=[P''']` has signs
`-1,+1` each of count one. Complete those partial descriptors and compare
them without a rational separator. An empty constraint there is invalid.
Use multiple infinitesimal levels and nested evidence without importing
towers here. Decimal approximations and a mere `0<ε<1` hypothesis do not
establish these infinitesimal claims.

Phase 4 follows [the repository evidence tracks](../../PLAN/Phase4.md#evidence-tracks).
Use a small representative set in declared `proof_probes` roots for
matrix/replay checking,
completion, sign-at-root, cross-polynomial re-encoding and nested evidence,
including rejection cases and axiom audits. Every declared proof-example root
must be built by CI. `ProofProbe` contains the representative CI examples;
additional correctness fixtures live in `Diagnostics`, outside the declared
proof-example root, and are built by CI. Memory-intensive depth-three nested
fixtures have a separate manual target outside that root. Ordinary theorem applications and law proofs do not require
dedicated timing sweeps.

Runtime production, Tarski queries, coefficient signs, matrix solving and gcd
work remain measured by Mathlib-free benches owned by the computational
libraries. Retain their required comparisons of reduced/full small cases,
reduced/unreduced moments and same-head/joint-encoding paths, with matrix
sizes, query counts, DAG sizes, coefficient growth and representative profiles.
No executable bench imports this companion. External CAS time is not a
proof-checking baseline. The family's `tower8` and clean/eager ablation belong
to the downstream tower owner.

Proof-cost comparisons are justified when they resolve an identified choice
about replay, quotation or sharing, or investigate an observed bottleneck.
State that decision and separate support, moment, matrix and lower-level proof
work. Follow shared-host measurement rules and retain completed observations;
do not create a generic sweep obligation for every theorem or parameter.
