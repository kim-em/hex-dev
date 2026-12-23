# hex-real-closure

Selected-root algebraic towers, exact arithmetic and complete real-root
isolation over ordered coefficient fields, including infinitesimal bases.

## Status, scope and placement

This computational library implements the tower layer of the
[real-closure family](../../SPEC/future-work.md#real-closures-of-ordered-fields).
The [implementation overview](https://github.com/kim-em/hex-dev/blob/main/HexRealClosure/OVERVIEW.md) describes the
available arithmetic, isolation, context and transport APIs. Names and
statements below specify the complete contract; they are not a claim that
every public operation or totality proof is delivered. Complete ordered roots,
dependency-closed enlargement, exploration and nested sample realization remain
integration obligations. Publication and phase advancement require their own
checks; implementing an intermediate API does not establish either.

`HexRealClosure`, namespace `Hex.RealClosure`, consumes `HexPoly`, `HexSturm`,
`HexSignDet`, `HexOrderedFn` and `HexRealAlgebraic`. Rational-function
infrastructure is supplied below these inputs. The first rational slice may
start with the available `HexPoly`, `HexRealRoots` and `HexRealAlgebraic` subset;
add the planned family imports as their consumed APIs land. Real constants use caller-supplied
approximation procedures and their certified rational bounds through
hex-ordered-fn's interface. This family does not depend on `HexInterval` or
`HexIntervalTheory`, and supplies no built-in analytic constant providers.
The computational library and all its imports remain Mathlib-free. `HexRealClosureTheory`
imports it, the companions of the inputs it uses, Mathlib and the explicitly
listed Tau Ceti foundations. Mathlib instances and analytic correspondence
live there. Keep the family's four computational libraries and four companions;
no existing input gains an import of this family. CAD, coverings and `rcf`
are downstream clients, never dependencies.

`HexRealClosure` sets `precompileModules`. The `HexRealClosureTests` modules
import its modules and evaluate its contexts and towers with `#guard` and `#eval` across the library
boundary, and without the flag 17 of them fail to build: the interpreter finds
no native implementation of declarations such as
`Hex.RealClosure.Tower.Context.equal`
([measurement](../../reports/20261216-real-arith-precompile.md)).

The division of responsibility is:

| Input/owner | Contract used here |
| --- | --- |
| [hex-poly](../../HexPoly/SPEC/hex-poly.md) | Exact `DensePoly K` arithmetic, degree, derivative, division and gcd/xgcd over lawful fields. Generic characteristic-zero Yun decomposition is owned here. |
| [hex-sturm](../../HexSturm/SPEC/hex-sturm.md) | Ordered-field Tarski queries, root counts and Tarski replays, using the shared signed-remainder kernel in hex-real-roots. |
| [hex-sign-det](../../HexSignDet/SPEC/hex-sign-det.md) | Complete BKR tables and single-polynomial descriptors: validation, root identity/order, sign at a root and re-encoding. |
| [hex-ordered-fn](../../HexOrderedFn/SPEC/hex-ordered-fn.md) | Exact rational-function fields, caller-supplied certified real-constant approximations, infinitesimal orders and proof-founded total coefficient search. |
| [hex-real-algebraic](../../SPEC/Libraries/hex-real-algebraic.md) | Independent rational-base fast path; exact comparison and sorted roots with multiplicities. |
| [hex-number-field](../../HexNumberField/SPEC/hex-number-field.md) | Exact `QAdjoin` coordinates and canonical algebraic-number conversion for packing at a rational selected-root handle. |
| This library | Generic characteristic-zero Yun decomposition, staged contexts, executable ordered-field carriers, selected-root arithmetic, splitting/transport, root isolation, tower sampling and exploration. |

Fixed irreducible number fields with complex embeddings provide a precedent
for lazy selected roots. The staged contexts below represent generic towers.
[`SimpleRealRoot`](../../HexRealRoots/SimpleRealRoot.lean) uses integer
polynomials and a rational separation bound; interval overlap there cannot
be transplanted to infinitesimal towers.

## Semantic parameters and executable fields

Fix an ordered field `K` and an order-preserving field embedding `ι : K →+* R`
into an ordered real closed field. In the companion, `R` has
`[Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]`;
`K` has the first three structures. Ambient existence is an explicit
foundational obligation, not a runtime oracle. Polynomials are `DensePoly K`,
interpreted coefficientwise through `ι`; their degree is `DensePoly.degree?`.

The executable boundary is specified by the shared
[execution contract](../../SPEC/real-closure-execution.md). `Element ctx` stores
representatives with a canonical zero and structural decidable equality;
ordinary arithmetic and sign are total. Existing `DensePoly` kernels operate
over that storage without requiring a field instance on representatives.
The companion interprets it in the lawful semantic field `K`, reflecting
zero and preserving operations/sign. Structural inequality is not mathematical
inequality. Semantic polynomial identities test coefficient differences.

Construct contexts by tower induction. Current-level sign determination and
inversion use only predecessor operations. The executable constructor
`Context.adjoin ctx d` needs finite stage/descriptor data, not `Root.Laws d`.
The companion proves selected-root interpretation, validity preservation and
the field/order laws of the semantic quotient. Root existence and correctness
are proof obligations; they are not needed to compile algebraic exploration,
readers, conformance or benchmarks. Do not install a field on raw syntax or on
`K[X]/(p)` for reducible `p`.

Transcendental registration still supplies progress for the actual refinement
search. This is a termination premise, distinct from field/order laws; the
companion derives it from caller approximation and relative-transcendence
hypotheses. Finite sign attempts do not implement a total coefficient sign.

Arithmetic keeps a fixed context. Temporary gcd splitting is local to
inversion; persistent refinements and base enlargement use explicit embeddings
and transport. A context packages finite executable representations and stage
information. No alternative coefficient-operation record is introduced.

## Staged contexts and selected-root identity

An opaque `Context` records a finite ordered list of extensions, their parent
identities, coefficient embeddings and replay provenance. Enforce stages
`transcendental ≺ infinitesimal ≺ algebraic`: any number of real constants,
then any number of infinitesimals, then any number of selected algebraic roots.
An algebraic extension is over the whole preceding field, not just the
original rational base. Each new infinitesimal is positive and smaller than
every positive element of its immediately preceding field.

A checked algebraic level contains a semantically nonzero squarefree
polynomial `p` of positive degree and a valid hex-sign-det descriptor `d`.
The descriptor binds `p`, the exact coefficient context, an open interval
with finite predecessor-field or infinite endpoints, and indexed derivative
signs. Its constraint selects exactly one root `α` in `R`. Finite endpoints
are not roots of `p`. A partial Thom encoding requires count-one evidence;
a full encoding still requires existence. Overlapping intervals or matching
raw derivative vectors from different polynomials do not establish identity.
Use `SignDet.compare` and its common squarefree-product re-encoding.

An `Element ctx` stores a polynomial representative `q(α)` at the top
algebraic level over predecessor representations, with the shared canonical-zero
storage invariant. No unconditional bound `degree q < degree p` is imposed; the monic clean
retention path has that bound, while general representatives need not. Embedded
predecessor elements are constant polynomials. `Element.equal` tests the zero
sign of the difference; the companion proves this is equality of denotations.
For `p=(X-1)(X+1)` selecting `α=1`, `X-1` is stored as zero although its
remainder modulo `p` is nonzero. Nonzero representations remain noncanonical.

`DecidableEq (Element ctx)` means structural equality of stored representations,
not `Element.equal`. Literal equality is a sufficient fast path; structural
inequality never implies mathematical inequality. The unique-zero invariant
makes the existing `DensePoly` zero normalization correct under interpretation.
Polynomial replay identities use zero differences, not literal equality of
nonzero coefficients. Hashes alone prove no identity. Count the added semantic
zero tests in performance evidence and preserve clean representations.

The companion defines `Value ctx`, the quotient by equality of denotations,
and proves the actual operations descend and form an ordered field. It may
expose lawful core/Mathlib instances there, using the same executable operations.
The computational `Element` API and nested polynomial algorithms do not depend
on constructing this quotient. Both APIs use total inverse with zero mapped to
zero; the optional nonzero inverse returns `none` exactly on zero.

Operations on different contexts require a checked common extension and
embeddings preserving both selected-root interpretations. Never equate root
names or silently identify contexts. All handles and certificates bind the
full context version and operands; hashes may index caches but cannot replace
literal identity/equality checks. A context owns an immutable predecessor DAG.
Splitting or enlargement returns a new context plus explicit transport;
old handles remain valid only in their old context.

### Shared live contexts

`Tower.Inclusion source target` retains the actual checked conversion and its
proved target ownership. Values and polynomials enter the target through this
inclusion. Composition applies the cached maps in order; identity retains the
original context.

`Tower.Shared base owners` retains an immutable list of original contexts and
one checked inclusion for each original owner into a shared target. Registration
visits the owner's validated suffix in predecessor order, reuses cached checked
inclusions for exact original predecessors, and validates each converted
selected-root descriptor before checking existing generator values. Its derivative
and endpoint queries are prepared once. The candidate search visits retained
generator images on demand, trying each image and then its negative;
these images include previously reused values, and structurally repeated
candidates are skipped. Insertion retains the generator image, extension maps
the retained images once, and append removes structurally repeated images.
A linear head supplies its coefficient-field value first. Constraint checks stop
at the first mismatching sign, testing the head before derivative signs and strict
finite bounds. A successful full check retains the exact target context and
registers the source child through polynomial evaluation at that value. Otherwise
registration appends an algebraic level and converts the retained maps.
Parent/child owners and sibling branches therefore retain one common ancestor
level when they share exact native predecessors. The cache retains target-side
predecessors too, including those rebuilt during enlargement, so a context built
from a returned target can reuse its ancestry. Every new target updates all
earlier owner and predecessor maps. Exact predecessor reuse checks the actual
native chain, descriptor and replay. Checked value reuse reconciles reordered
chains, alternative descriptors and evidence, and independent enlargement images
across staged depths when their selected values are cached generators or their
negatives. General expressions in several generators are not searched. Repeated
presentations covered by the candidate rule add no algebraic level and preserve
the selected-root identity required by the shared sample interface.
Original values remain indexed by their original contexts;
`Shared.value` and `Shared.polynomial` select the checked map by its original
owner index. The native base compatibility check requires the source real keys
to be an ordered subsequence of the target keys and the infinitesimal depth to
be nondecreasing. It checks actual keys rather than a hash or a carrier type.

`RealChain.reorder?` checks a separate real-carrier map for distinct provider
keys in arbitrary target order, retaining actual chains and progress proofs.
`BaseTower.Inclusion` binds every mapped variable to the same registry key;
adjacent exchanges and constant inclusions preserve native field operations.
The positional encoding and decoding are inverse. `Inclusion.make?_success`
proves that the actual native factory accepts every distinct-key source contained
in a distinct-key target. Its proof follows the executed adjacent exchanges,
including their generator images and every checked position.
`Chain.reorder?` lifts these maps through retained and additional infinitesimals.
`Chain.reconcile?` and `PackedContext.reconcile?` retain the existing ordered
subsequence map whenever available. Their success theorems require distinct
provider keys, source-key inclusion and nondecreasing infinitesimal depth.
`BaseReconciliation.make?` retains the resulting native coefficient map in a
nominal source/target wrapper. `Conversion.reconcileBase` records that map as
an actual tower transport step, and `Inclusion.reconcileBase?` returns its
fixed-owner inclusion. Value and polynomial transport reuse the retained map;
arithmetic and canonical-zero preservation hold in the original dictionaries.
`BaseReconciliation.value_eq_ordered` preserves every original ordered
inclusion's coefficient values. `Inclusion.reconcileBase?_ordered` returns the
identical existing ordered inclusion, and `BaseReconciliation.eq_ofOrdered`
identifies any retained reconciled wrapper with an available ordered wrapper.
`Shared.registerReconciled?` and `Shared.gatherReconciled?` retain the previous
target inclusion, every original owner map and the dependency cache. Distinct
source provider keys may appear in any target order, with sufficient target
infinitesimal depth. Ordered registration retains its identical existing packet.
`Live.Request.gatherReconciled?` transports complete frames through this owner
family and revalidates the mapped descriptors in the actual target context.
`SharedBase.chooseReconciled?` selects an installed joint prefix by distinct-key
containment in any order and extends it to the maximum requested infinitesimal
depth. Automatic shared and live gathering retain the chosen target and
dependency closure. Selection inspects key metadata; it infers no new analytic
or relative-transcendence premises.

The [theory companion](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md) proves target-only provider
reconstruction, canonical owner/cache models, ordinary finite-inventory reader
agreement, reconciled enlargement naturality and the prescribed algebraic-union
laws. Accepted finite-replay export remains a separate obligation; arbitrary
interleaved ordinary-real point construction belongs to the companion's
experimental, deferred
[automatic kernel-proof generation](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#automatic-kernel-proof-generation-experimental-deferred)
contract.

`Shared.register?` returns the new shared target together with the actual
checked inclusion of the previous target and the new owner's map. The result
retains transport for values computed in the previous shared target, beyond
values stored in its original owner list. Every retained owner map composes
with this same inclusion. The collection agrees with the existing `add?` API.

`Shared.enlarge?` reconstructs the shared suffix once over the next staged base.
Its result retains the existing checked conversion/parameter packet, a new
shared target and all original-owner maps. Reading the parameter performs no
new descriptor validation. Every returned map is the old map followed by the
one shared inclusion, and old contexts remain valid. Registry reconstruction
uses the separate validated-prefix catalog for the exact predecessor's progress
premises. Inclusion across larger real prefixes must respect those registered
predecessors and the complete staged order.

## Validated construction, packing and persistent refinement

`Context.adjoin` accepts an opaque descriptor validated in its exact
predecessor context. Untrusted descriptor readers run that validation before
construction. A successful check establishes the finite executable invariant;
its semantic soundness follows in the companion under the predecessor's
interpretation hypotheses. Neither a public unchecked validity flag nor a
`Root.Laws` argument is the constructor interface.

Use the [shared storage policy](../../SPEC/real-closure-execution.md#storage-policy-and-context-refinement).
Retain the remainder already computed during zero testing for a monic clean
definition, with a sufficient literal-monicity/cleanliness guard. Otherwise
retain the raw representative without forced monicization.

Over an algebraic context (`Algebraic.Element`), zero testing is sign
determination. `Element.ofPoly` packs the representative, computes its
`Context.signPoly` and stores canonical zero as `none` and every other value
together with that checked sign. `equal` and `compare` pack the difference and
read its cached sign, so no algebraic zero test runs a separate zero-only
query. Negation packs `0 - a.polynomial` and so calls `Context.signPoly` on
the representative returned by `Context.reduce`: the executable layer has no coefficient laws, and
`coeffSign` has no required compatibility with subtraction, so the cached sign
of `a` determines neither the sign nor the zero status of the negated
representative. `Context.signPoly` keeps constants (predecessor sign) and queries
already of lower degree, and otherwise takes the signed pseudo-remainder by the
defining polynomial. It then tries endpoint signs for a linear query, one
prepared Sturm query in a count-one interval, and finally the shared BKR
producer (`Context.signPoly_spec`). A nonzero remainder does not show a nonzero
value, since a reducible definition is not a minimal polynomial. When a query
reaches the BKR fallback in an interval holding several roots of the defining
polynomial, that table is the cost of the zero test; a gcd with the defining
polynomial cannot replace it, because the stored sign is still needed. The
rational selected-root API (`HexRealClosure.Element`, `isZero`) instead
compares evaluation at the canonical root with zero.
Remainder-only zero testing requires
separately verified irreducibility of that exact
definition in that exact predecessor context. Do not demand factorization to
construct an ordinary squarefree extension.

The implementation must account for repeated zero testing and stored growth,
including nested predecessor operations. Batching inside ring-operation buffers
is permitted only with interpretation agreement and packing at output
boundaries; division cannot postpone leading-zero decisions. Existing shared
polynomial algorithms are reused. The performance evidence must distinguish
storage policy, a smaller defining polynomial after a split, and an
irreducibility fast path, rather than attributing all three to one change.

Proof assembly may reuse a finite list of `SignFact context` values. Each fact
binds its exact stored polynomial and claimed sign to a proof of the actual
`Context.signPoly` result in that context. `SignFact.read` restores a nonzero
literal only on an exact key/sign match; missing keys and zero claims reject.
It preserves the result of the ordinary independent coefficient decoder.

`Element.signCodec` reads the existing stored-value wire format using those
proved facts. Canonical zero needs no fact. A nonzero literal requires its exact
polynomial/sign key in the fixed context; missing or mismatched facts reject
without producing a sign at that level. The supplied predecessor codec controls
lower-level decoding, so finite strict readers can be composed across levels.
Their roundtrip proofs require coverage of the stored value and its actual
coefficient entries, not a claim that a finite table covers every element.
Byte roundtrips consume the shared parser/printer and its actual lexical
resource check. These readers do not themselves serialize or validate a graph
of coefficient-proof dependencies.

`Context.childPackets` reads a supplied graph with the native coefficient
codec and emits its distinct nonzero stored polynomial/sign keys as JSON.
This is untrusted discovery data; it supplies no sign proofs. A strict graph
reader must independently validate each needed key with its original owner
and use proved predecessor facts for lower coefficients.

`Replay.Operations` retains supplied coefficient operations and sign reads,
each proved equal to its ordinary implementation. The packing, stored-sign and
inverse packet readers can use these dictionaries together with equal supplied
queries and derivative prefixes. Their equality theorems preserve acceptance,
rejection and the complete original-owner record. `QueryOperations` supplies
proved computations of those queries, the actual remainder and native inverse
candidate. Inverse reconstruction can check that equal candidate without
recomputing the native inverse (pseudo-division by a linear remainder, or the
extended gcd).

`Element.pack` takes a reduction function proved equal to the context's actual
storage reduction. Supplied sign facts are looked up by the exact retained
remainder, including constants. A constant remainder without a supplied fact
uses the ordinary predecessor sign. Both paths pack a zero sign to canonical
zero. List-based lookup has cost proportional to the supplied fact list,
including for constants. Missing nonconstant keys reach `Element.missing`, an
opaque function that blocks kernel reduction and executes ordinary native
packing when compiled. This optional proof-assembly support does not satisfy
the strict compiled certificate-replay contract by itself.

The cached `One`, `Add`, `Sub`, `Mul`, `Neg` and `NatCast` operations must be
proved literally equal to the ordinary operations. They provide no alternative
field instance or fallible arithmetic record. Uncovered operations and numeral
instances retain their ordinary implementations; installing a cached explicit
natural-number cast does not replace numeral instances. Public projection and
operation-equality lemmas remain available without exposing stored constructors.

A persistent split is `Tower.Split.build? first descriptor later p frame`,
the tower-context mechanism. It is distinct from `Expression.split?`, which
re-encodes and rebinds one root of the rational `Expression` API and moves no
tower context. `Split.build?` replaces the defining polynomial of `descriptor`
by the cofactor `h` of the operand representative `p` (`Split.cofactor`: the
defining polynomial divided by its monic gcd with `p`) when `h` has smaller
degree. It re-encodes the selected root as a root of `h` on the same interval,
rebuilds the caller-supplied later suffix `later` in predecessor order
(converting and revalidating each later defining polynomial, endpoint and
selected-root descriptor), and transports the submitted `Live.Frame` of values,
polynomials and root descriptors from the old final context. It returns `none`
on a constant gcd and on a failed re-encoding, reconstruction or descriptor
revalidation. The returned `Split` holds the new head, the re-encoding, the
rebuilt suffix and the transported frame together.

`Split.inclusion` maps every value and polynomial of the old final context, submitted or not, into the
new one; root descriptors outside the suffix are carried only when submitted in the frame. A tower built
on the split level outside `later` is not rebuilt by this call; rebuilding it needs that branch supplied
as a suffix, and `Conversion.refine` with `split.encoding` followed by `Conversion.rebuild?` reuses the
cofactor and re-encoding computed once. Old contexts and values keep their meaning. At the split level
an old value is repacked from its stored polynomial at the re-encoded root (`Context.refine_transport`);
at each later level the stored polynomial's coefficients are mapped first and then repacked
(`Conversion.adjoinCached`, used by `Conversion.rebuild?`). Cached evidence (sign facts, sample claims,
guard lists, certificates) is not carried: `Live.Frame` has no field for it. A value or selected-root
packet still bound to the old signature is rejected (`Context.read_stale`, `Context.readRoot_stale`).
Under the new binding, `Context.read` checks only the binding and decodes a value packet, while a
selected-root payload is accepted only if `Context.readDescriptor` checks its replay graph over the new
predecessor and `Context.readFrame` finds the supplied frame equal to the canonical one. `Split.build?`
returns the new head, its re-encoding, the rebuilt suffix and the transported frame and no other
evidence, so callers must recompute any other evidence they need in the new context.
The persisted split is available but unconsumed: `inv` uses only the local
split, and hex-real-coefficients, the only consumer of this library, uses
gathering (`Shared.gather?`).

The first implementation slice is rational selected-root arithmetic/sign,
inversion and transport as specified in
[the execution contract](../../SPEC/real-closure-execution.md#first-proved-algebraic-slice).
It uses the existing real-roots infrastructure and tests agreement with
hex-real-algebraic. It neither duplicates that fast path nor makes it depend
on this family. The later arbitrary-field slice consumes the shared generic
Sturm/BKR interfaces; rational interval refinement is not its sign algorithm.

## Clean arithmetic and splitting

At the base, clean coefficients are integers (rationals with denominator one).
Recursively, clean values are denominator-one polynomials with clean
coefficients at rational-function or algebraic levels. Clean is a representation
predicate, not a claim that every field value is an algebraic integer.
Addition, negation and multiplication preserve clean representations before
optional reduction. Fractions outside this predicate are allowed.

Use signed pseudo-remainders with checked positive scaling and the shared
kernel's sign conventions. Reduction by a monic clean defining polynomial is
permitted when useful. Do not eagerly divide by a non-monic defining
polynomial or make it monic merely to store every element below its degree.
Local gcd/field computations may invert coefficients when required; do not
replace persistent clean definitions with their monic versions. Clear denominators for root/query work with nonvanishing and
sign evidence. A root-set-preserving negative scalar still changes query or
derivative signs and needs the corresponding correction. Positive-scaled
pseudo-remainders preserve signs at roots, not literal values; arithmetic
transport must carry the full identity including the scale.

For a checked inverse of `q(α)`:

1. Decide `q(α) ≠ 0` by total sign determination. For the total field inverse,
   return zero when this test is false; the checked nonzero inverse returns
   `none`. Some other root of `p` making `q` nonzero is irrelevant.
   If the remainder `r = b·X + a` of `q` modulo `p` is linear and
   pseudo-division `bⁿ·p = Q·r + c` leaves a nonzero constant `c`, return
   `−Q(α)/c` after one checked scalar inversion; this is a pseudo-Bézout
   identity with `h = p`. Steps 2–4 are skipped and this result replaces the
   extended gcd of step 5, whose certificate, that the product with the
   original operand is one, is still required.
2. Otherwise compute the one-sided extended gcd `A*q+B*p=c` against `p` first,
   using the predecessor field operations. If `c` is a nonzero constant, keep
   `h=p` without dividing: this is the pseudo-Bézout identity of step 5, steps
   3–4 are skipped and `A(α)/c` is returned after the certificate of step 5.
   Only when this gcd is nonconstant, compute `g=gcd(p,q)` and split; the
   executable inverse splits locally, computing `h` and the extended gcd of
   step 5 in the original context, and steps 3–4 apply only when the split is
   persisted. Since
   `g | q`, `g(α) ≠ 0`. With `degree g>0`, set `h=p/g` by exact division, retain
   `p=g*h`, and prove `h(α)=0`, `h` squarefree and `gcd(h,q)=1`. Squarefreeness
   of `p` is essential to the last claim. Consume the validated descriptor’s
   executable witness that their computed gcd is a nonzero constant
   (or that its monic associate equals one under interpretation);
   core derivative/divisibility identities derive coprimality of `h` and `q`
   from it. A semantic squarefree assertion without this bridge is insufficient.
3. Re-encode the same root for `h` using **derivatives of h** via
   `SignDet.reencode`. Retain the old descriptor and joint selection
   evidence; copying the old Thom vector is invalid. A root-free old interval
   remains root-free for the factor, or the whole line can be used.
4. Transport every live element, coefficient, descriptor and downstream
   algebraic level, including cached signs and domain guards, in predecessor
   order. Prove embeddings commute with interpretation and preserve root
   identity, equality and order. Changed literals require certificate transport or recomputation. Construct
   the new immutable context and all requested transports together; old
   handles remain valid in their original context.
5. After a split, compute the extended gcd `A*q+B*h=1` and return `A(α)`. A pseudo-xgcd result
   `A*q+B*h=c`, `c≠0`, instead gives `A(α)/c` after checked scalar inversion.
   Certify the product with the original operand is one.

A nontrivial split has `1 ≤ degree h < degree p`; for a fixed level initially
of degree `d`, at most `d-1` persistent nontrivial splits occur. For a fixed
tower the bound is the sum of those bounds, not a bound over future appended
levels. One squarefree split removes every common factor needed for this
inverse. Pure quotient inversion may compute a temporary `h,A` and return the
polynomial `A` interpreted at the original `α`, with scalar adjustment when
needed. It need not mutate the quotient's context. Prove recomputed and
persisted splits give equal values; persistence is an optimization, not a
prerequisite for field laws.

## Characteristic-zero Yun decomposition

`Yun.decompose (f : DensePoly K)` is total new infrastructure owned here,
under the ordinary ordered-field hypotheses above (hence characteristic zero).
Both its termination and correctness require this hypothesis; a bare
`Lean.Grind.Field K` is insufficient. Use the existing exact field gcd,
derivative and division routines; prove each
claimed exact division from the recurrence invariants.

Its output is either `zero`, exactly when `F=0`, or a nonzero scalar
`u` and factors `(fᵢ,mᵢ)` with distinct positive multiplicities, nonconstant
squarefree factors, pairwise coprimality, and

```text
F = u * ∏ᵢ fᵢ ^ mᵢ,      ∑ᵢ mᵢ * degree(fᵢ) = degree(F).
```

Nonzero constants have the empty factor list and `u=F`. Multiplicity is in the
original polynomial, not the squarefree part. Normalization may use monic
working factors or clean scalar multiples; record all units in the product
identity and never force stored tower definitions monic.

One required algorithm is Yun's recurrence. For positive-degree `F`, set
`a=gcd(F,F')`, `v=F/a`, `w=F'/a`, `i=1`. While `v` is nonconstant, compute
`t=w-v'`, the monic `z=gcd(v,t)`, emit `(z,i)` when nonconstant, and set
`v=v/z`, `w=t/z`, `i=i+1`. All divisions are exact by the invariants. Units
are accumulated into `u`; using the monic `z` convention gives `u=lc(F)`.
The invariant identifies the remaining factors of multiplicity at least `i`;
in characteristic zero the loop finishes within `degree F` iterations, even
when an iteration emits no factor and `degree v` stays unchanged. A decreasing
remaining-multiplicity weight supplies the proof; gcd subloops separately
use semantic degree descent. Do not claim strict degree descent of `v` on
every iteration. Positive characteristic is outside this contract.

An optional result replay verifies product, multiplicities, scalar, degrees,
squarefreeness and pairwise gcd witnesses. Product equality alone cannot
certify multiplicities or completeness. False identities are rejected; ordinary
Yun arithmetic does not return a certificate at each operation.

## Root isolation and termination

`roots (f : DensePoly (Element ctx))` returns a complete `RootSet`: `all` exactly for a
semantically zero polynomial, or a finite strictly increasing list of distinct
selected roots with positive multiplicities in `F`. Constants other than zero
give the empty finite list. `all` carries no finite multiplicities and must
never be converted silently to an empty list. A root entry carries its
extension context and embedding of the input coefficients. List comparisons
use compatible extensions; callers can request one common context.

Use exact degree/equality and Yun decomposition. Remove
zero roots by checked powers of `X`, remembering their multiplicity; zero is
emitted once. For each remaining squarefree factor `p`:

1. Try a finite list of strict dyadic root bounds. With `n=degree p`,
   try `B=2^j` for `1≤j≤2*(n+1)`. An optional total height estimator may
   supply one additional candidate; the executable uses the coefficient
   height `B=2+Σ_{i<n}|aᵢ|`, which passes whenever `|aₙ|≥1`
   (`Bounds.find?_isSome` in the companion). Check `B>1` and
   `|aᵢ| < (B-1)*|aₙ|` for every `i<n` using exact coefficient order.
   This strict Cauchy test avoids coefficient inversion solely for the bound.
   If no candidate passes, continue on `(-∞,+∞)`. Each comparison is total;
   no search for a finite Archimedean bound is required.
2. On a certified `(-B,B)`, use root counts for at most `2*(n+1)` bisection
   nodes as an internal fast-path policy. Keep count-one descriptors and
   retain every interval still containing multiple roots for fallback.
   A finite bound does not imply dyadic separation: `(X-ε)*(X-2ε)` has two
   roots within `(0,1)` which no rational dyadic cut between them separates.
3. If a split point is a root, emit it once, remove its linear factor with
   exact-division evidence from the active squarefree polynomial, and
   transport pending descriptors/counts to the deflated polynomial. The
   remaining open subinterval endpoints are then root-free. Previously
   emitted roots are excluded explicitly; their original multiplicities
   are retained. Never pass a root endpoint to the open Sturm query.
4. Run `SignDet.roots` with **all derivatives** on every unresolved
   interval, using the proved root-domain invariant to eliminate its `Option`
   guard. This applies regardless of whether a finite bound was obtained. With no
   bound, run it on the whole line. Complete BKR support and Thom injectivity
   give one descriptor per root without a rational separator.
5. Merge factor lists using coefficient differences for pairs of monic linear
   heads, shared Thom order for complete encodings of the same head,
   finite separating endpoints, then certified joint descriptor comparison.
   Restore zero
   and multiplicities, and certify order, disjointness and coverage.
   Pairwise coprimality prevents factor lists from sharing roots; a duplicate
   after certified decomposition indicates failed producer evidence.

For two selected heads `X + c` and `X + d`, their roots are `-c` and `-d`,
so comparison uses one coefficient-sign query on `d - c`. The executable
checks literal size two and leading coefficient one on both heads. It retains
the original descriptors and root payloads. When only one selected head is
`X + c`, its root is the exact point `0 - c`, and the pair is compared as that
point against the other selected root by the mixed point/selected policy below.
Other pairs first use the shared Thom comparison when both have full
derivative encodings of the same literal head. The applicability check
retains head equality and every derivative slot.
Otherwise, finite endpoints determine strict order when the sign of one upper
endpoint minus the other lower endpoint is -1 or 0. Descriptor intervals are
open, so a shared endpoint also gives strict order. Invalid signs do not pass
this shortcut. Pairs without such finite separating endpoints keep the
common-product comparison.
Mixed point/selected pairs first test the finite descriptor endpoints: when the
sign of the point minus the lower endpoint is -1 or 0, the selected root is
greater; otherwise, when the sign of the upper endpoint minus the point is -1
or 0, it is smaller. An endpoint test with any other sign, including an invalid
one, does not decide order. Pairs not decided by an endpoint keep the
selected-sign producer, whose invalid coefficient signs remain diagnostics.

These internal finite policies may be replaced with equivalent deterministic
ones preserving coverage. They do not expose a user threshold and cannot
return a partial list. BKR completes every remaining interval, including the
whole line when a finite rational bound is unavailable. Root isolation may
extend the coefficient tower; it does not assert all roots lie in that field.

Termination is proved by tower induction for coefficient decisions, degree
for Euclidean loops, remaining multiplicity for Yun, the explicit finite
bound/bisection counts, and finite derivative/BKR recursion. It is not justified
by existence of roots alone. Transcendental coefficient sign uses the separate
ordered-fn accessibility proof from caller approximation laws. Algebraic
inversion calls only predecessor arithmetic plus sign determination over the
predecessor; it never invokes inverse recursively at its own level. Persistent
splits decrease the stored defining degree. These give structural or internally size-bounded executable recursion, with
adequacy proved under interpretation as in the shared execution contract.
There is no global fuel search, `partial` or classical runtime choice.

## Public operations and validity

| Operation | Result |
| --- | --- |
| `RealContext.constant`, `Context.infinitesimal` | Staged extension, with predecessor embedding: `RealContext.constant` adds the caller's registered real constant (an existing registry entry) over a predecessor that carries coefficient approximations, taking the search-progress proofs as typed premises; the companion `RealContext.register` derives those proofs from `Real.Valid`. `Context.infinitesimal` adds an infinitesimal; over `ℚ`, `Context.infinitesimalRat` returns the same context at the `RationalFn.instFieldRat` instance, whose compiled field operations use the modular `ℤ[x]` gcd. |
| `Context.adjoin ctx d` | Algebraic context and generator from finite selected-root descriptor data; semantic validity preservation is a companion theorem. |
| `Element ctx` | Executable representatives with canonical zero, structural equality, ordinary total operations and semantic sign/equality tests. The companion constructs the semantic quotient `Value ctx`. |
| `Element.add`, `neg`, `mul`, `inv`, `sign`, `compare`, `equal` | Ordinary total operations in the fixed context; `inv 0=0`. |
| `Element.inv?` | Convenience `Option` inverse, `none` exactly when the input is zero. |
| `Context.transport?`, `Context.enlarge`, `Context.enlargeFrame?` | `Context.transport? conversion frame` carries a submitted live frame of values, polynomials and root descriptors into the target of a returned conversion, revalidating each descriptor there. `Context.enlarge context (h : context.enlarge?.isSome = true)` returns the checked enlargement; `Context.enlarge?_exists` and `Context.enlarge?_isSome` discharge the precondition for every staged base with a sign-compatible ordered-field interpretation. `Context.enlargeFrame?` enlarges and transports one submitted frame and succeeds under the same hypothesis (`Context.enlargeFrame?_exists`); given also a model of the old tower, `Context.enlarge_spec` and `Context.enlargeFrame?_success` preserve its values in the infinitesimal extension. Discovery of the live DAG beyond the submitted frame is not provided. |
| `Tower.Split.build?`, `Split.inclusion` | `Split.build? first descriptor later p frame` persists the split of `descriptor` for the operand representative `p`: it re-encodes the selected root by `Split.cofactor p`, rebuilds the supplied suffix `later` and transports the submitted frame, returning `none` on a constant gcd or a failed re-encoding, reconstruction or revalidation. `Split.inclusion` maps every value and polynomial of the old final context into the new one. Available but unconsumed; see "Validated construction, packing and persistent refinement". |
| `Yun.decompose`, `roots` | Total decomposition or complete ordered root set, with correctness and validity preservation under interpretation. |
| `Sample.section`, `Sample.sector` | Validated section samples, and checked sector samples (`none` for a non-adjacent request), with the finite-sign contract below. |
| `certify`, `Replay.check` (remaining; no declaration has these names) | A uniform result certificate for queries, BKR tables, selected roots, splitting, root lists or samples, with Boolean validation of supplied finite data. The per-kind checkers that exist are listed in the companion's [literal certificate validation](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#literal-certificate-validation) table. |

Raw syntax readers and mathematical domain validators may return `Option`:
invalid descriptors, stage order or incompatible references are rejected. A
registry lookup retrieves the caller's already supplied oracle and proof
premises; a reader cannot decide convergence or relative transcendence.
Algebraic context reading is computational and does not require quotient-law
proofs. The companion proves the checks and resulting interpretations sound.
Compatibility checks concern the declared context embeddings, not arbitrary
equality of unrelated oracle descriptions. Total
field operations operate on the validated carrier and do not carry those
failures. Mathematical invalidity, malformed replay and an optional bounded
approximation attempt are distinct boundary concerns, not a replacement
coefficient-result framework. Canonical-zero storage determines polynomial
zero/degree decisions, including cancellation in different representations.

Certificates are produced for mathematical results needed by consumers.
A checker validates their polynomial identities, scales, endpoint and
coefficient sign facts, and table/selection equations. It does not rerun root
isolation or BKR production for the supplied evidence under check. Coefficient facts are checked using the ordinary
exact operations. Compiled acceptance is not a kernel proof; discharging
coefficient facts by supplied kernel proofs at a tactic boundary belongs to the
companion's experimental, deferred
[automatic kernel-proof generation](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#automatic-kernel-proof-generation-experimental-deferred)
contract. No arithmetic operation must return a proof trace. Nested proof dependencies are child-before-parent;
finite DAG checks reject cycles, stale references and malformed encodings.

## Total forms and fallbacks

Each total wrapper of a checked operation is classified under
[design principle 8](../../SPEC/design-principles.md). All are
`unreachable-by-pipeline-invariant`, except for the two companion readers
classified at the end of this section. The
invariant column states the inputs that the public pipeline passes to the
total form. Several total forms are also public declarations that accept
arbitrary input (`Tower.RootSet.ofOutput` and `Trivial.Rational.output` accept
`.error` directly, and the `*Text!` readers accept any string). A direct call
outside the stated invariant can reach the fallback. Its value carries no
meaning, and the checked form (`Roots.Output` itself, `Context.roots?`, the
`Except` readers) is the API for such input.

The coefficient-law invariant: the coefficient sign agrees with a
zero-reflecting interpretation into an ordered real closed field that preserves
`1`, `+`, `-`, `*`, negation, inverse, division and `NatCast`. The generic
root operations `Roots.roots` and `Roots.Policy.roots` accept any
`sign : E → Int` and are not total forms: a producer failure is returned as
`Roots.Output.error`, which `Roots.roots_success` and
`Roots.Policy.roots_success` exclude under the coefficient laws. (Over `Rat`
with `sign x = 2` for `x ≠ 0`, `X - 1` fails the endpoint-order check and
returns `.error`.) The consumers that convert `Roots.Output` call them with a
lawful sign:
- `Tower.RootSet.ofOutput`, used by `Tower.Context.roots` and
  `Tower.Context.rootsWith`, receives the context sign, lawful under a
  `Tower.Model` of the context that the caller supplies. `Tower.Context.roots?`
  and `Tower.Context.rootsWith?` apply it only to a successful checked result,
  which `Roots.roots?_ne_error` and `Roots.Policy.roots?_ne_error` show is never
  `.error`, with no model premise;
- `Trivial.Rational.output` receives `Sturm.orderSign` over `Rat`;
- `NumberField.roots` passes `signField` (`signField_spec`) and returns the
  `Roots.Output` itself.

The tower invariant: the context has a `Tower.Model`, supplied separately by
the caller. Given a target base `Realization` and a `Tower.Model` of that base
(a realization furnishes one through `Chain.Ordered.towerModel`),
`Context.model?_isSome` gives a model for every context whose base constants
are a subsequence of the target's and whose infinitesimal depth is at most the
target's.

| Total form | Fallback | Success theorem | Invariant |
| --- | --- | --- | --- |
| `Tower.RootSet.ofOutput` | `panic!`, `.all` on `.error` | `Roots.roots_success`, `Roots.Policy.roots_success` at the model's laws, with `roots?_ne_error` | the input is the output of `Roots.roots` or `Roots.Policy.roots` at the parent's sign, as in `Context.roots` and `Context.rootsWith`, and the parent has a `Tower.Model`; or a successful checked result, as in `Context.roots?` and `Context.rootsWith?` |
| `Trivial.Rational.output` | `panic!`, `.all` on `.error` | `Roots.roots_success` at the rational interpretation, with `roots?_ne_error` | the input is the output of `Roots.roots` at `Sturm.orderSign`, as in `Trivial.Rational.roots` |
| `Algebraic.Context.signQuery` | `0` on a producer error | `Context.buildSigns_ne_error` with `Context.buildSigns_eq` | predecessor sign agrees with a zero-reflecting interpretation into an ordered real closed field preserving `1`, `+`, `-`, `*`, `NatCast`, negation and inverse |
| `Tower.Root.compare` | `panic!`, `.eq` | `Root.compare?_correct` | a `Tower.Model` of the parent |
| `Tower.Context.collect` | `panic!`, empty collection | `Context.collect_success` | a `Tower.Model` of the parent |
| `Region.sample` (`.between`) | `headD 0` for each endpoint | `Context.collect_success`, `Context.collect_sources`, `Collection.Model.values` | a `Tower.Model` of the parent |
| `Root.toCanonical` (rational) | `panicWith 0` | `Root.canonical?_isSome` | a validated rational descriptor (the type's invariant) |
| `Trivial.Map.canonical` | `panicWith 0` | `Map.Model.canonical?_isSome` | `source.Model original` for an interpretation `original : Tower.Model parent ℝ`: the cached conversion agrees with that interpretation |
| `Tower.ReprFormat.unwrap` (`*Text!` readers) | `panicWith` a base element or polynomial, `.point 0`, `.all` | `Root.repr_roundtrip`, `RootSet.repr_roundtrip` (indexed readers, original parent); `PackedElement.repr_roundtrip`, `PackedPolynomial.repr_roundtrip`, `PackedRoot.repr_roundtrip`, `PackedRootSet.repr_roundtrip` (`Catalog.ofBase catalog` with `catalog.read base.signature = some base`, where `base : BaseContext.PackedContext` is the packed object's `context.origin.base`, or `parent.origin.base` for roots and root sets) | text written by `writeText` and read under those premises |

In `Region.sample`, collection success and `Context.collect_sources`
give a collection whose two values are the endpoints in source order, so
neither default is read. The `!` readers accept any string; restricting them
to generated reconstruction expressions is the calling convention, and
untrusted text uses the `Except` readers.

The evidence-lookup operations `Element.pack`, `Element.replayPack`,
`Element.replaySign` and `Element.replayInverse` take a reachable branch when a
record is missing. (`Element.pack` reaches it only for a nonconstant retained
remainder; a constant one uses the predecessor sign directly.
`Element.replayInverse` returns `0` for canonical zero before looking up an
inverse record.) That branch is not a fallback value: it returns the native
result through an opaque wrapper (`Element.missing`, `Element.missingPacking`,
`Element.missingSign`, `Element.missingInverse`) whose value is proved equal to it, and
`Element.pack_eq`, `Element.replayPack_eq`, `Element.replaySign_eq` and
`Element.replayInverse_eq` show each operation equals the native one. In
ordinary-kernel evaluation the opaque wrapper blocks reduction, and kernel
assembly (`KernelReplay`) reads the stuck application as a request for the
missing evidence.

Two companion readers are `audited-emergency-value`; their default is an
exact value on every audited path. `KernelReplay.NativeValues.restoreValue`
returns `0` when `Element.restore?` fails. Its only call site, the native
packet producer (`NativeValues.prepare`), passes the stored polynomial and sign
of an existing element, so `restore?` fails exactly at canonical zero, and
`restoreValue_eq` proves that the result is the original element.
`CoefficientMap.map` reads a subring interpretation and returns `0` outside its
domain. Preservation theorems take membership premises and use `map_mem`, so
they never read the default. `comap_map` and `comp_map` rely on the shared
zero default, which composes because every interpretation maps zero to zero.
Its call sites without a membership guard are the coefficientwise and
endpoint lifts: `CoefficientMap.polynomial`, `Endpoint.substitute` and the
certificate substitutions built on them (`SignedRemainderChain.substitute`
with its initial, step and terminal parts, and the Tarski certificate, replay
node and raw descriptor substitutions). There a coefficient or finite endpoint
outside the domain reads as `0`; `polynomial_coeff` states this
coefficientwise. Results that interpret substituted data take
domain-membership premises for its coefficients and endpoints, for example the
`model.domain` premises in `AlgebraicEvaluation` and the endpoint premise of
`Endpoint.signAt_map`.

`Specialize.mapFraction` returns `0` when the substituted denominator
vanishes. That branch is `unreachable-by-pipeline-invariant`:
`Specialize.polynomial_den_ne_zero` excludes it for every input and parameter,
because the stored denominator is monic.

The classification covers total forms of checked operations. Three other
kinds of defaulted read are not total forms.
- An indexed read (`getD`, `headD`) whose index is bounded by the same
  collection's size inside a quantifier or index range, as in the step premises
  of `PackingQuery`, `TransportQuery` and `TransportClosedQuery` and in
  `Transport.Inventory.chain`. The default is never read. The recurrence
  premises of `PackingQuery` and `TransportQuery` bound `i` by
  `cert.steps.size` and read `cert.chain` at `i`, `i + 1` and `i + 2`. These
  reads stay in range because `SignedRemainderChain.check` requires
  `cert.steps.size + 2 = cert.chain.size` for an accepted chain with more than
  one entry, and an accepted singleton chain has no steps.
- The `initial` premises of `PackingQuery` and `TransportQuery`, which read
  `cert.chain.getD 1 0` without a size bound. For a singleton chain, which
  `SignedRemainderChain.check` accepts, the read is `0`, and `0` is that
  chain's initial remainder. `Transport.chain_entry` shows the read commutes
  with interpretation whether or not the index is present.
- Reads in the companion's metaprograms (`KernelReplay`, the `Native*` and
  `Finite*` elaborators). An out-of-range `[i]!` there emits a panic
  diagnostic and returns the `Inhabited` default. At worst a default read makes
  a tactic fail or take another path; every proof it produces is still checked
  by the elaborator and the kernel.

## Shared samples and base enlargement

The shared interface for [#10301](https://github.com/kim-em/hex-dev/issues/10301)
and [#10303](https://github.com/kim-em/hex-dev/issues/10303) is owned here.
It exposes opaque contexts and embeddings, ordered root lists with
multiplicities, root identity/comparison, polynomial sign at roots, and section
and sector samples with replay. Consumers use hex-sign-det descriptors through
this interface; hex-sign-det does not own tower enlargement or cell samples.

A section request gives a valid descriptor. A sector request gives ordered
adjacent boundaries `a<b` (possibly infinite), a finite polynomial family `Q`,
and evidence that no nonzero member of `Q` has a root in `(a,b)`. Zero
polynomials are allowed and have constant zero sign. Supply boundary order
and completeness of the boundary root list, not just two chosen roots.
A complete family partition may construct this evidence itself; checked
boundary requests must still reject non-adjacent pairs. An indexed interface
may additionally select sectors from that validated complete partition.
The result includes the sample context, input embedding, strict membership
and signs of every member of `Q` at the sample. A midpoint in a context containing the two boundary roots
handles bounded sectors; `a+1`, `b-1` and `0` handle rays and the whole
line. Dyadic samples are an optional Archimedean backend, not a generic
separation requirement. Order and deduplicate the original root handles
before building sample contexts. A section reuses its root context, a ray
uses one boundary, and a bounded sample collects only its two boundaries.
Each result retains its own input embedding; cell coverage and sign invariance
are interpreted in a common ambient field.
`Sample.family` and its `Region` samples, including the checked `Sample.sector`,
follow this per-sample policy. `Sample.partition` is a separate convenience that
orders and deduplicates the root handles and gathers them into one shared
context; `Partition.sections` and `Partition.sectors` sample every section and
sector in that context, and `Partition.sector?` and `sectorBetween?` compute only
the selected sample there. Its samples share that context's input embedding
rather than collecting only their own boundaries.

An infinitesimal backend may use `r+ε` or `±1/ε`. After algebraics exist,
`Context.enlarge` rebuilds the infinitesimal base before those levels,
then transports each selected root in order into a compatible real closure
of the enlarged base. For the companion model, if `R` is the old algebraic
real closure of `B`, form the ordered rational-function field `R(δ)` with
`δ` infinitesimal relative to all of `R`, and apply the same ordered
real-closure existence theorem to obtain `R'`. Old interpretations embed
literally through `R → R(δ) → R'`; no unlisted uniqueness-of-real-closure
theorem is assumed. Since `R/B` is algebraic, `R'/B(δ)` is algebraic too.
Computationally reconstruct the staged base `B(δ)` and revalidate transported
root descriptors/certificates in predecessor order.

The finite live-request API is `Tower.Live.Request`: every frame retains
its immutable owner, values, polynomials and checked descriptors. A selected
root request retains its predecessor descriptor and actual cached child
generator. `Request.gather?` gathers owner ancestry before mapping operands,
and `Collection.enlarge?` rebuilds that shared ancestry once and transports
the current frames through the previous target map when its zero check
passes, with a full original-request transport fallback otherwise. Semantic
inclusions preserve zero. Both branches refresh every
descriptor while retaining the original producer certificate. The returned
enlargement retains the old target map,
the original owner maps and a collection ready for successive enlargement.

`Tower.Live.Collection.preserve_twice` relates every returned frame to its
initial gathered frame through the composition of the two actual infinitesimal
inclusions, preserving requested values, all polynomial coefficients and
selected descriptor roots under the same returned canonical models.


Ordinary-real specialization of an enlarged collection chooses one new reader
for all requested original and fresh operands. It preserves the finite native
sign constraints and prescribed provider coefficients through the retained
inclusions. It does not extend an earlier chosen ordinary reader: consumers
must include their previous computed operands when requesting specialization.
Assembly of a complete interleaved replay into these inventories belongs to
the companion's experimental, deferred
[automatic kernel-proof generation](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#automatic-kernel-proof-generation-experimental-deferred)
contract.


Enlargement preserves embeddings, root identity and all previous comparisons,
and returns a new context; appending an infinitesimal after an algebraic
level is invalid. Prove the stage order agrees with this stronger model:
every positive element of a finite ordered algebraic extension has a smaller
positive bound from the old base, so being infinitesimal relative to that
base also makes `δ` smaller than all those algebraic positives. Algebraicity
and preservation of order are hypotheses; the stage tag alone is no proof.

To export a sample as evidence about ordinary reals, require a separate
finite-sign realization contract. For a real-embedded coefficient field `K`,
real boundaries `a<b`, finite `Q ⊂ K[X]`, and a sample `s` in an ordered
extension preserving these data, `Realization.check` (remaining; no declaration
has this name) must establish

```text
∃ x : ℝ, a < x ∧ x < b ∧ ∀ q ∈ Q, sign(q.map(ι).eval(x)) = sign(q(s)).
```

Omit the corresponding inequality at an infinite endpoint. This theorem is
about a fixed finite family in its intended cell, not an embedding of a
non-Archimedean field into `ℝ`. For `r+ε`, replay the first nonzero Taylor
coefficient for each polynomial at `r` and obtain a common positive real
neighborhood; handle identically zero polynomials separately. For `±1/ε`,
leading signs and a common real root bound yield a real tail. Include the
finite boundary inequalities among the obligations. A real midpoint/ray sample
has direct membership evidence. For a region of a checked family over a parent
with a model in a real closed field, `Tower.Sample.Family.cell_signs` (in the
companion) gives the sample's recorded signs at every point of the region in
that model, and `Tower.Sample.Region.sample_correct` gives membership and
agreement of cell interpretations for an ordered region. For a checked sector
over a parent with a model in `ℝ`, `Tower.Sample.Family.region_signs` and
`Cell.contains_correct` give an actual real witness by interpreting the sample in
the returned conversion model. The general contract above remains.

Nested algebraic infinitesimal samples require simultaneous realization of
all parameter equations, selected-root conditions, nonzero guards and signs
used by the consumer. `HexRealClosureTheory` owns the following new local
specialization lemmas, consuming ordered-fn's lowest-coefficient sign rule
and sturm/sign-det correspondence; no abstract transfer or model-completeness
theorem is silently imported.

Query specialization (in the companion, `TarskiCertificate.specialize_near` for
acceptance with the same integer and `Tarski.check_rootSum` for the equation, the
right-hand side under a compatible real closed interpretation of `F(ε)`): let
`F` embed as an ordered subfield of `ℝ`, let `ε` be
positive infinitesimal over `F`, and let `p,f,I` over `F(ε)` have a valid
finite Tarski replay `Γ`. Then there exists `η>0` such that, for every real
`0<t<η`, all denominators and domain guards in `Γ` remain valid on replacing
`ε` by `t`, and

```text
TaQ(f_t,p_t;I_t) = TaQ(f,p;I).
```

Include endpoint order/nonroot, squarefreeness witnesses, nonzero leading
coefficients and every scale sign in the finite obligations. Prove this by preserving the signs of the
finitely many nonzero rational functions in the replay, using their lowest
nonzero coefficients, and then applying shared query soundness. Exact zero
identities specialize identically; coefficient representation domains are
retained. The same argument on every query in a finite BKR replay preserves
its complete table, selected-root counts and Thom conditions
(`SignDet.Replay.table_near` for table acceptance and counts,
`SignDet.Descriptor.specialize_near` for descriptor evidence, and
`Specialize.selected_root_near` for selected roots with checked `SelectedSigns`).

`Sample.specialize` (remaining; no declaration has this name) extends this to a
finite selected-root tower and replay
DAG: after specializing its coefficient obligations, the next algebraic level
has a real root satisfying the prescribed descriptor and **all** required
signs, by the preserved joint table's positive count. Choose that root and
continue in predecessor order. For nested infinitesimals, first collect the
finite lower-level coefficient-sign obligations recursively. Realize those
obligations before choosing the next small positive parameter; the permitted
neighborhood may depend on all earlier choices. If `Φ` is the finite
conjunction of recorded equations, descriptor constraints, guards, cell
inequalities and consumer signs over the real-embedded base, the theorem is

```text
ValidTowerReplay Γ ∧ Realizes model Γ
  → ∃ (t₁,…,tₙ : ℝ) (α₁,…,αₖ : ℝ),
      (∀ i, 0<tᵢ) ∧ Φ(t₁,…,tₙ,α₁,…,αₖ).
```

The hypotheses include the shared interpretation/checker laws and compatible
ambient embeddings. No claim preserves *all* infinitesimal inequalities at
once; only the finitely recorded constraints are specialized. This induction
and joint-table correspondence are local proof deliverables, not consequences
of IVT alone. The exporter must construct this finite evidence, or use the ordinary-point
backend with its direct membership and sign proof. A symbolic sample alone
can never discharge a real existential.

For coverings, implement a checked exporter to the existing
[literal integer-polynomial and isolated-parameter format](../../HexCoverings/SPEC/hex-coverings.md#literal-samples-and-checked-export),
with coefficient-sign replay and correspondence. Direct denotation-preserving
export to that format applies to rational-base algebraic samples. A sample
with an actual transcendental or infinitesimal coordinate has no such export.
Replacing it by a real algebraic sample requires separate finite-sign
realization plus checks of that replacement's cell and formula obligations;
it is not an equality-preserving export. General real-constant contexts need
a richer downstream certificate interface. These contracts supply producers
and proofs, not CAD projection, coverings search or a tactic.

## Compatible towers and headline theorems

Fix the transcendental/infinitesimal base and an ambient ordered real closed
algebraic extension. Compatible finite algebraic towers denote subfields of
that ambient field, with the same base embedding and selected-root choices.
Any finite collection has a common finite extension obtained by adjoining
its finitely many generators in the ambient field. Quotient the union of
presentations by equality in compatible extensions. Prove coherence of
transport and executable equality across these presentations.

Every union element is algebraic over the fixed base. A positive element's
square root and a root of any odd-degree polynomial over the union belong to
a further finite tower: the finitely many coefficients first lie in a common
tower, and the required ambient root is algebraic over it. Thus the union is
real closed and algebraic over the base. A single finite tower need not be
real closed. Enlarging the infinitesimal base changes this fixed-base union
and requires the explicit embeddings above.

Theorems, with the semantic parameters and coefficient laws above. Names are
in `Hex.RealClosure`, except `SignedRemainderChain` and `SignDet.Replay`, which
are in `Hex`; `Algebraic` is one level over an interpreted predecessor and
`Tower` the native towers. The unprefixed `Context.*`, `Catalog.*` and
`Serialized.*` serialization names are in `Hex.RealClosure.Tower`. The headline theorem, shared with the companion, is
`Tower.Context.roots_correct`: for any polynomial over a native context with a
lawful model, the producer succeeds, returns `all` exactly for the zero
polynomial, and otherwise returns strictly increasing roots that are exactly
the real roots in the ambient model, each with its multiplicity. The rows
below are its supporting clauses.

| Statement | Hypotheses and conclusion |
| --- | --- |
| `Algebraic.Element.denote_add`, `denote_mul`, `sign_spec`; the `Tower.Model` laws | Executable arithmetic/sign agrees with selected-root interpretation for every valid operand. |
| `Algebraic.Element.equal_spec`, `Algebraic.Element.toValue_equal`, `Tower.Model.equal_spec` | Executable zero sign of `a-b` iff denotations agree; lifted equality iff equality in `Value ctx`. |
| `Algebraic.Element.denote_inv`, `Algebraic.Element.cofactor_spec`, `Algebraic.Element.inv?_isNone` | Selected squarefree root and nonzero `q(α)` give `eval(inv q)*eval(q)=1`; total inversion maps zero to zero; the checked inverse is `none` exactly on zero. |
| `Root.Handle.packQAdjoin_checked`, `packQAdjoin?_isSome_iff`, `packQAdjoin?_eq_some_iff` | Fixed-field coordinates at the selected rational root pack to the same canonical real value; checked external generators are accepted exactly when equal to the selected generator, returning the proof-carrying packed result. |
| `NumberField.roots_success`, `roots_all`, `roots_spec`, `roots_sorted` | Complete roots over actual `QAdjoin` coordinates of a checked real generator succeed for every polynomial; the selected embedding reflects zero and gives exact root coverage, multiplicities and strict ordering. |
| `NumberField.present?_success`, `Presentation.generator_value`, `pack_value`, `pack_zero`, `pack_add`, `pack_mul`, `pack_inv`, `pack_sign` | Every checked real algebraic generator has a native context at its original selected embedding. Packing its original coordinates preserves value, zero and sign; the native difference between packed arithmetic results is zero. |
| `NumberField.Presentation.roots_success`, `roots_all`, `roots_spec`, `roots_sorted`, `family_coverage`, `family_sorted`, `cells_unique`, `region_signs`, `section_signs`, `sector_signs` | The shared tower producer succeeds for original number-field polynomials, with exact multiplicities and strict order. Its sample family has exactly the original nonzero polynomials' distinct real roots; each section and every point in a sector has the original complete sign vector. |
| `Tower.Serialized.parse_write`, `readBytes_write`, `Context.readText_write`, `readPolyText_write`, `Catalog.restoreElementText_write`, `restorePolynomialText_write`, `Context.readBytes_stale`, `readBytes_reject`, `readText_reject`, `readPolyBytes_reject`, `readPolyText_reject` | The shared actual JSON printer/parser retains the entire packet. Typed readers return the exact original native value or polynomial under the caller's lexical policy; catalog roundtrips retain an installed context. Full bindings retain provider versions, stages and selected-root frames, and stale bindings are rejected. |
| `Context.readGraph_data`, `readDescriptor_data`, `readFrame_adjoin` | The actual shared graph codec and checked frame reader reconstruct every original descriptor and its canonical native extension without caller graph-shape or parser-success assumptions. |
| `Catalog.reconstruct_origin`, `restoreElement_origin`, `restorePolynomial_origin` | Any native context and its values/polynomials reconstruct exactly from a base-only catalog containing the actual validated origin base, with no installed algebraic suffix. |
| `Context.readRoot_data`, `readRootSet_data`, `Catalog.restoreRoot_origin`, `restoreRootSet_origin` | Complete structured packets preserve root kinds, canonical descriptors/children, predecessor identity, positive multiplicities, literal order and `all`, including freshly reconstructed predecessors. |
| `Context.readRootBytes_write`, `readRootSetBytes_write`, `Catalog.restoreRootText_origin`, `restoreRootSetText_origin`, `restoreElementText_origin`, `restorePolynomialText_origin` | Shared byte/text readers return exact native roots, root sets, values and polynomials under the lexical policy and availability of the validated origin base. Stale predecessors are rejected by `Context.readRootBytes_stale` and `readRootSetBytes_stale`. |
| `Tower.Model.refine_value`, `refine_compare`, `refine_root`; `Tower.Context.enlarge?_preserves`, `enlarge?_ordered`, `enlarge?_hom`; `Tower.Context.transport?_success`, `transport?_sound`; `Tower.Conversion.Model.comp_target`; `Tower.Inclusion.Model.value`, `Inclusion.Model.compare` | A checked refinement, a revalidated later descriptor, a rebuilt suffix and a supplied inclusion preserve interpretations, selected roots and order; a composite conversion targets the composite model. Given a `Conversion.Model` into a real closed ordered field, transport of a submitted live frame succeeds, the interpreted values, interpreted polynomials and selected roots of the transported frame equal those of the submitted frame in order, and the conversion preserves native comparison of every pair of source values. |
| `Tower.Split.model`, `Split.build?_success`, `Split.build?_spec`, `Split.inv_equal`, `Split.value_inv`; `Tower.Inclusion.comp_value`, `Inclusion.identity_value`, `Live.Frame.transport?_comp` | `Split.model` is an `Inclusion.Model` of `Split.inclusion`, so `Inclusion.Model.value`, `polynomial`, `sign`, `equal` and `compare` hold for every value and polynomial of the old final context. `build?_success`: under a real-closed model, a split succeeds for an operand nonzero at the selected root whose cofactor has smaller degree than the defining polynomial. `build?_spec`: a successful split's head is that cofactor, of positive and strictly smaller degree, and every value, polynomial and root descriptor of the submitted frame keeps its interpretation. `inv_equal` and `value_inv`: transporting a local inverse equals inverting the transported value. Inclusion values compose and have identities; frame transport composes when the first transport succeeded and the second inclusion sends zero to zero. Descriptors outside both the supplied suffix and the submitted frame, and towers outside the suffix, are not transported. A packet with the old binding is rejected (`Context.read_stale`, `Context.readRoot_stale`); under the new binding `Context.read` checks only the binding and decodes a value packet, and a selected-root payload also needs `Context.readDescriptor` replay over the new predecessor and `Context.readFrame` canonical frame equality. Callers recompute any other evidence they need. |
| `Yun.decompose_sound` | Exact zero case or the stated product, unit, degree, squarefree and coprime properties. |
| `Tower.Context.roots_correct` (from `roots_all`, `roots_spec`, `roots_sorted`, `roots?_success`) | `all` iff `F=0`; finite results are strictly increasing, contain exactly all real roots in `R` and carry each root's exact positive multiplicity; the producer succeeds. |
| `_success` theorems (see the companion's "Complete roots and termination") | Under the premises each theorem states, the producer returns successfully on lawful fields; a spent bisection budget hands over to complete isolation. No finite-bound or rational-separation hypothesis is needed. |
| `Replay.check_sound`, `checks` (remaining; no declaration has these names; see the companion's [checking and proof-generation contracts](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#checking-and-proof-generation-contracts)) | Required with `certify` and `Replay.check`: accepted result literals imply their claims; certificates produced for valid results pass the checker under the corresponding coefficient-fact proofs. |
| `SignedRemainderChain.specialize_near`, `SignDet.Replay.specialize_near`, `SignDet.Replay.table_near`, `Specialize.exists_near`, `Specialize.realizeReplay` | Given an ordered embedding of the coefficient field into ℝ, accepted replay and its guards are preserved at small positive real parameters, and joint sign rows of positive count are realized at one such parameter; for count one, at each sufficiently small positive parameter exactly one root of the specialized polynomial in the specialized interval has that sign row; the root may vary with the parameter (`Specialize.realizeReplay`). |
| `Tower.Sample.Family.cell_signs`, `LocalSign.exists_right`, `exists_left`, `Tower.Sample.realizeReplay`, `Tower.Live.Collection.realizeClaims`, `Tower.Live.Nested.export?_isSome` | Each cell sample computes the family's signs at every original-model point of its cell; the `r±ε` signs of a finite family are realized jointly by one point of the adjacent cell; claims accepted by the nested checker over an actual gather hold at one ordinary reader, with optional extra packing records; over a compatible realized target base, the nested exporter succeeds exactly when every owner's claims hold. The last three theorems build with the unreleased `HexRealCoefficientsSamples` (source in `adapters/HexRealClosureTheory/`), not with the companion. |
| `Algebraic.Context.quotientField`, `quotientOrder`, `quotientOrdered`, `quotient_add`, `quotient_mul`, `quotient_inv`, `quotient_compare`; `Union.realClosed`, `Tower.Model.roots_iff_union` | Companion interpretation and zero reflection prove operation descent and field/order laws for the semantic quotient, then real-closedness of the compatible algebraic union. These are not executable-constructor premises. |
| `Trivial.compare_eq`, `Trivial.roots_eq`, the `Trivial.Map.Model.value_*` laws | Rational-base comparison, arithmetic, `all`, sorted roots and multiplicities agree with the independent real-algebraic path. |

## Imported foundations and local correspondence

Use the [family ownership table and pinned audit](../../SPEC/future-work.md#proof-ownership-and-public-surface)
at Mathlib revision `1cf325a0cf67aca2b04d76b5380ff6a9e410aefa`.
No planned foundational contract is an available theorem merely because it
has a name in a SPEC.

| Owner | Imported or locally proved obligation |
| --- | --- |
| Tau Ceti, consumed by this companion | **Additional requested foundation:** every linearly ordered field `K` has an ordered real closed field `R` and an order-preserving field embedding `ι : K →+* R`, with `R` algebraic over `ι(K)`. The pinned Tau Ceti supplies it as `TauCeti.RealClosure.exists_realClosure`. |
| Tau Ceti through real-roots/sturm companions | Polynomial IVT and Rolle; signed-remainder/Cauchy-index identity with common factors and infinite endpoints. Consume the shared kernel's soundness; do not reprove a second Sturm–Tarski foundation here. |
| Tau Ceti through sign-det companion | Thom injectivity/order, finite sign-count moment identities and count recovery with independently complete candidate support. The sign-det companion applies these within its support-preserving recursion; consume its complete descriptor and sign-table correspondence. |
| hex-ordered-fn-theory | Real evaluation under relative transcendence, sign soundness/progress conditional on caller approximation laws, Hahn-series infinitesimal embedding and ordered-field laws. An integer-exponent Hahn field is not real closed. |
| hex-real-roots-theory | Reuse `IsRealClosed ℝ` through `HexRealRootsTheory.RealClosed`, which re-exports Mathlib's instance from `Mathlib.FieldTheory.IsRealClosed.Real`. |
| hex-real-algebraic-theory | Existing rational-base real closed carrier; compose its arithmetic/order/root correspondence for the trivial path. |
| hex-real-closure-theory | Prove Yun correspondence, selected-root quotient and executable descent/equality, splitting and context transport, termination laws, ordered complete root lists, query specialization, `Sample.specialize` and finite-sign realization, and the compatible union relative to the supplied ambient model. The union's real-closedness is Tau Ceti's `algebraicClosure.isRealClosed`. |

Computational proofs cover literal identities, finite control flow and
degree invariants, checker composition and conditional laws. Companion proofs
connect these to mathematical roots and discharge the semantic law packages.
No unproved core theorem is imported across the boundary as a proof; follow
[the proof-debt rule](../../SPEC/design-principles.md#proof-debt-does-not-cross-the-layer-boundary).
No axiom or new trusted external arithmetic/oracle boundary is introduced.

## Exploration and downstream integration

Provide staged exploration with caller-registered computable real constants,
infinitesimals, arithmetic, checked inversion, comparison and polynomial
`roots`. A constant registration supplies its approximation procedure and
replayable soundness evidence; total operations additionally require the
specified effective progress and relative-transcendence laws. No particular
analytic constant or approximation algorithm is built in.

For example, a caller supplying certified procedures for `π,e` may make
bounded sign attempts on registered expressions and certify `π<4` and `e>2`.
With the total-field hypotheses they may adjoin `ε` and selected positive
roots of `X²-ε`. These named-constant demonstrations are conditional examples,
not provider implementation or proof obligations of this family. The
infinitesimal examples also run over `ℚ`: demonstrate `0<ε<sqrt(ε)<1`,
`1/ε>n` for fixed integers, and a second infinitesimal smaller than every fixed
positive power of the first. Adding it after selecting a square root exercises
enlargement and root transport. Examples are planned `#eval` demonstrations,
not nonstandard-analysis tactics.

Total modes for `π` and `e` are explicitly conditional: the pin lacks their
individual transcendence theorems, and even both separately would not justify
transcendence of the second over the field generated by the first. Bounded
certified signs need no algebraic-independence assumption. Retain all original
divisor guards in optional expression-level attempts; an unresolved relation
returns no sign. These attempts cannot be used as a tower coefficient field.
The caller supplies the new constant approximation and laws; ordered-fn derives
the coefficient approximation procedure for subsequent real extensions. The
family proves composition from those contracts; it does not implement or prove
analytic approximation providers. An adapter to an interval library would be
separate future work and is not a dependency or deliverable here.

`Repr` emits direct-value reconstruction expressions containing the context
DAG, named constant provider/version registrations, infinitesimal order,
polynomial coefficients, root intervals and indexed Thom signs. Packed objects
use the caller's validated `catalog` binding through `Tower.Catalog.restore*Text!`.
An indexed `Root parent` or `RootSet parent` uses `Tower.Context.read*Text!`
and the caller's original `parent` binding, preserving its dependent type.
The expressions return the represented value directly. Their wrappers unwrap
the existing checked reader and report an error on invalid reconstruction;
untrusted external data uses the corresponding `Except String` reader.
The catalog supplies validated provider progress proofs, while the parent
supplies its existing checked stages. Neither is manufactured from serialized
names. Readers bind all dependencies and reject changed registrations or
stale references. Generated expressions parse their trusted printed packet
without an external-input lexical cap, then invoke the same structured
context and value checkers. `repr_roundtrip` proves reader success and exact
reconstruction without a lexical-acceptance or parser-success premise.
Indexed objects use their original
parent; packed objects reconstruct their entire algebraic suffix from an
available validated origin base in a base-only catalog. `reprPrec_eq`
identifies the standard formatter with the proved expression string; compiled
conformance re-elaborates its actual Lean syntax and string literals.
Compiled checks include registered real prefixes after algebraic suffix
enlargement, with observable signs after reconstruction. The underlying checked
readers reject missing and changed-version catalogs, including a populated
catalog holding another version. Joint ordinary-real realization has its
separate finite-sign contract.

The `TowerBytes` and `RootBytes` JSON packet interfaces are
separate from checked reconstruction-code `Repr`. They use the shared printer/parser
and the caller's lexical policy. Full root packets bind the original
predecessor and retain point/selected kinds, canonical defining descriptors
and replay graphs; complete root-set packets retain positive multiplicities,
literal entry order and the universal `all` case. Root tags 0/1 and root-set
tags 2/3 are disjoint, so their typed readers reject one another's packets. The reader validates each
selected descriptor in its reconstructed predecessor. A root-set packet does
not independently claim completeness or strict ordering for a polynomial:
those properties belong to the original producer and its correspondence laws.

Fresh reconstruction retains the original native context, root or root set
from a base-only catalog containing its actual validated base, with no
installed algebraic suffix or parser-success premise. The base
availability premise retains caller progress proofs for registered providers;
a printed name cannot manufacture those proofs. Lexical limits bound input
bytes, nesting and integer digits, not subsequent mathematical replay costs.
`TowerRepr` supplies the checked reconstruction code and `repr_roundtrip`
contract. Its total string printer and checked reader are proved in the ordinary
kernel. Actual `reprStr` rendering and Lean string-literal decoding cross the
standard formatter/elaborator boundary and are checked by compiled reconstruction
programs; no generic kernel inverse theorem for those boundaries is claimed. Decimal display is not a reconstruction format. A conditional
total mode reuses its law package rather than serializing proofs of
transcendence as runtime data.

For a trivial transcendental/infinitesimal base, delegate supported work to
`RealAlgebraicNumber.compare` (which uses `AlgebraicNumber.realCompare`) and
`RealAlgebraicPoly.roots`. If the generic route is chosen, prove
`Trivial.compare_eq`/`roots_eq` and differential conformance after conversion.
Preserve `RealRootSet.all`; the existing `ZPoly.realAlgebraicRoots` convenience
array has an empty-array convention for zero and is not the complete API to
copy. Do not impose generic tower overhead or new imports on that library.

The `rcf` coefficient handlers (`HexRealCoefficients`) build no towers. They
use the companion's transport and Yun results and its decidable equality on
`Except`, and nothing else of this family. Exact algebraic coefficients such
as `√2` are decided over a number field; `π`, and algebraic coefficients
beside it, through `HexRealCoefficients`' own `rcf_constant` registration and
certified rational enclosures. The tower consumers, which use the native
checkers and the companion's finite real readers (`NativeRealization`,
`FinitePoint`), and the nested sample exporter are in the unreleased
[`HexRealCoefficientsSamples`](../../HexRealCoefficients/SPEC/hex-real-coefficients.md#tower-samples),
which no handler reaches. Nested coefficient-sign replay in the kernel and
kernel quotation belong to the companion's experimental, deferred
[automatic kernel-proof generation](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#automatic-kernel-proof-generation-experimental-deferred)
contract. Emit only evidence required by the final real statement.
Tower arithmetic over a generic `ℚ(ε)` base polls neither heartbeats nor
cancellation, so a computation started from elaboration cannot be interrupted
([#12057](https://github.com/kim-em/hex-dev/issues/12057)); no `rcf` handler
builds such towers, and one that does needs ticked operations along the gcd,
inverse, sign-determination replay and certificate-check chain first.
This SPEC implements neither a tactic nor multivariate CAD/coverings.

## Conformance and Phase-4 evidence

Core conformance owns closed algebraic-tower execution, including nested
root isolation, checked context reading, exploration and algebraic towers
over infinitesimals. All run on the same ordinary total representation kernels,
without Mathlib. Companion tests establish their semantic correctness once
actual Tau Ceti existence and sign-determination theorems are available.
Computational differential agreement does not discharge those proof gates.
Keep both kinds of required evidence; neither substitutes for the other.

For real constants distinguish a caller's universal progress registration
from finite per-input total-search witnesses, as in the
[execution contract](../../SPEC/real-closure-execution.md#transcendental-search-is-a-separate-obligation).
A finite witness cannot instantiate an arbitrary transcendental tower.

Follow [testing](../../SPEC/testing.md) and [benchmarking](../../SPEC/benchmarking.md).
Pin Z3 and record commit/version, generator command, exact input and output,
context/order and fixture provenance for its `MkInfinitesimal`,
`MkRoots` and comparisons. Z3 `Pi`/`E` comparisons are optional cases enabled
only when the caller supplies matching certified approximation procedures;
their presence in the external API does not require built-in Hex providers. Use
the
[Z3 RCF API](https://github.com/Z3Prover/z3/blob/master/src/api/python/z3/z3rcf.py)
as a differential oracle, not a runtime dependency or proof of transcendence.
Where its root API omits multiplicities, recover them independently from the
exact input or rational factorization; do not attribute an unreturned count
to Z3. Rational cases cross-check python-flint and Hex's real-algebraic path.
Compare exact signs, arithmetic identities, ordered selected roots and
multiplicities, never just decimal strings.

Required fixtures include:

- Zero, nonzero constants, semantic trailing zeros, `X^m`, repeated factors
  with gaps in multiplicities, and mixed zero/nonzero roots. Exercise Yun
  iterations whose gcd is constant and emit nothing, and exact cancellation across different polynomial representatives.
- The corrected [paper](https://www.cl.cam.ac.uk/~gp351/infinitesimals.pdf)
  example `(εX²-1)(εX³-1)=ε²X⁵-εX³-εX²+1`: roots in order
  `-ε^(-1/2), ε^(-1/3), ε^(-1/2)`. The two positive roots share `(0,+∞)`
  but have negative and positive third-derivative signs respectively.
- Infinite roots relative to the rationals, finite bounds with inseparable
  dyadic root pairs, failed bound attempts, roots at split points and a policy omitting
  bisection with complete fallback. Vary internal policies and require the
  same complete result.
- Reducible `p=(X-1)(X+1)` at `α=1`: semantic zero of `X-1`, checked inverse
  failure for it, and successful inverse of `X+1` after replacing `p` by
  `X-1`. Also persist the split of `p=(X²-2)(X²-3)` at `sqrt(2)` with
  `Split.build?` when inverting `X²-3`; the new derivative encoding is
  shorter (two derivative signs instead of the quartic's four). Over a
  downstream level, the submitted values, polynomial and root keep their
  equations and order, an unsubmitted old value and the inverse agree through
  `Split.inclusion`, and the old context stays valid. An old value packet and
  an old selected-root certificate, accepted in the old context, are rejected in
  the new context with their original bindings, by their binding errors. The
  certificate relabelled to the new binding is accepted after replay, and one
  with contradicted signs is rejected. A constant gcd, and an operand vanishing
  at the root, return `none`.
- Non-monic clean `2X²-1`, representatives above its degree, negative leading
  coefficients/scales, clean versus eager arithmetic, recomputed versus
  persistent splitting and equality across different presentations.
- Two/three infinitesimal levels, base enlargement after algebraics, all
  section/sector types, non-adjacent boundary rejection and finite-sign
  realization at real points. Reject an infinitesimal literal offered as a
  real witness, incomplete parameter transport or a missing sign constraint.
- Rejection of forged constant evidence, missing expression divisor guards,
  malformed DAGs, false Bézout/Yun certificates and a sign table omitting a
  realizable condition. Optional bounded sign attempts remain outside field
  arithmetic; nonconvergent oracles cannot supply its law premises.
- Reconstructible `Repr`, changed oracle registration, partial descriptors,
  differing polynomials naming the same root, and rational trivial-route
  agreement including `all` and multiplicities.

Reproduce the family's `basic.py`, degree-15 MetiTarski and `y³+x³+1` cases
from `nlsat.py`, `tower8.py`, and Rioboo/Strzeboński workloads with recorded
provenance. A case using a real constant records the caller-supplied
approximation procedure and its law assumptions; when that input is unavailable,
record the case as unsupported rather than adding an analytic provider or
silently substituting a different constant. Cases without an external analogue need direct literal checks
and explicit non-coverage records. Use small `decide` checks only for
kernel-reducible operations; total transcendental sign may use opaque
accessibility evidence and cannot rely on that route. Use ordinary theorem
proofs from finite sign evidence for such cases, alongside `#guard` checks
and compiled fixture campaigns. Evaluation checks are not kernel proofs;
`native_decide` is banned. Future oracle
registration extends the existing single CI job, not new workflows.

This library owns the algebraic tower integration measurements, including
the five-stage tower, MetiTarski workloads and clean-versus-eager normalization,
tracked in [#10378](https://github.com/kim-em/hex-dev/issues/10378). These
measurements include the ordered-function coefficient operations consumed by
the workloads; they are not completion gates for `hex-ordered-fn` or its
companion. Their own conformance, proofs, Liouville fixture and library-local
runtime measurements remain required by their respective contracts.

Phase 4 must report deep tower isolation and an adjacent clean-versus-eager
normalization ablation with identical inputs and semantic outcomes.

In this library's benchmark and conformance towers, a real-constant stage is
registered only when the theory layer has a proof of the constant's
transcendence over the embedded preceding field. Otherwise the original case
is recorded as unsupported, and a derived workload uses an algebraic or
infinitesimal substitute and records the substitution. The archived `tower8.py` uses Z3's
`Pi()` and `E()`; registering both needs `π` and `e` to be algebraically
independent over `ℚ`, which follows from Schanuel's conjecture. The preprint
OpenAI, "Schanuel's conjecture", 11 December 2026,
<https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf>,
claims a proof of the conjecture, and an independent check of its Lean
formalization is reported at <https://math.mit.edu/~drew/schanuel/>. No proof
of the conjecture is in Mathlib or in any library this project depends on, so the Phase-4 tower keeps its five
stage polynomials over one positive infinitesimal, with the integers 3 and 2
substituted for `π` and `e` (recorded in the module docstring of
`bench/HexRealClosure/TowerMeasurements.lean`), and selects the least real root
at every stage. Its arms differ only in whether a monic clean defining
polynomial reduces stored values.

A transcendence proof enters at the `transcendental` argument of
`RealPrefix.Model.register` (`HexRealClosureTheory/BaseProvider.lean`), which
is `Hex.OrderedFn.Real.RelativeTranscendence parent.interpretation.hom τ`
(`HexOrderedFnTheory/Evaluation.lean`): no nonzero polynomial over the whole
preceding field vanishes at `τ` under its embedding into `ℝ`. The only named
constant for which the repository proves this is `liouvilleNumber 2` over `ℚ`
(`Hex.OrderedFn.LiouvilleTests.transcendence`, from Mathlib's
`transcendental_liouvilleNumber`, passing from `ℤ` to `ℚ` with
`IsFractionRing.isAlgebraic_iff`). A single `π` or `e` stage over `ℚ` can be
discharged the same way from Mathlib's `Real.transcendental_pi`, or from
`Complex.transcendental_e` pulled back along the embedding `ℝ → ℂ`, using
`Complex.ofReal_exp` to identify the complex exponential; both are stated over
`ℤ` and pass to `ℚ` with `IsFractionRing.isAlgebraic_iff`. At the `e`
stage of a `π`-then-`e` tower the argument is
`Hex.OrderedFn.Real.RelativeTranscendence ι (Real.exp 1)` with `ι` the
embedding of `ℚ(π)`, which is equivalent to the algebraic independence of `π`
and `e` over `ℚ`. The pinned TauCeti dependency proves that this follows from
Schanuel's conjecture (`TauCeti.SchanuelConjecture.algebraicIndependent_exp_one_pi`),
but no dependency proves the conjecture. A Lean statement,
`OAI.NumberTheory.Transcendence.schanuel`, is in the preprint's repository on
Lean v4.34.1 and Mathlib `d13f23b7`; this project does not depend on it. Record
coefficient bit sizes and stored degrees, scalar inversions, gcd/xgcd work,
splits/transports, bound attempts, bisection nodes, BKR query/matrix work,
coefficient-sign calls and evidence size. Separate Yun, query production,
BKR solving, coefficient signs, isolation and serialization; kernel-replay
measurements belong to the companion's deferred automatic kernel-proof
generation contract.
Measure trivial-path delegation against the existing real-algebraic backend
and the midpoint/dyadic versus infinitesimal sample alternatives for #10301.

For a factor of degree `n`, bound attempts and bisection nodes are linear in
`n` under the stated policy. Fallback uses at most a linear number of pending
intervals, each with `n` derivatives; charge the full hex-sign-det bounds per
interval, plus joint comparisons and transport. This bounds outer algebraic
work, not coefficient precision or total bit cost. If a level needs `bℓ`
child certificates, report the unshared recurrence
`Sℓ ≤ Sℓ,local + bℓ*max Sℓ₋₁` and the analogous replay-time recurrence.
Certificates are finite DAGs with earlier-node references only and strictly
lower-level coefficient dependencies. Shared checking charges each distinct
node plus every edge, binding exact contexts and literals; unshared checking
charges every occurrence. Tower producers must obey the same recurrences: a
level-`ℓ` producer charges the work of each of its `bℓ` child certificates.
With `bℓ = 1` the producer and replay-time recurrences are measured at
finite depths 1–3 only, in the
[Phase-4 report](../../reports/real-closure-phase4.md#certificate-sizes-and-sharing).
Levels with `bℓ > 1` are not exercised there, and their producer accounting
is an open obligation tracked in
[#10378](https://github.com/kim-em/hex-dev/issues/10378). The available per-kind checkers check supplied evidence natively, without
fresh root isolation or BKR production for that evidence; coefficient signs
inside it use the context's native sign (`Context.signPoly` at a predecessor
level may itself run the BKR producer). Kernel replay at a tactic boundary, with supplied
coefficient-sign proofs in place of fresh approximation search, belongs to the
companion's experimental, deferred
[automatic kernel-proof generation](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#automatic-kernel-proof-generation-experimental-deferred)
contract. Measure bytes, nodes, arithmetic and operand sizes, and
reject cycles/forward references before expansion.

Keep bench imports Mathlib-free and replay measurements separate. Use
lean-bench's fixed trial-major schedule, automatic CPU selection where
supported, adjacent alternating `AB`/`BA` comparisons, and retain every
completed sample with host activity as context. Allow at most one unchanged
rerun after an inconclusive result; profile only to explain an unexpected
result. Historical paper timings are not host-independent targets or CI
budgets. No quiet-core preflight or retry-until-clean rule is introduced.
