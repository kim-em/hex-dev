# hex-real-closure-theory

Selected-root semantics, ordered-field correspondence, complete roots and
finite-sign realization for [hex-real-closure](../../HexRealClosure/SPEC/hex-real-closure.md).

## Status and placement

This companion interprets the implemented tower arithmetic within the
[real-closure family](../../SPEC/future-work.md#real-closures-of-ordered-fields).
Its semantic modules live in `HexRealClosureTheory/` and are imported by the
umbrella, except the nested sample exporter and the replay realizations only it
uses (`SampleExport`, `SampleComplete`, `ReconciledReplay`, `LiveReplay`,
`OwnerLevels`, `ReplayRealization`, `LevelRealization`). Those keep their
`HexRealClosureTheory` module names but build with the unreleased
`HexRealCoefficientsSamples` library (source in `adapters/HexRealClosureTheory/`),
beside the [tower-sample consumers](../../HexRealCoefficients/SPEC/hex-real-coefficients.md#tower-samples)
of hex-real-coefficients, and are not part of this companion's release. The [implementation overview](https://github.com/kim-em/hex-dev/blob/main/HexRealClosure/OVERVIEW.md)
distinguishes proved operations from remaining integration obligations.
Declaration names below are the proved theorems, except where a paragraph
says a requirement remains. Totality of the producers, under the premises each
`_success` theorem states, and the native-union correspondence are proved.
Nested realization is proved for the claims the nested checker accepts over
an actual gather (`Tower.Live.Collection.realizeClaims`); the target's extra packing records
are an explicit argument (`Origin.Packings.none` supplies none), and owner-level
records default to none. Over a compatible realized target base, the
nested exporter succeeds exactly when every owner's claims hold
(`Tower.Live.Nested.export?_isSome`, `exportReconciled?_isSome`). For a registered constant the caller supplies its real value,
containment, relative transcendence and accessibility of its sign search.
Checking and proof generation form three separate contracts, stated in
[Checking and proof-generation contracts](#checking-and-proof-generation-contracts):
finite sample checking and realization (in `HexRealCoefficientsSamples`,
unreleased), literal certificate
validation (a coverage table per evidence kind) and automatic kernel-proof
generation (experimental and deferred). Their open rows are listed, with what
closes them, in [`reports/deferrals/HexRealClosureTheory.md`](../../reports/deferrals/HexRealClosureTheory.md).
Publication into a split companion
requires target, dependency and managed-path integration separately.

## Headline correctness theorem

The headline theorem of this companion and of hex-real-closure is
`Tower.Context.roots_correct`. For a native context with a lawful model in an
ordered real closed field `K` and any polynomial `p` over it, the complete-root
producer succeeds; it returns `all` exactly when `p` interprets to zero;
otherwise its entries are strictly increasing and are exactly the roots of the
interpreted polynomial in `K`, each with its multiplicity. The theorems named
in the core headline table are its supporting clauses.

## Scope and dependencies

`HexRealClosureTheory`, namespace `Hex.RealClosure`, imports
`HexRealClosure`, `HexPolyTheory`, `HexSturmTheory`, `HexSignDetTheory`,
`HexRealRootsTheory`, `HexOrderedFnTheory`, `HexRealAlgebraicTheory`,
`HexNumberFieldTheory` (exact `QAdjoin` coordinates and the shared Yun theory)
and Mathlib, with the explicit
Tau Ceti foundation below. Shared real-roots correspondence comes through
the preceding companions. Real-constant approximation procedures and their
soundness/progress evidence are supplied by callers through hex-ordered-fn;
there is no dependency on `HexInterval` or `HexIntervalTheory`. Callers
supply analytic constant providers and their proofs. Keep
four computational libraries and four companions. No computational library imports this companion,
Mathlib or Tau Ceti; no existing input, including hex-real-algebraic, gains
an import of this family. Generic polynomial kernels consume ordinary total representation operations;
they do not import selected-root implementations.

`Ambient` provides ordered algebraic real-closure existence and native fraction
interpretation. Every module is reachable from the umbrella through imports,
except the `*Tests` modules and `ReprProviderData`, which form the build-only
`HexRealClosureTheoryTests` library. The computational owner supplies
executable total algorithms and result checkers. This companion proves
representation-specific correspondence and discharges their semantic law
packages; it does not replace executable operations with classical choices.
Follow [proof-debt policy](../../SPEC/design-principles.md#proof-debt-does-not-cross-the-layer-boundary).
Source-local SPEC placement follows implementation.

## Semantic parameters and foundations

For relative semantics fix

```text
[Field K] [LinearOrder K] [IsStrictOrderedRing K]
[Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
ι : K →+* R,       hι : StrictMono ι.
```

The field hom is injective. No Archimedean, rational separation or ordinary
topological connectedness hypothesis is implicit. `K` is the semantic
coefficient field of the current level; `B` below denotes the fixed base
before any algebraic adjunctions. Executable polynomials are `DensePoly E`
for the canonical-zero representation `E`. Interpret coefficients in `K`,
reflect zero to preserve degree, and map along `ι`. The representation map
need not be injective. Canonical-field specializations retain the existing
HexPolyTheory correspondence. Signs are
integers in `{-1,0,1}`, translated explicitly to `SignType`.

The predecessor has executable total operations before this algebraic level
is constructed; this companion establishes their ordered-field interpretation. A real transcendental predecessor obtains
its order from the caller's approximation correctness, convergence and relative
transcendence hypotheses via ordered-fn. Optional bounded expression-level
sign attempts without those hypotheses do not provide the field `K`. A tactic
may separately consume a finite certified real inequality without constructing
such a coefficient field.

The audit baseline is Mathlib revision
`1cf325a0cf67aca2b04d76b5380ff6a9e410aefa`, the
[lake-manifest.json](../../lake-manifest.json) pin when it was made.

| Owner | Input and availability |
| --- | --- |
| Mathlib `FieldTheory/IsRealClosed/Basic.lean` | Existing class and `IsRealClosed.of_linearOrderedField`: nonnegative elements are squares and odd-degree polynomials have roots. Ordered real-closure existence comes from Tau Ceti. `Mathlib.FieldTheory.IsRealClosed.Real`, present at the current pin `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, supplies `IsRealClosed ℝ`. |
| Tau Ceti through [hex-real-roots-theory](../../HexRealRootsTheory/SPEC/hex-real-roots-theory.md#shared-foundation-and-proof-ownership) and [hex-sturm-theory](../../HexSturmTheory/SPEC/hex-sturm-theory.md) | Proved polynomial IVT/Rolle, signed-remainder/Cauchy-index identity, and the shared Hex root-sum/query-replay bridge. Include common gcds, zero query, positive scaling, root-free finite endpoints and infinities. |
| Tau Ceti through [hex-sign-det-theory](../../HexSignDetTheory/SPEC/hex-sign-det-theory.md) | Required Thom injectivity/order and finite actual-count moment/count-recovery foundations. The sign-det companion applies count recovery at each node of the support-preserving recursion and owns complete-table, descriptor, comparison and re-encoding correspondence. |
| [hex-ordered-fn-theory](../../HexOrderedFnTheory/SPEC/hex-ordered-fn-theory.md) | Proved real evaluation under relative transcendence, sign soundness/progress conditional on caller-supplied approximation laws, rational-function/Hahn embedding and lowest-coefficient sign correspondence. |
| hex-real-roots-theory | `HexRealRootsTheory.RealClosed` re-exports Mathlib's `IsRealClosed ℝ` instance. Use it for real transcendental bases. |
| [hex-real-algebraic-theory](../../HexRealAlgebraicTheory/SPEC/hex-real-algebraic-theory.md) | Existing `RealAlgebraicNumber` ordered field and real-closed instance, comparison, root and Repr correspondence; use it for the rational base. |
| Tau Ceti, consumed here | Implemented `TauCeti.RealClosure.exists_realClosure`, consumed by `Ambient.exists_ambient` and `Ambient.ofField`; supplies unconditional ordered algebraic infinitesimal ambient models. |
| This companion | Selected-root quotient/descent, splitting and live-context transport, Yun/root correspondence and termination laws, compatible algebraic union, specialization and finite-sign realization, trivial-tower and Repr agreement. |

The imported existence theorem has the following mathematical shape; the
coefficient field and its real closure share the same universe:

```text
For every ordered field K, there exist a field R with a linear order,
IsStrictOrderedRing R and IsRealClosed R, and ι : K →+* R, such that
StrictMono ι and ∀ x : R, ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ ι x = 0.
```

The last clause is algebraicity over the embedded base, equivalently
`Algebra.IsAlgebraic K R` for the algebra structure induced by `ι`. The
order on `R` must extend the given order on `K`; an abstract unordered
algebraic extension is insufficient. This is an additional foundation beyond
the univariate theorem list of
[#10300](https://github.com/kim-em/hex-dev/issues/10300), not a theorem
supplied by that list. The Tau Ceti pin supplies it separately. Foundation delivery belongs to Tau Ceti;
Hex must not undertake a second absolute Artin–Schreier construction or
introduce an axiom to stand in for it.

`Ambient.ofField` constructs the prescribed `R,ι` from this imported theorem.
Statements explicitly parameterized by another supplied `R,ι` remain relative
to that choice.
`Lex (HahnSeries ℤ K)` supplies an ordered field model of a positive
infinitesimal, not its algebraic real closure: the exponent-one monomial has
no square root in that integer-exponent field. Apply the existence contract
to the ordered infinitesimal base when an ambient algebraic model is needed.
The real Taylor-sign fragment and the finite literal replay realization route
below have no such prerequisite. They establish finite real conclusions, not
an ambient infinitesimal model or unconditional symbolic field instances.

## Selected roots and the semantic field

A valid algebraic level has a semantically nonzero squarefree polynomial
`p` of positive degree and a descriptor binding its predecessor context,
open interval (possibly infinite) and indexed derivative signs. Finite
endpoints are root-free. The descriptor's denotation theorem,
`Descriptor.existsUnique_root` (hex-sign-det-theory), is

```text
∃! α : R, Selected (p.map ι) d α
```

and `Tower.Root.denote` interprets a native root handle, a point or a
descriptor-selected root, as its value (`Tower.Root.denote_selection`).

`Selected` includes evaluation zero, strict interval membership and every
specified derivative sign. Partial encodings require count-one evidence;
full encodings require existence. Complete partial encodings before using
the imported Thom order rule. General comparisons of different defining
polynomials use the sign-det common squarefree-product comparison, not raw
sign vectors or overlap of isolating intervals. For two literal monic linear
heads `X + c` and `X + d`, the accepted root equations give roots `-ι(c)`
and `-ι(d)`. The actual guarded comparator uses the coefficient sign of
`d - c`; prove this shortcut from the existing subtraction and sign laws,
without assuming a field structure or injectivity on stored representatives.

The computational owner uses canonical-zero representatives `Element ctx`,
not an already lawful field. Follow the
[execution contract](../../SPEC/real-closure-execution.md): prove interpretation of
actual arithmetic and sign, zero reflection, and polynomial degree/operation
correspondence. The map from representatives need not be injective. These
proofs do not enter the executable constructors or readers.

Prove this by tower induction. Sign determination at the current root uses
only predecessor operations and their established interpretation. Define
`a ≈ b` by equal selected-root denotations and prove equivalence to the
computational zero-sign-of-difference test (`Algebraic.Element.equal_spec`). A `Root.Laws`
lemma may organize the proof but is not a core construction requirement.
`Value ctx` is the carrier of `Context.field`, the selected values, with the
inherited field and order. The semantic quotient of representatives by `≈` is a
separate type, identified with `Context.field` by `Context.quotientEquiv`, and it
carries the lifted dictionaries below. Prove operation descent to it, executable
equality and field/order laws. Do not assume a current-level field
instance to justify the operations used to construct it.

Names are in `Hex.RealClosure.Algebraic` (one level over an interpreted
predecessor) and `Hex.RealClosure.Tower` (native towers).

| Statement | Conclusion |
| --- | --- |
| `Element.denote_add`, `denote_sub`, `denote_neg`, `denote_mul`, `denote_div`; the `Tower.Model` laws | Operations denote the corresponding ambient operations. |
| `Element.sign_spec`, `Element.compare_spec`, `Tower.Model.compare_spec` | Total signs/orders equal ambient sign/order, including zero/equality. |
| `Element.equal_spec`, `Element.toValue_equal`, `Tower.Model.equal_spec` | The executable zero test on `a-b` is true iff `eval a=eval b`. |
| `Context.quotientEquiv`, `Context.quotient_eval`, `Context.field_eq_closure`, `Tower.Model.adjoin_field` | Evaluation from the quotient of polynomial representatives by `≈` is injective and its image at one algebraic level is exactly `K(α)`, the subfield generated by the predecessor's values and `α`. |
| `Context.quotientField`, `quotientOrder`, `quotientOrdered`, `quotient_add`, `quotient_sub`, `quotient_mul`, `quotient_div`, `quotient_neg`, `quotient_inv`, `quotient_compare` | Executable operations descend to the quotient, with field and linear ordered-ring laws; the evaluation field hom is strictly monotone. |

A reducible `K[X]/(p)` is not this field. At `p=(X-1)(X+1)`, `α=1`,
`X-1` denotes zero despite its nonzero remainder. Prove executable quotient
lifting, equality and the termination measures before installing total instances. At base
levels, align the chosen Lean-core field/order dictionaries with Mathlib through evaluation.
At algebraic levels the raw representation has no core field instance. There the Mathlib
field and linear order on the semantic quotient (`Context.quotientField`,
`Context.quotientOrder`) lift the packed `Element` arithmetic and comparison with
`Quotient.lift` and `Quotient.lift₂`, decide `<` and `≤` by the lifted comparison and
equality by the packed equality test, and build casts, scalar actions, powers, `min` and
`max` from those operations, so their operations and decisions reduce on representatives
to the packed operations and tests: `Context.quotient_add` through
`Context.quotient_nat`, `Context.quotient_compare_mk`, `Context.quotient_le`,
`Context.quotient_lt`, `Context.quotient_decidableLT`, `Context.quotient_decidableLE` and
`Context.quotient_decidableEq` hold by `rfl`. Only their laws come from evaluation, which is
injective on classes (`Context.quotientMap_injective`). These instances are on the
semantic quotient, not the raw representation.
The total inverse has `0⁻¹=0`; the checked nonzero inverse returns `none` exactly on zero.
Rational-base ambient existence is discharged by `RealAlgebraicNumber`;
real-base existence uses the shared `IsRealClosed ℝ` instance. Infinitesimal
ambient existence is supplied by `Ambient.infinitesimal`. That theorem gives
ambient existence only: it installs no field instances on selected-root syntax,
and gives neither descent nor compatibility for the complete native coefficient
tower.
Executable totality uses predecessor representation operations and the
structural/size bounds in the execution contract. Real-constant search alone
retains its erased progress premise. Semantic maps may be noncomputable;
quotient operations lift the same computational sign and split algorithms,
with their companion descent proofs.
Prove this construction by tower induction: sign determination at the current
root uses only predecessor field operations; local inversion uses that sign
and predecessor gcd/xgcd. No operation invokes an as-yet-unconstructed
current-level field instance, and the quotient relation cannot be replaced
with congruence modulo a reducible defining polynomial.

Clean arithmetic correspondence retains integral base coefficients and
recursive denominator-one representatives. Prove denominator clearing with
nonvanishing guards and its sign correction. Positive-scaled pseudo-remainders
preserve the needed signs, while value transport retains the scalar identity.
No proof may assume monic defining polynomials or eager reduction of all
representatives. A negative scalar requires explicit sign correction.

## Packing and the rational selected-root slice

For the computational descriptor check `valid d`, quantify every scalar
correspondence theorem over `valid d = true` and the interpreted predecessor
context. Prove check soundness and existence/uniqueness of the selected root;
do not infer these from the raw data type. Over the rational base, zero
testing evaluates the polynomial at the selected canonical real algebraic root:
`isZero_iff` states that `isZero d p = true` exactly when that evaluation is
zero, so it needs no Sturm count, primitive part or gcd divisor. Interval
refinement gives general rational-algebraic sign here; generic infinitesimal
semantics requires the abstract-field sign-determination development.

The packing statements are `Element.ofPoly_value` (evaluation is unchanged),
`Element.ofPoly_eq_zero_iff` (stored zero iff selected-root evaluation is zero)
and `Element.ofPoly_clean` (clean inputs remain clean under the specified
policy). Monic-clean remainder retention satisfies them, with the degree bound
`Element.packedPoly_degree`; general non-monic storage has no such bound. Over a
tower, `Tower.Model.adjoin_ofPoly` gives the evaluation of packing through the
public child. `Algebraic.Element.ofPoly_clean` gives cleanliness given closure of
the predecessor's clean coefficients under zero, one, addition, subtraction and
multiplication. For a staged base that closure is
`BaseContext.Element.clean_zero`, `clean_one`, `clean_add`, `clean_sub` and
`clean_mul` (`BaseContext.Context.pack_clean` applies it to the first algebraic
level), and `Algebraic.Context.extend_closed` propagates it through each further
algebraic level. A checked irreducibility fast path is optional and is not
implemented; if it is added, it must be proved to agree with general
selected-root zero testing.
Do not turn an optimization's precondition into a restriction on all valid
squarefree descriptors. Any batched ring-operation implementation proves the
same interpreted result as the ordinary scalar-packing implementation.

Scalar zero/arithmetic/sign correspondence, inversion/splitting/transport,
and instantiation of shared polynomial correspondence are separately
verifiable proof obligations. The generic division/gcd transfer lemmas need
no injectivity; this companion discharges their zero-reflection and operation
preservation premises. xgcd, derivative and Horner bridges must concern the
existing algorithms. The rational slice can be proved in ℝ, but it does not
substitute for the arbitrary-real-closed-field foundation in the general tower
theorems.

## Splitting, transport and enlargement

`Algebraic.Element.denote_inv` (with `cofactor_spec`) follows the actual
inversion algorithm. For selected
`α`, squarefree `p`, and certified `q(α)≠0`, a checked `g=gcd(p,q)` gives
`g(α)≠0`. With `h=p/g`, prove `h(α)=0`, squarefreeness of `h` and
`gcd(h,q)=1`. A nonconstant gcd gives `1≤degree h<degree p`; constant gcd
needs no persistent change. Accepted `A*q+B*h=1` yields inverse `A(α)`.
For a pseudo-Bézout identity with right side `c≠0`, the inverse is `A(α)/c`,
with checked scalar inversion. A linear remainder `r` with nonzero constant
pseudo-remainder `c` of `bⁿ·p = Q·r + c` gives inverse `−Q(α)/c`; the
congruence `(−Q)·q ≡ c (mod p)` is a proof step, and `candidate_spec` exports
the evaluated inverse. The returned value times the original is one.

The persisted split is `Tower.Split.build?` (not the one-root
`Expression.split?` of the rational `Expression` API). It re-encodes `α` with
derivatives of **h** on the same interval, retaining joint selection evidence
with the old descriptor; a copied derivative vector is not evidence. It
rebuilds the caller-supplied later suffix and transports the submitted
`Live.Frame` of values, polynomials and root descriptors. Old contexts remain
valid. `Split.build?_success` proves that a split succeeds under a real-closed
model for an operand nonzero at the selected root whose cofactor
`Split.cofactor` has smaller degree than the defining polynomial.
`Split.build?_spec` proves that the new head is that
cofactor, of positive and strictly smaller degree, and that every submitted
value, polynomial and selected root keeps its interpretation.
`Split.model` is an `Inclusion.Model` of `Split.inclusion`, so
`Inclusion.Model.value`, `polynomial`, `sign`, `equal` and `compare` preserve
every value and polynomial of the old final context, submitted or not.
`Split.inv_equal` and `Split.value_inv` prove that pure local inversion and the
persisted split give equal values. `Inclusion.identity_value` and
`Inclusion.comp_value` give identity and composition of inclusion values.
`Live.Frame.transport?_comp` composes frame transport when the first transport
succeeded and the second inclusion sends zero to zero.

The transport covers the supplied suffix and the submitted frame. A context records only its
predecessors, so a descriptor outside both the suffix and the frame is not revalidated. A tower
built on the split level outside `later` is not rebuilt by this call; rebuilding it needs that
branch supplied as a suffix, and `Conversion.refine` with `split.encoding` followed by
`Conversion.rebuild?` reuses the cofactor and re-encoding computed once. Cached evidence (sign
facts, sample claims, guard lists, certificates) is not carried. Evidence binds full context
versions and literal operands, so an unchanged serialized operand does not make an old packet valid.
A value or selected-root packet still bound to the old signature is rejected (`Context.read_stale`,
`Context.readRoot_stale`). Under the new binding, `Context.read` checks only the binding and decodes
a value packet, while a selected-root payload is accepted only if `Context.readDescriptor` checks
its replay graph over the new predecessor and `Context.readFrame` finds the supplied frame equal to
the canonical one. `Split.build?` returns the new head, its re-encoding, the rebuilt suffix and the
transported frame and no other evidence, so callers must recompute any other evidence they need in
the new context. The persisted split is available but unconsumed: inversion uses the local split.

For a submitted live frame along any conversion, `Context.transport?_success`
and `Context.transport?_sound` give the same preservation for a
`Conversion.Model` into a real closed ordered field: transport succeeds, the
interpreted values, interpreted polynomials and selected roots of the
transported frame equal those of the submitted frame in order, and the
conversion preserves native comparison of every pair of source values.

`Tower.Inclusion.Model` interprets the actual native inclusion; its target is
the conversion model with the checked target ownership. It preserves original
values, complete polynomial interpretations, equality and comparison. Semantic
composition uses the second inclusion's actual target model.
`Inclusions.Models` retains every original owner's interpretation aligned with
one common target. Extension preserves the original owner order and models;
lifting uses the actual ordered field embedding.

`Context.model?` derives canonical source models from the declared target
provider history. `Shared.gather?_models` constructs a coherent `Shared.Model`
for every compatible owner list; producer success also implies that compatibility.
Its canonical owner models and predecessor cache agree semantically in the
common target without caller-supplied coefficient agreement. Compatibility
requires an ordered subsequence of real keys and nondecreasing infinitesimal
depth. Source models are derived from the validated target realization and the
source chain's provider premises. The check does not construct a joint target
for incomparable real-key paths.

`RealChain.Realization.reorder` proves real-value agreement for the actual
key-bound reordering factory from both provider realizations. Its generator
images are identified by their registered bounds and the original stored
progress proofs. Rational-function homomorphisms are determined by those
images, so the agreement covers arbitrary fractions and inverses.
`reorder_sign` preserves computed native signs. `Chain.Realization.reorder_sign`
and `reconcile_sign` preserve those signs through every retained or additional
infinitesimal. Their `reorder_realValue` and `reconcile_realValue` theorems retain
the prescribed ordinary-real values of inherited provider coefficients.
The core factory success and exact acceptance theorems cover distinct-key
inclusions with sufficient infinitesimal depth. Packed histories expose the
same success, native-sign and inherited-real-value laws. Both factories share
one staged lifting recursion; `Chain.Realization.lift_eq` derives equality of
accepted maps from preservation of the actual real-provider interpretations.
`reorder_eq_subsequence` therefore identifies the reordered map with any
accepted ordered subsequence map. `Realization.keys_nodup` derives provider-key distinctness
from the actual realizations: repeating a key contradicts relative
transcendence over its predecessor. `reconcile_success` therefore needs only
key inclusion and sufficient depth beyond those realizations.
These results do not posit an embedding of an entire
infinitesimal field into the ordinary reals.
`RealChain.realize` derives a provider realization from a native field hom
and registered generator containment using the source's stored progress.
`RealChain.Realization.reconstruct` obtains these premises from an accepted
positional map and the target realization. `RealPrefix.Model.reconstruct?`
and `PackedContext.Realization.reconstruct?` retain the source's exact key and
depth signature; their `_isSome` contracts identify the success boundary,
`RealPrefix.Model.reconstruct?_keys` retains the key path, and
`PackedContext.Realization.reconstruct?_accepted` succeeds for every accepted
`reconcile?` map.
The reversed two-key theorem test supplies no source realization premise.

`BaseReconciliation.Model.derive` constructs the original coefficient model
from both actual packed realizations and the supplied target model; its value
agreement and native sign/inherited-real-value theorems certify the retained
nominal tower conversion and fixed-owner inclusion. `derive_target` retains
that exact target interpretation. `deriveCanonical` reconstructs the source
from the target realization alone and agrees with the ordered factory wherever
it accepts. `Context.reconciledModel?` extends that source model along the
owner's actual suffix. Its accepted provider-key inclusion permits any order;
its ordered agreement theorem retains the identical existing model.

`OwnerReader` records a canonical owner factory and its selected-extension law.
Cache entry, rebuild and shared-model proofs use that law, with the ordered
reader as their default. `Shared.gatherReconciled?_models` and
`registerReconciledOrigin?_models` construct canonical target, owner and cache
models using the reconciled reader, retaining every previous-target value.
`Shared.Model.ofReconciledGather` derives source compatibility from the accepted
native result. The value, polynomial, sign and comparison theorems apply to
these same models; no source realization or cache-agreement premise is added.

`Shared.Model.register?` constructs a canonical model for the executable
registration packet and proves that its actual retained target inclusion
preserves every previous target value. This includes results computed from
several owners. `register?_union` proves preservation of their images in the
prescribed algebraic union. These conclusions require no caller-supplied
coefficient or target-value agreement.

`Shared.enlarge?_models` carries an existing coherent collection of original
interpretations into the prescribed algebraic ambient over the old field's
infinitesimal extension. The declared base's reference model supplies existence
of the native laws. The new parameter is the ambient's actual infinitesimal,
and every original owner's values and polynomials use that same returned target
model. `Shared.enlarge?_ordered` proves the native parameter positive and
smaller than each positive old shared value from the base reference alone.
The executable producer receives no root alignment, coefficient agreement or
semantic model argument.

`Shared.Model.enlarge` proves the existence of the complete canonical model of
the actual returned shared enlargement. Its new base interpretation is `Model.next`,
constructed from the old reference and the prescribed ambient. The same
returned target model interprets the cached parameter as the ambient's actual
infinitesimal. `Model.nextBase_parameter` proves the corresponding agreement
at the new base. The new target, original-owner interpretations, native rebuilt predecessor cache, and
transported old cache all agree with this new canonical factory. The returned
model supports later compatible registration and successive enlargement
without additional coefficient or root agreement premises.

`Tower.Live.Request.gather?_models` constructs the canonical shared model
for a finite request of immutable owner frames. The executable gathering
follows each owner's validated ancestry and refreshes every requested
descriptor in the common target. `Request.transport?_semantics` preserves
the complete value, polynomial-coefficient and selected-root lists at every
original frame position. `Collection.enlarge?_models` constructs the complete
canonical model of the actual enlarged collection, the new parameter identity
and its checked predecessor model. `Enlargement.semantics` preserves each
ordered frame list across the enlargement in the lifted old model, and
`Collection.root_agreement` connects the actual child value and refreshed
predecessor descriptor at the retained offsets in a composite request, deriving both
models from the common canonical factory. It applies after enlargement too.
`Enlargement.model` retrieves the returned canonical model through its public
collection interface, with the parameter identity and checked predecessor
model aligned with that same returned interpretation. `Enlargement.preserve`
states complete frame-list preservation in that model through public
accessors, and `Enlargement.root_agreement` connects an enlarged composite
request's retained root frames. Public projection equations and `Collection.frame_eq`
connect these semantic claims to the executable accessors. The original request
supports successive enlargement without supplied root or coefficient
agreement. The ordered factories use the native real-key subsequence and
infinitesimal-depth compatibility check. An already validated joint target
`[a,b]` accepts both `[a]` and `[b]`. Constructing that joint target from
incomparable paths requires provider premises over the chosen predecessors.
Permutations such as `[a,b]` and `[b,a]` require additional native inclusions and
a validated target history. `Request.gatherReconciled?_models` uses the checked
reconciled inclusions and target history to transport complete live requests.
`Collection.reconciledModel` interprets an already accepted collection, and
`Collection.root_agreement` applies to its reconciled canonical owners as well.
`Shared.Model.realizeReconciled`, `Shared.realizeReconciledValues` and
`Live.Collection.realizeReconciled` derive one simultaneous ordinary partial
reader for these owners and their finite inventories, preserving prescribed
provider values and arithmetic domains without caller agreements. Their native
presentations and prescribed algebraic union maps retain the same canonical
owner values. Reversed-provider theorem tests include complete root requests.
`Catalog.Models` asserts existence of a provider model of every installed
prefix; its empty and insertion laws preserve that invariant. Real values of
models of the same prefix are unique by `RealContext.Interpretation.hom_unique`.
`Shared.gatherReconciledFrom?_success` and the corresponding live-request law
prove automatic gathering succeeds when the catalog model family is supplied,
one installed prefix contains all original provider keys in any order, and each
original key path is distinct. Target distinctness follows from its supplied
model. The history laws recover a provider model of the installed prefix and
identify the returned realization with that model’s staged interpretation at
the selected depth. Their accepted-result model laws recover the native
selector’s actual prefix, derive its staged realization, and construct
canonical owners and caches. `Live.Request.gatherReconciledFrom?_realize` realizes
both original and refreshed finite inventories through one ordinary reader.
The union arithmetic, order, target-sign, parent-embedding and canonical-owner
coherence laws apply
to both readers through their proved agreement on the actual shared target
base. Reversed-provider theorem tests gather parent and child in both orders
and use owner and target inverse arithmetic in the prescribed union.
`registerReconciled?_union`, `addReconciled?_union`,
`union_coverage_reconciled` and `union_extend_reconciled` retain the union
identification through registration and extension.
`toUnion_ordered_reconciled` compares the two reader paths wherever the
ordered owner factory accepts.
`RealPrefix.extend?` constructs a missing joint history by applying the actual
native constant constructor at each new predecessor. Its reader supplies the
registered provider's search progress at that exact predecessor; existing keys
are skipped, and missing progress rejects. Successful construction retains the
original ordered prefix and exactly the union of original and requested keys.
`RealPrefix.Ready` follows this same path, requiring progress only at the new
predecessors actually visited. `extend?_isSome` characterizes native success by
this predicate. No progress at unrelated registry histories is required.
`RealPrefix.Model.progress` derives each step's progress from containment, width
and relative transcendence at the constructed predecessor. `extend?_model`
constructs the provider model from `RealPrefix.Model.Valid`, which follows
only this same path and supplies the new provider's analytic premises at each
model just constructed. `extend?_success` needs only path readiness. `extend?_embedding` preserves every
original coefficient through the native inclusion. No joint target model is a
premise.

`Catalog.construct?` installs the actual constructed history without rebinding
an existing path; an already installed complete path returns the unchanged
catalog. A failed native construction still rejects before lookup.
`Live.Request.gatherConstructed?` collects the original owners' provider keys,
constructs or reuses that history, and reconciles all requested frames at that
exact target with the maximum requested infinitesimal depth. Its dependent
return type retains the construction packet, updated catalog and collection at
that target. The success theorem requires relative validity of accepted steps,
progress along the actual request path and distinct original owner paths. It
requires neither absence of the output path nor models of unrelated catalog
entries. Its model theorem derives the actual collection's canonical
interpretation from the constructed history. Only the final target is installed;
intermediate prefixes can be constructed and installed separately. Key order
follows owner order, so reuse is for the same completed path, including the
same seed and requested order. The ordinary-kernel tests unfold
two-stage native construction, skip duplicate keys, reject missing progress,
prove readiness for a reader restricted to the two required predecessors, and
retain the installed output. A nonempty two-stage kernel test rebuilds the
same path and proves catalog reuse. The companion's two-stage test derives both
path readiness and semantic validity for supplied native packets, then
constructs an installed history with its staged realization. Its
`HistoryModelTests.install_providers` theorem derives both packets through
`Model.progress` from containment, width and relative transcendence, and proves
readiness, validity and installation with no progress-packet hypotheses. Compiled rational-base
controls cover empty requests, reuse of the empty installed path, subsequent
catalog reads and repeated gathering.
The independent checked-body audit covers the native constructors, semantic
construction and gathering laws, and these tests.
The separate ordinary-real finite-sign conclusion for
arbitrary interleaved stages is not supplied by these ambient `Model.next`
interpretations. Root agreement also retains the parent model at the current
reference from
its canonical factory and equality with the original descriptor root.
`Tower.Live.Collection.roots_twice` covers a gathered composite request that
begins with two selected-root requests, followed by arbitrary operands: after
two enlargements it connects the two leading roots (frames 0–3) to their
original interpretations through the two coefficient embeddings, retaining the
starting canonical factory equations. It says nothing about roots requested
later in the operands.
`Collection.preserve_twice` supplies the corresponding composed inclusion for
every frame, including all requested values and polynomial coefficients.

`OwnerReader.Morphism` transports every accepted original owner through an
ordered field inclusion. Refused contexts may become accepted when the target
grows. The ordered and reconciled next-base instances derive this law from the
actual canonical factories; `ordered_reconciled` retains the same model when
changing readers at one target. `InclusionCache.Models.mapBase` and `withReader`
transport the actual cache entries through these laws.

`Shared.Model.enlargeReconciled` constructs the canonical returned target,
original-owner family and dependency cache from the previous reconciled model.
`Live.Collection.enlargeReconciled?_models` also derives every complete frame's
descriptor revalidation. Its public `Enlargement.reconciledModel` is ready for
another enlargement. `preserveReconciled` and `reconciled_root` preserve values,
polynomials and selected-root agreement. `Collection.preserveReconciled_twice`
uses the common predecessor-inclusion composition theorem `preserve_pair`.
`Enlargement.ordered` proves positivity and the strict bound below every old
positive target value for the actual live packet, given any reference model of
the base.

`Enlargement.realizeReconciled` constructs the initial factory model internally.
`realizeReconciled_model` accepts a model returned by any previous reconciled
enlargement. One ordinary partial reader realizes original owner inventories,
requested old and fresh values, inherited provider coefficients and the new
positive parameter. It uses the same specialization proof as the ordered API.
`reconciled_coefficient` retains the canonical base equality needed to compose
prescribed real values along subsequent predecessor inclusions. This remains
the relative semantic route and retains the direct replay/export obligations.
The importing `ReconciledEnlargementTests` derive two successful live calls over
an actual Liouville history and fix its coefficients after both calls. The
reversed two-provider regression remains conditional on an actual validated
target history; it assumes no source realization or cache agreement.

`Split.build?_spec` proves that each successful persistent split replaces
the level's defining polynomial by a cofactor of positive degree strictly below
the previous one. Consequently, along successive splits of one level of initial
degree `d` there are at most `d-1` nontrivial splits, and summing these bounds
over a fixed tower bounds its splits. These counts are complexity remarks
derived from the one-step decrease; no separate theorem states them, and they
do not bound future adjunctions or the cost of repeatedly recomputing a local
split.

For base enlargement, let `R/B` be the supplied ordered algebraic real
closure. If the initial ambient field was merely real closed (for example
`ℝ` over a real transcendental base), first replace it by its algebraic
subfield `U` from `Union.realClosed` below and call that field `R`. Form
ordered `R(δ)` with `δ` positive infinitesimal over **all** of `R`, and apply the same existence contract to obtain `R'`. The composite
`R → R(δ) → R'` preserves previous selected roots and their order literally.
Prove `R'/B(δ)` algebraic using algebraicity of `R/B` and transitivity.
Rebuild computational stages as `B(δ)` followed by transported algebraic
levels; never append an infinitesimal after an algebraic level.

Enlargement agrees with the staged order. `exists_base_lower` proves that
every positive element algebraic over an ordered base has a smaller positive
base element, so an infinitesimal over that base is smaller than all positives
in its ordered algebraic extension. Given a stored suffix whose endpoint is the
context being enlarged, a reference model of the staged base in a real closed
field, an old tower model and a rational-function ambient,
`Tower.Context.enlarge?_ordered` gives the returned parameter's positive native
sign below every positive old value; `Tower.Shared.enlarge?_ordered` gives the
same for a shared packet from a real closed base reference model. Given the
same suffix endpoint, an initial base model and an old tower model in one real
closed field that agree along the suffix embedding, and a model of the
infinitesimal base conversion, `Tower.Context.enlarge?_preserves` preserves the
old model through the returned conversion. Prove this algebraic bound locally, along
with descriptor preservation under the embeddings; do not silently assume a
uniqueness-of-real-closure theorem. Enlargement changes the fixed base for
the union construction below.

## Complete roots and termination

`Yun.decompose_sound` proves the computational owner's new characteristic-zero
Yun recurrence correct using derivative, gcd and exact-division correspondence.
Its executable termination premise and this theorem both require the ordered
coefficient field (or an explicit characteristic-zero field hypothesis); the
contract does not extend to arbitrary positive-characteristic fields.
Nonzero output has `F=u*∏ fᵢ^mᵢ`, `u≠0`, positive distinct multiplicities,
nonconstant squarefree pairwise coprime factors, and
`degree F=∑ mᵢ*degree fᵢ`. Zero is a separate result; constants have no
factors. Product equality alone proves neither multiplicities nor completeness.
Yun's remaining-multiplicity measure decreases even when an iteration emits
nothing and the current polynomial's degree does not decrease.

For `roots f = S`, `Tower.Context.roots_correct` (composing `roots_all`,
`roots_spec`, `roots_sorted` and `roots?_success`) states:

```text
S = all  iff  F = 0.
If S = finite [(a₁,m₁),…,(aₖ,mₖ)], then F ≠ 0,
  eval a₁ < … < eval aₖ,
  ∀ x : R, F.eval x = 0 ↔ ∃ i, eval aᵢ = x,
  ∀ i, 0 < mᵢ ∧ mᵢ = F.rootMultiplicity (eval aᵢ).
```

Outputs may extend the coefficient tower; use their common ambient model and
explicit embeddings. Nonzero constants give the empty finite result. The
`all` case has no finite list of multiplicities. Do not require the real
multiplicities to sum to `degree F` when nonreal roots exist.

Prove coverage through capped root-bound attempts, capped bisection and full
derivative sign determination on every unresolved interval. No finite bound
is required for success of the complete fallback; a finite bound does not
imply dyadic separation. Root split points are emitted once, removed by
certified deflation, and excluded from pending open intervals. Restore Yun
multiplicities, use the proved guarded root comparator, and prove no omitted
roots or duplicates. Query/BKR correctness is consumed through the
preceding companions, not reproved as a new analytic foundation here.

Every executable definition is total in Lean: by structural recursion, by
well-founded recursion on list length (`Merge.merge` and `Merge.mergeRuns`
in the root merge sort), by an explicit fuel bound, or, for the sign and
approximation search of a registered constant, by recursion on caller-supplied
accessibility proofs. A fuel bound may be spent without error: capped bisection
that exhausts its node budget (`traverse?_stopped`) hands the remaining frontier to complete isolation. The
`_success` theorems state termination as a successful return, each under the
premises it states (packing, for example, needs a retained scalar fact): `Context.roots?_success`, `Yun.decompose_sound`,
`Algebraic.Packing.build?_success`, `Algebraic.Packing.Inverse.build?_success`,
`Conversion.Model.adjoin_exists`, `Conversion.Model.extend_exists`,
`Context.enlarge?_exists`, `Context.collect_success`,
`Context.model?_isSome` and `Sample.Family.sectorBetween?_success`. Their
fuel bounds follow the recursive measures: tower induction for
coefficient decisions, degree for Euclidean loops, remaining multiplicity for
Yun, fixed finite bounds for Cauchy attempts and bisection, finite BKR recursion
and literal size for replay. Every valid polynomial has a complete output;
there is no cofinal schedule of global resource limits and no user threshold.
The only unbounded searches are the predecessor transcendental sign and
approximation refinements, whose accessibility proofs come from ordered-fn's caller approximation laws. Prove
termination of transport by predecessor DAG order and persistent splitting by
the strict defining-degree decrease. A polynomial's root existence alone does
not establish executable termination.

Raw constructors check mathematical stage, descriptor and context conditions,
returning `Option`; prove rejection/acceptance exactly characterizes those
declared conditions. Registry loading retrieves supplied oracle laws; it does
not decide convergence, relative transcendence or equality of arbitrary
constant descriptions. Replay is a Boolean check of supplied finite result evidence,
with separate soundness/completeness under its coefficient facts. Neither
boundary changes the total coefficient arithmetic. An internal invariant
failure is a bug to exclude by proof, not an allowed failure of `roots`.

At real-constant levels, total order requires caller-supplied certified
approximations, convergence and transcendence relative to the embedded
preceding field. Transcendence of `π` and of `e` over `ℚ` (Mathlib's
`Real.transcendental_pi` and `Complex.transcendental_e`, stated over `ℤ`,
with the results over `ℚ` via `IsFractionRing.isAlgebraic_iff` and, for `e`,
the pullback along `ℝ → ℂ` using `Complex.ofReal_exp`) does not give the
joint condition for `ℚ(π,e)`, which is their algebraic independence; the
pinned dependencies prove it only conditionally on Schanuel's conjecture. At
the `e` stage of a `π`-then-`e` tower, the `transcendental` argument of
`RealPrefix.Model.register` requires a proof that `e` is transcendental over
the embedded field `ℚ(π)` (see the tower rule in hex-real-closure's Phase 4
section). Named demonstrations
remain conditional on caller evidence; this companion supplies no analytic
provider. Optional bounded sign attempts have separate soundness from finite
certificates, but cannot be installed as coefficient field operations.

## Compatible algebraic union

Fix the ordered base `B` and its embedding into supplied real closed `R`.
Take all finite compatible algebraic towers inside `R` with that base map.
Finite collections of towers have a common finite extension by adjoining
their generators in `R`. Prove selected-root presentations can describe the
needed algebraic generators: in characteristic zero their minimal polynomial
is squarefree, and a full Thom descriptor singles out the chosen root.
This is semantic existence. Executable total root production additionally
uses the exact coefficient structures and the termination proof above.

Identify presentations by equality in compatible extensions, prove coherence,
and embed their union `U` as the subfield of `R` consisting of elements
algebraic over `B`. Prove both inclusions, arithmetic/order compatibility and
`∀ x : U, IsAlgebraic B x`. An arbitrary chosen chain of towers is insufficient;
the system must contain all finite adjunctions (or prove the corresponding
closure property).

For `x≥0` in `U`, take an ambient square root (zero separately, the positive
root when `x>0`); it is algebraic over a finite tower containing `x`, hence
over `B`, so lies in `U`. For an odd-degree polynomial over `U`, put its
finitely many coefficients in a common tower. Its ambient root is algebraic
over that tower and hence over `B`. These are `Union.square` and `Union.odd_root`;
`Union.realClosed` itself is Tau Ceti's `algebraicClosure.isRealClosed`.
If the supplied `R/B` is algebraic, also prove `U=R` under the embedding.
A finite tower is not asserted real closed, and this relative construction
does not establish existence of `R` independently of the foundation.

## Finite-sign realization

The tower owner constructs sections/sectors; this companion proves their
meaning. Fix an ordered field `F`, `ι : F →+* ℝ` with `StrictMono ι`, real
boundaries `a<b` (possibly infinite), and a finite family `Q ⊂ F[X]`.
Boundary elements must belong to a specified compatible real algebraic
extension of `F` or be supplied as real coefficients with their embedding
laws. A symbolic model extends the same ordered coefficient/boundary field;
its infinitesimals and algebraic choices have compatible ambient embeddings.
For a separate tactic accepting finite real coefficient evidence without
relative transcendence, its proof-level instance may take `F=ℝ` with the
identity embedding and those evidence hypotheses. This does not equip all reals
or formal constant syntax with an executable ordered-field instance. Such finite
realization soundness does not itself require relative transcendence.
There is no embedding of its full non-Archimedean field into `ℝ`.

A sector certificate includes boundary order and completeness/adjacency:
no nonzero member of `Q` has a root in the open cell. Zero polynomials retain
zero sign. It records the sample's strict cell membership and all requested
signs. `Sample.realize` concludes

```text
∃ x : ℝ, a < x ∧ x < b ∧
  ∀ q ∈ Q, sign ((q.map ι).eval x) = certifiedSign q.
```

Omit an inequality at an infinite endpoint. Include any parameter equations,
root selections and guards used to interpret `Q`; if those parameters are
symbolic, the conclusion existentially quantifies their real realizations
as well. Fixed real constants remain fixed. An infinitesimal literal alone
cannot discharge this existential.

For native towers, `Hex.RealClosure.Tower.Sample.realize`
(`HexRealClosureTheory/SampleRealize.lean`) proves the joint membership-and-sign
conclusion over a supplied model. For every cell `region` of a complete family
`Sample.family parent Q` and every model `original : Model parent K` in a real closed
ordered field `K`, taken as `ℝ` here, it gives one point `x` with `region.Mem original x`,
at which the sample's native membership check `region.sample.cell.contains` succeeds, and
both its ordinary signs `region.sample.signs Q` and its infinitesimal signs
`region.localSigns Q` equal the signs of the interpreted members of `Q` at `x`.
`Region.Mem` is the strict inequality at each finite boundary, omits it at an infinite one,
and is equality with the root for a section. The parameter equations, root selections and
guards that interpret `Q` are laws of the hypothesis `original`, not conclusions of the
theorem: the arithmetic and sign fields of `Tower.Model`
(`HexRealClosureTheory/TowerModel.lean:38-61`) and, for each boundary, its selected root
through `Root.denote_selection` (`HexRealClosureTheory/TowerRoots.lean:51`).
The symbolic-parameter clause is not covered. The parent's base may contain
infinitesimals, and the deferred statement realizes those symbolic parameters at real values
jointly with the interpretation obligations above and the cell's signs. Native samples over
such a parent exist; what does not exist is a data shape recording, for a sample over a
symbolic parameter, the finite evidence of that joint real realization, so the clause has no
statement yet (`reports/deferrals/HexRealClosureTheory.md`). Of the theorems listed under
`Sample.specialize` below, `Specialize.realizeReplay` takes an ordered embedding into `ℝ`
and a checked single-level replay, and `Specialize.exists_nested_selected` a descriptor
and sign evidence over `RationalFn (RationalFn ℝ)`; neither covers that clause.

For `r+ε`, with `r` real and coefficients interpreted in `ℝ`, write the finite
Taylor polynomial `q(r+t)=∑ cⱼ tʲ`. A nonzero `q` has a first nonzero `cₖ`;
for all sufficiently small positive real `t`, the sign is `sign cₖ` by
continuity of the remaining factor. Identically zero polynomials stay zero.
The ordered-fn lowest-coefficient rule gives the same symbolic sign. Intersect
finitely many neighborhoods and include `t<b-r` when the upper boundary is
finite; for a left sample `r-ε`, require `t<r-a` at a finite lower boundary
and include the parity factor from `t↦-t`. This proof uses
real continuity and finite coefficients without constructing a real closure
of a Hahn field. For `±1/ε`, use leading-coefficient signs and degree parity,
a common real tail bound and finite boundary inequalities. Ordinary midpoint,
ray and whole-line samples have direct membership proofs.

`LocalSign` (`HexRealClosureTheory/LocalSigns.lean`) implements this
rule for finite families of real polynomials. `right q r` is the sign of the
lowest nonzero Taylor coefficient of `q` at `r`. `left`, `atTop` and `atBot`
give the `r-ε` and `±1/ε` signs with their parity factors. The theorems
`exists_right`, `exists_left`, `exists_atTop` and `exists_atBot` realize a
whole family's signs at one real point of the cell, and the `_nhds` forms
(`exists_right_nhds`, `exists_left_nhds`, `exists_atTop_nhds`, `exists_atBot_nhds`)
give one common real neighbourhood or ray. On a root-free cell the `*_of_rootFree`
theorems give the same signs at every real point. `right_eq_of_derivative`
and `left_eq_of_derivative` compute these signs from the vanishing pattern and
first nonzero sign of the iterated derivatives at `r`. These are ordinary
sign-at-root facts for a selected real root `r`, so a checker that certifies
signs at `r` supplies an infinitesimal sample's real witness without
constructing any field that contains `ε`. The definitions, the
derivative lemmas and the one-sided `exists_right`/`exists_left` forms hold
over every ordered field. `Root.rightSign`/`leftSign` and
`Sample.Region.localSigns` (`HexRealClosure/SampleSigns.lean`) compute the
`r±ε` signs natively at a root boundary. For every cell of a complete family
`Sample.family parent Q` of the same polynomials, `Family.localSigns_eq` proves
that they equal the ordinary cell signs under any ordered real closed model.
Outside such a family they are only the signs just inside the boundary. The `±1/ε` signs need only
leading coefficients and degrees. These lemmas take explicit real premises.
Identifying an actual sample's recorded signs with them is the consumer's
check.

Nested algebraic samples require the following **local** specialization
lemmas, not an unlisted model-completeness or transfer theorem.

Query transport, `Transport.query_check` (with `Transport.Finite.replay_check`
for BKR replays): a real interpretation of the finite guarded coefficient
and endpoint data which preserves the recorded arithmetic identities,
equalities, signs and nonzero guards transports an accepted query replay to
a valid real query with its claimed integer `Γ.count`; `Tarski.check_rootSum`
identifies that integer with the real query count. `Transport.query_check`
takes a source check with `EndpointSigns.ofSign`, a reader preserving `0` and `1`
and `QueryData` for the reached arithmetic, including finite-endpoint Horner
evaluations; `Transport.Finite.replay_check` takes `Transport.Finite.ReplayData`: head
preservation, `QueryData` for every stored moment at every node, and the BKR
preparation, product and reduction data. For a guarded ring
homomorphism on a coefficient subring (`CoefficientMap`) with domain membership,
zero reflection and sign agreement on the finite inventory,
`TarskiCertificate.check_map` and `SignDet.Replay.check_map`/`table_rows_map` give
the same conclusion. This is a finite-data
lemma; no field hom on all raw expressions is required. Include every leading
coefficient, positive scale, endpoint order/nonroot and squarefreeness witness.
It applies both to small-parameter specialization and to evaluation of
polynomial representatives at an already realized selected algebraic root.
In the latter case zero identities hold at that root, not necessarily as
literal identities over a rational-function field.

Query specialization, `TarskiCertificate.specialize_near`: for a finite
accepted Tarski replay `Γ` over `F(ε)`,
with `F` ordered-embedded in `ℝ` and signs certified by the lowest-coefficient
rule, there exists `η>0` such that every real `0<t<η` preserves its guards,
including survival of every denominator of its rational functions (`Regular`), and

```text
TaQ(f_t,p_t;I_t) = Γ.count.
```

Collect every nonzero rational-function sign used in the replay. Their lowest
nonzero coefficients give one finite real neighborhood. Polynomial identities
specialize identically after denominator guards; apply query transport.
This specialization is only on the finite guarded data, not a field hom
`F(ε) → ℝ`. In a supplied symbolic ambient model, query soundness also gives
`Γ.count=TaQ(f,p;I)`, recovering the computational SPEC's relative
query-specialization contract. `specialize_near` takes a certificate accepted
with rational-function coefficients and endpoints under the native
infinitesimal sign and `EndpointSigns.ofSign`, and concludes acceptance of the
specialized certificate with the same integer on one positive neighborhood;
`Specialize.finite_fractions_map` supplies denominator survival for the finite
inventory, and `Tarski.check_rootSum` over `ℝ` gives the displayed equation.
`Descriptor.specialize_near` and `SignDet.moment_specialize_near` carry the same
guarantee: on their neighborhood every denominator in the descriptor's and the
moment certificate's finite fraction inventory survives (`Regular`).
`SignDet.Replay.table_near` preserves acceptance and every count lookup of a BKR
replay, not merely an invertible submatrix.

`Sample.specialize` (remaining; no declaration has this name, and the relative
theorem below is not proved for arbitrary finite acyclic tower replays). The
existing theorems are the count-one single-level `Specialize.realizeReplay`,
`Specialize.exists_nested_selected` for a checked selected root with
`SelectedSigns` over `RationalFn (RationalFn ℝ)` (two successive infinitesimals),
`Tower.Sample.realizeModel` for finite inventories and selected replays over a
native tower with a base realization and a supplied real closed model of the
parent, and
`Tower.Live.Collection.realizeClaims` for the checked nested claims of an actual
gather. For a finite acyclic tower replay, collect lower-level
coefficient obligations recursively. At each algebraic adjunction preserve
the joint selected condition: the defining polynomial, descriptor and every
consumer constraint must hold at **one** real root. A single joint table
with a positive filtered count suffices. Alternatively, transport tables
sharing the same descriptor's count-one filter at the same parameter choices;
uniqueness identifies their roots and combines their sign claims. Different
descriptors require checked re-encoding/root equality before this combination.
Thus already certified `signAt` tables can supply joint evidence without
rerunning sign determination. Separate existential roots for individual
signs without a common unique selection are insufficient.

Transported equal roots, nonzero guards, parameter equations and cell
boundaries belong to that same finite evidence. For multiple infinitesimals,
specialize earlier levels first, then choose the next sufficiently small
positive parameter; its neighborhood may depend on all earlier choices.
For algebraic levels evaluate representatives at the selected real root and
apply query transport to the next level's query identities and zero/sign
certificates. This yields the relative contract from the computational SPEC:

```text
ValidTowerReplay Γ ∧ Realizes model Γ →
  ∃ (t₁,…,tₙ : ℝ) (α₁,…,αₖ : ℝ),
    (∀ i, 0<tᵢ) ∧ Φ(t₁,…,tₙ,α₁,…,αₖ).
```

Here `Φ` is exactly the finite recorded conjunction of equations, guards,
selected-root conditions, cell inequalities and requested signs over the
fixed real-embedded base. `Realizes model Γ` means the supplied compatible
ambient embeddings interpret each context and every recorded claim correctly.
Input interpretation and lower checker laws are explicit hypotheses.

Also prove realization from base evidence alone: acceptance of this finite syntactic replay,
together with its authenticated real base-coefficient evidence, implies the same
real existential **without** a supplied `Realizes model Γ`. The proof derives
whatever model, inventories and correspondence it needs from that evidence. It
may construct symbolic references with `Ambient.ofField`, because ordered
real-closure existence is proved in the Tau Ceti pin. It may equally interpret
the replay directly in `ℝ` through query transport, small-parameter
specialization and count-one table correspondence. The relative corollary
additionally identifies the realized signs with the symbolic denotations. This
theorem is required for consumers of frozen tower replays with infinitesimal
coordinates. A consumer whose samples are `r±ε` or `±1/ε` over fixed real
coefficients can instead check signs at the selected real root `r`, or leading
coefficients, and apply `LocalSign`.

`Sample.realizeReplay` is the native-context form: it is stated over an actual native context `parent`
and `following : parent.origin.base.Realization`. Its accepted evidence is
finitely many checked descriptors, `Sample.Frozen` packages (a descriptor,
queries `qs` and `SelectedSigns d qs`) over `parent`, and packing records at
every selected level of the context's stored suffix (`Origin.Packings`). A
`Sample.Packing d` retains an original polynomial, its retained
representative, the cached sign and the checked joint replay of
`[representative, original - representative]` at `d`; `Packing.ofAlgebraic`
converts each kernel-assembly `Algebraic.Packing` record at the native level
adjoining `d`, including canonical zero. The theorem returns one ordinary
reader with a closed arithmetic domain. That reader fixes every inherited real
coefficient and agrees with native signs and zero tests on the requested values
and on every reached inventory: each standalone descriptor replay, and each
package's joint replay and descriptor replay. Each descriptor has exactly one real
root of its interpreted head in its interpreted interval with its Thom signs.
Each package has exactly one such root with the Thom signs followed by its
recorded query signs. The same reader binds the tower's own coordinates: every
stored parameter is positive, and every selected level's generator and
coefficients lie in the domain, the generator being a root of that level's
interpreted descriptor with its Thom signs, its coefficients read through the
actual suffix embedding (`Suffix.Bound`). At that generator every packing
record of the level has its original polynomial equal to its representative,
with the recorded sign (`Suffix.Packed`), so a canonical-zero packing retains
its original equation. `Model.extend_packed` retains these per-level clauses
of `Tower.Model.adjoin_inventory` through the suffix. `Sample.realizeTower`
(no packing records) and `Sample.realizeFrozen` (final-context clauses only)
are its projections. The theorem realizes whatever finite family it receives;
showing that this family covers every obligation a consumer's replay reached is
the collector's and exporter's obligation below.

`Transport.Inventory` enumerates the literal native coefficients, reduction
scales and quotients, remainder-chain rows, endpoint evaluations and interval
comparisons of a descriptor and every node of its retained BKR replay. Each
recursive edge uses the checker's actual `take`/`drop` query slices. Its
constructors derive `DescriptorData` and `ReplayData` from a closed coefficient
interpretation and membership, sign agreement and zero reflection on this
finite list; native expressions need no field structure.

`Transport.Finite` transports those same literal checks from reached arithmetic
operations without assuming `Transport.Closed`. `Transport.MomentData` records the actual
binary-power trees and left-associated product fold. Its `NodeData` and
`ReplayData` retain optional preprocessing/reduction witnesses and the exact
positional child slices. `DerivativeData` records each reconstructed derivative;
`DescriptorData` combines that sequence with the original count-one replay.
The finite checker and cardinality theorems retain the same integer evidence.
The checked-descriptor and selected-sign theorems select one common target root.
The `of_closed` constructors derive the finite premises; existing closed-domain
APIs are corollaries of the finite theorems. An importing ordinary-real test
identifies the unique count-one point satisfying the descriptor
row and whole additional recorded sign vector from explicit finite data.
Its identity-interpretation example derives that data from the actual retained
inventory and consumes the closed-to-finite compatibility constructors.
A nonempty moment test transports its reached powers and products through a
reader that changes 2 to 3 and agrees at 0 and 1. No closed domain containing
the unit supports that reader, since it fails addition at 1 + 1.
`Sample.realizeReplay` constructs this arithmetic data for replays and
packing records submitted in the final context.

`Tower.Model.adjoin_inventory` chooses a native representative of the minimal
polynomial classically and feeds it to the actual joint producer before
quantifying the interpretation.
Membership and sign agreement on `adjoinCoefficients` suffice to interpret the
selected child root, preserve the requested child signs in the next stage's
native input form, and return a partial coefficient interpretation on the
child's actual semantic field. The finite
sign conditions supply zero reflection; closure derives all intermediate
arithmetic. The returned interpretation contains every inverse whose interpreted
value is nonzero, with the corresponding inverted value. Source nonzero alone
does not suffice. `Model.extend_inventory` composes this construction through an
arbitrary finite stored algebraic suffix, retaining every preceding domain
coefficient exactly.

`CoefficientMap.comp` composes partial interpretations on their actual domains.
`fractions` substitutes surviving rational-function presentations, and
`parameterMap` evaluates them at one ordinary point. Its constant and
indeterminate laws preserve previously interpreted coefficients and interpret
the new indeterminate by that point. `exists_signs_parameter` obtains a small
positive parameter from the finite canonical coefficient inventory alone.
`native_parameter` retains the original native field dictionary while carrying
all old domain coefficients into the new stage.

`Chain.Realization.exists_interpretation` follows the actual stored provider
history through any number of successive infinitesimals. It specializes only
the finite inventory required by the following stage and retains every
coefficient inherited from the caller's real prefix at its supplied real
value. `Model.baseEquiv` identifies the native base with its whole actual
semantic field; `Model.realize_suffix` composes that finite interpretation
through the stored algebraic suffix.

`Context.realize` gives a partial coefficient interpretation on the native
model's semantic field, preserving the requested signs and all inherited real
coefficients. `Context.realize_values` derives the native symbolic reference
from the context's actual origin and provider history, returning an ordinary
reader and its closed arithmetic domain without an ambient-model input
premise. It constructs a symbolic ordered real-closed reference using
`Ambient.ofField`; this is the relative realization route. Deriving its
finite inventory from accepted frozen replays, over a supplied native context and base
realization, is `Sample.realizeReplay` above.
`Suffix.realize_values` states inherited-value preservation directly at the
known suffix embedding; `Suffix.realize_packed` accepts the nominal base
returned by the provider constructors. The `realValue_real`, `realValue_infinitesimal` and
`realValue_pack` lemmas introduce the fixed-coefficient predicate.
The concrete registered-constant consumer builds a descriptor with the actual
shared root producer, retains the Liouville coefficient's supplied real value
and gives its stored infinitesimal a positive ordinary value.
A finite family shares this one reader. Simultaneous use across live
contexts uses `Shared.realize_values`: the actual gather factory and provider
history construct one ordinary reader, coherent original-owner restrictions
and their closed arithmetic domains. Native equality between transported values
implies equality of those reads. `Live.Collection.realize` covers the original
requested values, polynomial coefficients and every coefficient reached by
each retained descriptor's finite replay, preserving all their signs at once
and reflecting zero on those inventory operands. This supplies the agreement
needed by `Transport.Inventory.descriptor_data`. Optional finite target
requests provide the same domain/sign/zero agreement for freshly computed
operands. A direct base-coefficient clause retains `shared.input.value b` at
its prescribed real value without a cast through the extracted origin.
The sample/export APIs must retain these ownership and membership conditions.

Infinitesimals added after selected roots enter a new staged base through checked
enlargement and suffix reconstruction. `Live.Enlargement.realize` constructs
one ordinary reader for all original-owner inventories, any finite requested
old computed values, caller-requested fresh expressions involving the new
parameter, and the returned parameter itself. Every requested fresh sign is
preserved and its zero guard reflected. The parameter is positive;
the pre-enlargement reader is its pullback through the actual predecessor
inclusion, with a closed arithmetic domain and the original requested signs.
The same reader fixes each original provider coefficient through
`previous.value (original.shared.input.value b)` at its prescribed real value,
with no origin cast or native equality premise. It also retains all inherited
real coefficients of the new origin and identifies any values equal in the
enlarged context. `Enlargement.realize_model` accepts
the preceding canonical factory model, so it can be used after further
enlargements without a new gather. This specialization chooses a new ordinary
reader for the requested finite inventory; it does not extend an earlier
chosen ordinary reader. Consumers must re-request their previous computed
operands to retain their finite constraints.
The caller supplies actual gather/enlargement results and provider history,
without an ambient model or independent agreement assumptions. This is the
relative semantic route; it constructs symbolic ordered real-closed references
internally. Enlargement rebuilds every native context as one staged base of
real constants and infinitesimals followed by an algebraic suffix, so
`Context.realize_values` applies to the supplied inventory of a context whose
infinitesimals were added after selected roots. The interleaved exporter
`Live.Collection.realizeReplay` follows the retained inclusions natively into
the shared target of an actual gathered collection. It uses the actual frame
transports, whose descriptors are checked again against the target's binding
and whose raw data is each original descriptor mapped through its owner's
inclusion (`Collection.frame_descriptors`). Its one reader is an interpretation
of the gather's canonical target model (`Shared.Model.realizeReplay`, through
`Sample.realizeModel`), so it satisfies every owner law of `Shared.Realized`.
It also binds the target's parameters, levels and packing records and realizes
every refreshed descriptor (`Collection.Exported`). Pulled back through each
owner's inclusion, it realizes that owner's original frame descriptors and submitted
selected-sign replays, with the owner's native signs and zero tests on their
reached inventories (`Collection.OwnerRealized`). For every selected root in
the request it reads the carried child generator as a root of the refreshed
predecessor descriptor with its Thom signs (`Collection.Selected`, from
`Model.read_root` on `selectionValues`). `Live.Enlargement.realizeReplay_model`
gives the same laws after an enlargement from the ordered canonical predecessor
model, together with every law of `Enlargement.ModelRealized`: the
predecessor pullback and its signs, fixed predecessor representatives of the
provider coefficients, and a positive returned parameter.
`Live.Enlargement.realizeReplay` is the first-enlargement form from a gather.
`Collection.realizeReplayWith` gives the laws of `Collection.realizeReplay`
(without `Enlargement.ModelRealized`) for any lawful canonical model
(`Shared.Model.Lawful`). `Enlargement.realizeReplayWith` adds every law of
`Enlargement.ModelRealized` for a lawful canonical model of the enlarged target
whose parameter reads as the ambient infinitesimal and whose predecessor
inclusion is aligned with the lifted predecessor model. Reconciled gathers use
the same exporter through `Collection.realizeReconciledReplay` and
`Enlargement.realizeReconciledReplay_model`.
Owner obligations (`Request.Obligations`, a `Live.Reached` per request
position: a `Sample.Obligations` of guards and selected-sign replays, and
`Origin.Packings` at the levels of the owner's own stored suffix) are realized
through each owner's inclusion. At every level of an owner's stored suffix,
the level's generator, read back through the owner's inclusion and the
remaining suffix embedding, is a root of the level's descriptor at its
coefficients read through the actual embedding, and every packing record at
the level holds there (`Origin.Bound`, `Origin.Packed`). The proof,
`OwnerReader.levels_packed` over `Model.levels_packed`
(`adapters/HexRealClosureTheory/OwnerLevels.lean`), holds at any
interpretation of the reader's canonical owner model: each level generator's
model value is the descriptor's root at the source model, and
`Model.read_mapped_root` transfers its defining equation, endpoint
inequalities and derivative-query signs to the reader. The derivative queries
stay source polynomials, mapped coefficientwise into the owner (`mapPoly`) and
evaluated at the generator there; the exporter agrees with native signs on
those evaluations (`Suffix.levels`).

The nested exporter/checker (`adapters/HexRealClosureTheory/SampleExport.lean`)
supplies the record of reached obligations. A `Sample.Claim` is the sign of
a value, the sign of an arithmetic expression, the signs of further queries at
a checked descriptor's selected root, or a packing record at a checked
descriptor. `Sample.check?` checks claims
natively. It returns the `Sample.Obligations` it reached: every value whose
native sign it consulted, the `Sample.Frozen` replay built by
`Descriptor.buildSigns` for every selected claim, and each packing record's
joint replay and coefficients. `Nested.check?` checks every owner's claims in one pass;
`Nested.export?` and `Nested.exportReconciled?` then gather the owners.
`Live.Collection.realizeClaimsWith` submits exactly the reached obligations to
the exporter at any lawful canonical model, so coverage of the submitted
claims holds by construction: one reader satisfies every exporter law, every
final-context claim, and every owner's claims pulled back through its
inclusion. `Collection.realizeClaims`, `Collection.realizeReconciledClaims`,
`Enlargement.realizeClaims_model` and
`Enlargement.realizeReconciledClaims_model` are the ordered, reconciled and
enlargement entry points. `Sample.holds` is the checker's soundness: a closed
reader (`Transport.Closed`) satisfying the reached obligations satisfies every
accepted claim.
`SampleExportTests` runs the checker on nested `√2`, `√√2` and infinitesimal
owners with final-context sign and selected-sign claims, rejects false
claims, and derives the joint conclusion from an accepted export.
This exporter/checker is a library interface, not the route of the `rcf`
tactic: no module of the `HexRealTactic`, `HexRCF` or `HexRealCoefficients`
libraries imports `SampleExport` or `SampleComplete`, directly or transitively.

A reached packing record is a third claim, `Sample.Claim.packing`, carrying a
`Sample.Packing d` at a checked descriptor `d` of its context;
`Sample.Packing.build?` builds one natively for a caller-supplied
representative and accepts only a zero difference at the selected root. The
checker reaches the record's joint replay and its original and representative
coefficients, and the claim holds at a closed reader: `d` has exactly one root
of its interpreted head in its interval with its Thom signs, and at that root
the original polynomial equals the representative with the recorded sign
(`Sample.Packing.Equation`). Records at an owner's descriptor are owner
claims, realized at its root through the owner's inclusion; records at the
levels of an owner's stored suffix enter as the `packings` of its
`Live.Entry`, and `Origin.Packings.build` chooses them per level descriptor.
`Live.Collection.packed` reads a final-context record at the refreshed
descriptor of a selected root at that root's carried generator.

Consumer-level coverage records the arithmetic that produces a claimed value.
A `Sample.Term` is the expression a consumer builds with the context's
operations (leaves, natural numbers, `+`, `-`, `*`, negation, inverse and
quotient). `Term.check?` evaluates it natively in one pass and returns the
guards its arithmetic reached: every leaf, the native result of each
negation, inverse and quotient, and each quotient's divisor. It accepts only
when each negation, inverse and quotient satisfies its native identity
`-a + a = 0`, `a⁻¹ * a - 1 = 0` or `(a / b) * b - a = 0` with a nonzero
divisor, so an inverse of zero or a division by zero is rejected. `Term.read_check` proves
that a closed reader agreeing on those guards reads the native value as the
same expression in ℝ over the read leaves. A `Sample.Claim.term t s` claim
holds when the reader reads `t`'s native value as `Term.real` and that real
has sign `s`. The packings the context's arithmetic performs while
evaluating a term are covered by the reader's closure (`Transport.Closed`), so
a term claim needs no packing records.

The `Algebraic.Packing` records a consumer's native arithmetic retains enter
the same claims. `Sample.Native d` is the kernel-assembly record at the
native level adjoining `d`, and `Native.build?` retains the record of one
native packing. `Native.toPacking` routes it through `Packing.ofAlgebraic`,
`Native.claims` makes the routed records packing claims, and
`Origin.Packings.ofNative` routes per-level records into an owner's suffix.
`Native.value_eq` proves that a record's value is the extension's native
packing of its original polynomial, the operation behind the extension's
arithmetic, and `Native.reduced` proves that a routed record's representative
is the native reduction of that polynomial (`Sample.reduce d`), unlike
`Packing.build?`, which certifies only root equality for the representative it
is given. These theorems specialize finite sign
conditions rather than embedding a whole infinitesimal field into ℝ.

These induction and transport lemmas are local proof deliverables. They
preserve finitely many infinitesimal inequalities, never their universal
scheme simultaneously. The exporter constructs the requisite finite evidence or chooses an
ordinary-point backend with a direct membership/sign proof.

The [coverings literal format](../../HexCoverings/SPEC/hex-coverings.md#literal-samples-and-checked-export)
can receive denotation-preserving exports of rational-base algebraic samples.
An actual transcendental/infinitesimal coordinate needs a richer downstream
format or a separately checked finite-sign replacement; the latter is not
equality-preserving export. Future real-valued tactics consume only the
transitive evidence needed for the final real coefficient/realization claims,
retaining every prerequisite guard. No tactic integration is implemented here.

### Original packing equations

This subsection and the two following it describe the ordinary-kernel assembly
interfaces of the experimental automatic kernel-proof generation contract
([Checking and proof-generation contracts](#checking-and-proof-generation-contracts)).
Where they say an exporter, collector or generator "remains required" or
"must" construct premises, that requirement belongs to the deferred contract,
not to the released library. The proved theorems they name are proved as stated.

Fixtures cited below as `KernelReplay.*` link to their sources. Those under
[`conformance/KernelReplay/`](../../conformance/KernelReplay) build with the
conformance suite; the others are at revision `50b0c538e`.

`Algebraic.Packing` retains each original polynomial and its exact native
packing, including canonical zero. The record binds the computed representative
and cached sign to a checked joint replay for the representative and the
original-minus-representative equation. Scalar cache entries alone do not
retain this information on successful, constant or zero paths.

`Element.replayPack` and the eight `ReplayOperations` dictionaries preserve
native arithmetic literally while requiring an original-key record at every
call to `replayPack` in ordinary-kernel assembly. Native embedding, generator
constructors and numeral instances require explicit exporter routing to enter
that boundary. `KernelReplay.collectMany` routes supplied facts to typed scalar,
packing, cached input-sign and inverse inventories. A missing scalar fact stops
at `Element.missing` and a missing original packing at `Element.missingPacking`,
so the two are requested with different kinds, each retaining the actual context
and original polynomial. Input-sign and inverse requests also retain their
boundary kind and exact stored operand. A supplied record enters an inventory
only when its kind and owner match the request.
It resolves packings needed to authenticate a polynomial key before collecting
that key's outer record. Compiled missing-record fallback remains ordinary
native arithmetic, so this is an assembly boundary rather than an untrusted
compiled-replay checker.

`Packing.realize_many` constructs one selected target root realizing every
record's original equation and native sign. Its predecessor premises are the
actual finite `DescriptorData`, `ReplayData` and `Difference` operations;
neither a caller's ambient model nor universal `Closed` laws are needed.
The complete exporter must construct these reached premises recursively before
choosing subsequent algebraic roots or infinitesimal parameters. The scalar
collector does not synthesize them or prove completeness of an arbitrary
consumer's finite conjunction.

### Inverse equations

`Algebraic.Packing.Inverse` binds a nonzero native operand, its exact
native inverse candidate (`Element.invert`) and checked signs for the operand and the
operand-times-output-minus-one equation. `Inverse.eval_inv` proves the
inverse equation from the reached finite predecessor product and subtraction
operations, with preservation of zero and one. `Inverse.realize_many` chooses
one selected root for both ordinary
packing records and inverse records, preserving all their equations and signs.
`Packing.Inverse.Equation` provides a separate supplied-equation reader.
`Equation.readMemo?` binds the exact operand and output to the retained root
and checks the already supplied joint signs for the operand and its
product-minus-one equation. It does not compute an inverse candidate, gcd or
extended gcd. Its private constructor prevents unchecked equations.
`Equation.denote_inv` proves the field inverse law at the selected root under
a lawful predecessor interpretation; `Equation.atPoint` proves the original
packing equation, inverse law and both cached signs at the shared finite point
from reached replay and arithmetic data. Neither law requires the native
algorithm's literal candidate. The existing `Packing.Inverse` reader keeps its
stronger candidate-equality contract and recomputes that candidate; the native
`InverseFact` dictionaries still use that contract.

Canonical zero follows `Element.inv_zero` without an inverse candidate.

`Element.replayInv` supplies the legacy packing-only inverse boundary. The
`InverseFact` dictionaries described below additionally demand the inverse
equation. Constructing the reached predecessor premises remains an obligation
of the recursive finite-sign exporter.

With a lawful predecessor interpretation into a real-closed field,
`Packing.build?_success` derives native packing production from the retained
scalar fact for the exact reduced key. A tower model in a non-Archimedean field
is sufficient; an interpretation into ℝ is not required.
`Packing.Inverse.build?_success` derives production for a nonzero operand and
the exact native candidate, including sign-query success and the inverse
equation, from a linear pseudo-division or from the gcd/cofactor. `Packing.Inverse.produce_success` composes both actual
producers from that reduced-key fact, and `Packing.build?_bindings` and
`Packing.Inverse.build?_argument` prove literal key and operand retention.
The lawful predecessor model and presence of the reduced-key fact remain
premises; the collector must obtain the fact before producing the packing.
These totality theorems do not synthesize the recursive finite interpretation
required by the ordinary-real exporter.

### Cached input signs and inverse replay

`ValueSign` retains the actual stored input and a checked selected-sign replay
of its polynomial and cached tag. `Element.replaySign` requests that record
without repacking the input; ordinary-kernel assembly stops at
`Element.missingSign` on every missing key, including zero. Readers reject a
changed domain or query even when the represented value and honest signs agree.

`InverseFact` retains a packing record and its checked inverse equation in one
typed inventory. `Element.replayInverse` demands it for each exact nonzero
operand; zero follows the native branch. `Element.replayQuotient` retains that
inverse before its product's packing. Their equality laws identify the actual
native operation dictionaries, including the original immutable owner.

`Context.finitePoint` is shared by the packing, inverse and input-sign
`atPoint` theorems. Their predecessor hypotheses are reached finite descriptor,
replay and arithmetic data, plus zero and unit preservation.
`PackingArithmetic` lifts the next level's finite coefficient sums,
differences, products, scaling, natural casts, differentiation, descending
Horner evaluation and accumulator sums from retained original packing equations.
`Packing.lift_endpoint` combines those reached operations with cached signs at
the same selected point. The collector must explicitly retain input-sign
records for every nonzero head and remainder-row leading coefficient; native
replay does not request all these guards. The companion `PackingQuery`,
`PackingMoment`, `PackingReduction` and `PackingReplay` modules assemble full
Tarski and BKR replay premises at this shared point, including binary powers,
product accumulators, indexed reductions, derivative queries and the next
selected descriptor. Given `Packing.Inventory.NextData`, `advance` assembles
the next level's packing, input-sign and inverse premises at that same point,
without a globally closed reader on algebraic syntax. `NextData` requires keys
for record-construction differences and inverse products as well as replay
operations; native replay alone does not retain all of them. The collector must
retain the natural-cast keys required by every reached derivative degree.
`Context.finiteRead_natCast` derives each cast from its exact key and the
predecessor cast law.

`Packing.Inventory.level` collects the original descriptor and all three
record inventories before point selection. `BaseContext.Context.finite_data`
and `finite_point` construct the first algebraic level's predecessor reader
and finite premises directly from the validated staged provider history.
Their `extra` inventory retains the base support needed by all later levels
before the base interpretation is chosen, with domain and sign agreement as
conclusions. The recursive generator must collect that support before calling
the bootstrap. They cover any number of successive base infinitesimals, preserve all inherited
provider coefficients, and realize every supplied packing, inverse and cached
sign record at one ordinary point with the full root word. The caller supplies
no ambient tower model or independent finite-agreement hypothesis. These are
the direct bootstrap and local next-level assembly; generating the reached
premises recursively from the accepted tower conjunction remains required.

[`KernelReplay.FiniteData`](../../conformance/KernelReplay/FiniteData.lean) follows the finite structures, literal list members,
dependent bounded indices and optional certificate witnesses to assemble an
ordinary proof term. `leaves` preserves each obligation's local hypotheses and
instances for support collection. `buildClosed` checks the complete term with
the ordinary kernel and the standard axiom audit; missing evidence and resource
errors propagate. No native producer result is a proof rule.

`FiniteData.collectSupport` fills lookup obligations reached by finite transport
premises, including operations and leading guards that Boolean replay need not
reach. Each lookup retains its original inventory, immutable owner, original
packing polynomial or exact stored operand, and local hypotheses. Supplied
records are checked for their kind, owner and key, audited and ordinary-kernel
checked before entering the corresponding typed inventory. Inverse discovery
retains the operand polynomial without computing a native inverse candidate.
The type builder is rerun with the actual updated inventories. A complete
result includes a closed ordinary-kernel theorem abstracting the caller's
local variables and hypotheses; an unresolved result retains its exact
remaining leaves. Collection can therefore retain lookup support before a
reader is chosen without assuming its later arithmetic obligations. Predecessor arithmetic is supplied separately, so
lookup collection alone is not recursive context reconstruction or an
ordinary-real realization theorem for arbitrary interleavings.

`FiniteData.inputs` observes the reached polynomial sums, products,
subtractions, scalings, derivatives and evaluations before their premises are
discharged. Each `Leaf.coefficients?` list retains original source coefficients
and scalar operands, including operands removed by cancellation, and the
original polynomial of a leading-coefficient guard, with its
native coefficient type and local context. Discovery can use a local reader
before choosing an interpretation and returns no proof. A larger supplied
premise can hide internal operations, so predecessor-support collection must
traverse those premises. The ordinary-kernel cancellation fixture retains
`[1,2,-1,-2]` even though the sum polynomial has no coefficients.

`FiniteData.Prefix.ofData` retains a verified level's actual inventories,
predecessor reader and one selected point. `supplyAll` derives reached
arithmetic and replay premises from the exact retained records at this point;
zero needs no lookup, while unit and natural casts use their original constant
keys and predecessor cast proofs. Missing keys reject. Inventory search selects
only projections with the requested replay, product or difference head; an empty
inverse list needs no inverse-data projection. Retained inventory proofs keep
priority over predecessor reconstruction. A product obligation without an
inventory proof is passed to the predecessor once. Inventories with no field
of the requested head need not be inspected; in particular, opaque packing and
sign lists do not block a product proof from the predecessor. The reconstruction
controls check the exact original packing and sign projections, all five
inverse projections and predecessor delegation through the ordinary kernel
and independent checked-body axiom audits. `extend` constructs the successor's
finite data with this supplier and retains its point and reader.
The predecessor supplier can itself come from an earlier prefix. The
[`KernelReplay.FiniteLift`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteLift.lean) fixture generates nested arithmetic, complete
descriptor and successor-data proofs, checks the selected successor point,
and rejects a missing cast key. This assembly requires the inventories to be
closed before choosing predecessor points; it does not perform the general
support collection or interleaved context reconstruction.

`FiniteData.Base.ofClosed` retains the guarded base interpretation constructed
by the staged bootstrap. `Base.domains` uses the reader's proved zero, unit
and reached natural-cast memberships before searching the finite inventory.
Cast recognition visits coefficient arithmetic and native wrappers, without
traversing context signatures or dictionaries. A fixed total node budget and
visited-expression set bound this optional search. Reached natural casts are
candidate proofs: acceptance requires definitional equality of the complete
guarded proposition. A closed computation is accepted when definitionally
equal to a single reached cast; symbolic field identities and structural
arithmetic-membership proofs are not used by this hint search.
Matching leaves caller coefficient and interpretation metavariables unchanged.
`Base.bindAgreement` retargets the bootstrap's finite agreement to its shared
named reader and domain, preserving the original signs and support. Closed
agreements become ordinary-kernel-checked theorems; open agreements retain
their hypotheses for the enclosing kernel check.
`Base.supply` derives the reached polynomial
operation premises from exact coefficient and scalar domain memberships.
It elaborates the guarded reader before constructing the theorem application;
the enclosing ordinary-kernel check validates its actual operand and membership
arguments. Callers retain the guard and final-theorem kernel boundaries.
`agreementSupplier` supplies retained domain, sign, zero-reflection and leading
coefficient guards from the same finite base agreement. Original guards are
passed to suppliers before weak-head reduction, so their native polynomial
keys remain available. Each agreement lookup reduces its requested coefficient
once and compares each retained coefficient before constructing its membership
proof. The original complete guarded proposition is checked afterward.
Definitionally equal coefficients remain supported.
The [`KernelReplay.BaseLookup`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/BaseLookup.lean) checks literal and aliased membership
through 256 repeated padding entries, closed zero/unit/computed and symbolic
natural casts, and binding of closed and open choice agreements. It rejects
foreign or unspecified interpretations without assigning caller metavariables.
The fixture uses the default unfolding options, also checks the computed cast with smart
unfolding disabled, rejects a shared expression with 48 arithmetic layers within
the fixture's heartbeat limit, and exercises the composed membership/operation
supplier with coefficients outside the inventory. Unretained leading guards
and unspecified operation/leading readers remain rejected.
The [`KernelReplay.FiniteBase`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteBase.lean) fixture obtains
one interpretation over two successive infinitesimals, derives seven operation
shapes and a leading guard, and rejects an unretained coefficient.
Its cancelling sum keeps both original coefficient lists before choosing the
interpretation. This base supplier and the recursive prefix supplier require
the general collector to supply the complete dependency support first.
The [`KernelReplay.ProofAudit`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/ProofAudit.lean) compares reused axiom sets with uncached
collection, checks rollback when an unchanged declaration's dependency changes,
and rejects incomplete terms and corrupted membership arguments. It calls the
production base supplier for all seven operation shapes, including powers under
a natural-number binder. Repeated heartbeat comparisons run only when
`HEX_NATIVE_ASSEMBLY_TRACE` is set; an ordinary build runs the correctness checks
without them.

When the retained support contains an entire `Inventory.coefficients p` block,
`agreementSupplier` derives all its guarded coefficient memberships with
`Agreement.members`. It projects through syntactic list append and cons nodes
and closed, unapplied definition aliases, without enumerating the coefficients.
The retained block must match the original coefficient function, including its
dictionaries. The range retains the polynomial's structural size bound and standard natural
order; the complete guarded predicate must match, and caller metavariables
remain unassigned. Unsupported support shapes use the
existing membership supplier. These ordinary theorem applications retain the
same enclosing kernel and axiom checks. [`KernelReplay.CoefficientMembers`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/CoefficientMembers.lean) checks
whole lists, empty polynomials, append/cons projections, repeated blocks,
irreducible and universe-polymorphic aliases, and fallback for `++` notation.
Foreign predicates, bounds, dictionaries, missing blocks and incomplete
requests are refused.

`FiniteData.frontier` retains original operation and replay boundaries with
their local hypotheses before scalar expansion. Traversal enumerates
bounded natural indices only when their relation is the standard Nat order and
their bound reduces to a literal. Computed bounds retain their original
dependent predicates; construction supplies the bounded theorem's two actual
premises, and proof-producing callers kernel-check the complete result.
Discovery returns obligations without asserting a theorem. Nonstandard Nat
order instances remain unresolved rather than enumerating unrelated indices.
The generic logical simplifier may normalize an unresolved quantified range.
The [`KernelReplay.FiniteRange`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteRange.lean) checks empty, singleton and dependent
ranges, computed bounds through both `Nat.lt` and standard `LT.lt`, discovery
order and local hypotheses, and rejection of an unsupported index. It checks
that a reversed Nat order remains one unresolved quantified obligation.
Opaque local order instances and order metavariables remain unresolved without
assigning the caller's metavariables. Index-dependent bounds remain unresolved.
`Level.lower` maps reached
operations, literal replays and scalar casts to their exact predecessor
premises, using local reader variables before points are chosen. A value
definitionally equal to the owner's zero or unit lowers as that constant first.
Otherwise a scalar cast lowers only through the owner's `Element` cast or
literal instance, and its premises use the predecessor cast stored in the
owner's context type; a cast through any other dictionary remains unresolved. `descend`
follows these dependencies through the supplied levels. `collectDependencies`
checks the native inventories, inserts exact owner/key-bound records through
`Lookup.insert`, and rebuilds discovery after each insertion. It restricts
supplied decisions to exact lookups, so arithmetic inputs cannot be hidden by
a supplied larger proof. Saturation means no missing lookup remains; returned
base operations and guards still require the staged bootstrap and verified
prefix suppliers. The [`KernelReplay.FiniteDependencies`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteDependencies.lean) fixture lowers
an actual nested descriptor to rational predecessor arithmetic, retains product
inputs and cast keys with unchosen readers, checks the lowering depth and reader
identity, rejects a different original key, and replays cached records without
a producer. Leading guards remain original boundaries: algebraic guards lower
to the actual stored leading coefficient's cached-sign key, while base guards
retain their coefficient support for the staged interpretation.

`Packing.Inventory.Conditions` states the complete retained conjunction at one
coordinate: the selected root, full stored derivative-sign word, packing
equations and signs, and inverse equations and operand signs. `Data.conditions`
derives this conjunction at the level's one selected point.
`FiniteData.reconstruct` consumes a saturated discovery for a predecessor-ordered
native chain and its actual validated base history. It collects the complete
first-level support, original base operation and leading-guard coefficients,
and additional caller support before invoking `partial_exists`. It constructs
successive finite-data proofs with the base and prefix suppliers, checks every
remaining discovered guard, and exports one ordinary-kernel existential over
the coefficient interpretation and all algebraic coordinates. The same
interpretation supplies the retained agreement and inherited provider values;
every successor reads its coefficients at the preceding coordinate. Temporary
discovery readers are removed, and no records are added after points are
chosen. Saturation does not bypass missing guards or scalar keys.
`Prefix.joint` exports the corresponding joint coordinate existential for an
already verified prefix chain with a fixed first predecessor reader.

The [`KernelReplay.FiniteReconstruction`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteReconstruction.lean) fixture uses an actual history
of two successive infinitesimals, retains arithmetic inputs lost through
cancellation and a leading guard, and generates a shared root witness for all
three arbitrary native first-level inventories. It also generates the joint
coordinate theorem for the two checked nested positive roots and rejects
unsaturated discovery, unresolved guards, mismatched readers and reversed
prefixes. Finite simplification preserves the predicate and proof of
`Classical.choose`, so list/index rewrites do not select a different witness.
This assembly consumes an ordered native chain and its complete dependency
premises. Extracting those chains and inventories from arbitrary live contexts,
normalizing interleaved stages and wiring the general collector remain required;
the fixture does not establish that full exporter.

The [`KernelReplay.FiniteThomWitness`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteThomWitness.lean) fixture reconstructs the complete
word `[1, 1]` at derivative indices `[1, 2]` for `Y²−α`, over the whole real
line. It checks supplied literal packets and binds the decoded descriptor to
the original request before retaining its constructor. A reused graph with a
negative constant second-derivative sign is rejected by the ordinary kernel.
[`KernelReplay.FiniteThomJoint.exists_joint`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteThomJoint.lean) closes the original packing and
cached-sign dependencies and realizes both positive roots, of `X²−2` and
`Y²−α`, at one pair of ordinary-real coordinates with the complete retained
conditions. Literal Boolean equations are checked directly by the kernel;
retained proofs abstract only their used local hypotheses and dependencies.
The fixture memoizes exact propositions within its assembly. Temporary
construction premises are deferred, while final proof construction rejects
unresolved metavariables. Finite simplification preserves native data and
simplifies the surrounding logical obligations. This fixture does not replace
the required general live-context collector or interleaved export API.

`FiniteData.NativeChain.ofContext` extracts the staged base and actual root
owners from a packed `Tower.Chain`, retaining predecessor order and checking
each carrier and descriptor binding with the ordinary kernel. It does not
rebuild roots through `Context.origin`. `NativeChain.bindings` retains checked
equalities between the caller's packed context and its extracted constructor,
each prefix carrier and its actual element type, and each retained owner's
adjoining constructor and descriptor. Identical-sided alias bindings are omitted.
Normalized constructors with preparation proofs are held by checked public
definitions with private bodies. A separate equality exports each selected
descriptor's raw data without hiding its polynomial, endpoints or Thom word
behind that definition.
`withLevels` creates empty typed
inventories and local unchosen readers. `NativeChain.reconstruct` collects every
retained descriptor's finite data, scalar zero/unit guards and additional
requested premises before running the staged reconstruction. Its record
supplier must still provide exact checked records for each native owner;
unsaturated dependencies or unresolved guards reject.

The [`KernelReplay.FiniteChain`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteChain.lean) fixture extracts two retained arbitrary
validated root levels over the actual two-infinitesimal base, checks literal
owner retention and predecessor readers, and rejects insufficient depth,
opaque chains and wrong-carrier readers. Its base-only reconstruction retains
the original cancelling-operation inputs and exports an ordinary-real
existential with the standard-three axiom guard. General native record
assembly at arbitrary native levels, collection across shared live contexts and
composition with checked interleaved enlargement remain required.

`Context.readSignPacket?` accepts caller-supplied coefficient and context codecs,
decodes the graph against the actual predecessor and descriptor, validates every
entry, and checks the original reduced query and claimed sign. Its evidence
theorem retains the exact decoded graph and validation; its field theorem retains
the requested polynomial and sign. Interpretation laws occur only in the erased
correspondence proof. `Packing.readPacket?` and `ValueSign.readPacket?` provide the
matching Mathlib-free readers for original packing requests and stored operands.
Their binding theorems retain the original key, remainder and packed value, or
the exact original stored value. They compute predecessor arithmetic using its
existing dictionaries; arbitrary-level kernel assembly must still supply the
predecessor replay inventories.

`NativePackets.sign`, `packing` and `storedSign` evaluate typed executable
applications and return only integer and JSON data. They impose no rational
coefficient or numeric-context restriction and reject incomplete inputs. The
existing rational and nested replay fixtures use these producers and packet
readers. The [`KernelReplay.NativePackets`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativePackets.lean) fixture also checks an actual
algebraic extension of two successive infinitesimals with a full native tower
signature, including canonical-zero packing, missing scalar facts, changed
operands and a wrong predecessor signature. This compiled fixture does not claim
ordinary-kernel reconstruction at arbitrary native levels.

`NativeChain.models` constructs one ordered real-closed reference from the actual
validated staged base history and propagates its model through the retained
native root constructors. Every prefix uses the original descriptor, frame and
encoding proof, and the same reference field. Each model and its original owner
binding are checked by the ordinary kernel with the standard-three admission
audit. The returned expressions close their temporary instance declarations.
`NativeModels.signReader` instantiates the scalar packet reader with the actual
predecessor model's zero, arithmetic and sign laws; the caller retains the
original request and supplied literal packet. The fixture checks both readers
and the returned closed models after their temporary instance scopes have ended.
This supplies correspondence laws for packet checking; it does not choose an
ordinary-real specialization point. The [`KernelReplay.NativeModels`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativeModels.lean)
fixture checks the two-infinitesimal base and two arbitrary validated root
levels, and rejects exhausted depth and reordered owner inventories.

`Replay.validateOperations?` checks supplied graph data with equal coefficient
operations and stored-sign callbacks, then restores only the memo's acceptance
proofs. `Context.queryOperations` computes the original reduced query with equal
predecessor arithmetic. `Context.readSignOperations?` uses that query and the
corresponding formal-derivative prefix, selects from the restored memo, and
returns a scalar fact for the original immutable owner. Their equality theorems
preserve complete native results, including rejection, for every inventory.
The context's prepared cache is retained; no sign producer is invoked by these
readers.

`NativeOperations.native` and `extend` assemble dictionaries on the actual
native base and algebraic carriers. Each extension retains its original-key
packing, stored-sign and inverse inventories, and recursively uses the preceding
dictionaries. Nonzero inversion requires its checked inverse equation;
canonical zero uses the total zero branch. `NativeModels.replaySignReader`
checks the dictionaries' equations and predecessor carrier, and supplies the
original prefix model's correspondence laws. Its returned expression closes the
temporary reference instances and passes the ordinary-kernel admission audit.
The [`KernelReplay.NativeReplay`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativeReplay.lean) fixture checks recursive dictionaries
over two successive infinitesimals and two arbitrary validated root levels,
scalar-reader construction after closing its reference scope, cached zero
inversion, and rejection of a wrong predecessor or permuted equations. These
interfaces supply the checked arithmetic for general record assembly; the
general record suppliers and simultaneous staged realization remain separate
requirements.

`NativeValues.restoreValue` reconstructs an existing native element from its
stored polynomial and cached sign. Its equality theorem retains the exact
representation, including canonical zero and noncanonical nonzero literals.
`NativeValues.prepare` uses this reconstruction to remove local correctness
proofs from coefficient data before native packet production. Complete closed inputs remain unchanged. Open inputs retain the
original owner terms while local proof fields are removed; opaque runtime values
and incomplete inputs reject.
The independent readers retain the untouched original requests. The
[`KernelReplay.NativeValues`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativeValues.lean) fixture checks preservation of a noncanonical
literal, canonical zero and rejection of an opaque runtime operand.

`Context.buildInversePacket` exports the original operand's sign and inverse
equation as graph data. `InverseFact.readPacket?` validates the literal graph at
the actual predecessor and root domain, then checks the original native candidate
and operand through the existing inverse factory. Its binding theorem retains
both supplied packing and original operand. The reducible-head regression checks
monic and nonmonic inputs, changed operands and candidates, malformed data and
canonical zero.

`KernelReplay.checkedRecordProof` reduces a supplied reader expression and
kernel-checks its conversion equation before returning a reconstructed record.
`checkedRecord` returns that record. JSON quotation and these reconstruction
helpers are supplied by `NativeRecords`; they do not evaluate native proof
objects. Reduction requires the computational bodies of the reader and decoder
to be imported by the consuming module. A blocked reduction is an error.

`SelectedSigns.readQueries?` selects the original ordered queries using equal
supplied query computations and derivative prefixes. Its equality theorem
preserves the full native memo result, including rejection. The packing,
stored-sign and inverse `readMemoQueries?` readers apply this selection while
retaining their original owner, operation and operand. `Replay.readPacketMemoOperations?`
decodes a supplied graph at the original domain and validates it with equal
operations and sign reads. Its equality theorem retains the complete checked
memo and root index for every packet, including malformed data. These
Mathlib-free interfaces compose cached predecessor validation with original
record selection; they do not produce evidence or assume complete inventories.

`NativeFactory` retains typed owners with their coefficient and context codecs,
original reduction equations and independent scalar reader callbacks.
`NativeModels.owner` supplies that callback from the actual predecessor model.
The factory produces only scalar tags and JSON packets, independently reconstructs
packing, stored-sign and inverse records, and supplies those records for demanded
requests through `collectMany`. Missing owners remain explicit. The returned
records retain original requests; scalar callbacks are checked against the
original owner, polynomial and claimed sign. The factory imposes no fixed rational
coefficient type. The [`KernelReplay.NativeFactory`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativeFactory.lean) fixture supplies
fifteen demanded records for the actual nested positive root of `Y²−α`,
checks the original generator inverse, and rejects a missing owner and a scalar
callback for a different polynomial. Arbitrary-level kernel reconstruction still needs cached
predecessor arithmetic in every reader and staged dependency closure before
ordinary-real realization.

`Context.childPackets` discovers literal nonzero coefficient keys from a
supplied graph through the native codec. It returns untrusted polynomial JSON
and cached tags. `NativeCodecs.values` recursively builds strict codecs by
checking these keys with the original scalar readers. It collects lower
coefficients from both requested literals and their produced graphs, since
arithmetic evidence can require additional coefficients. Every fact passes
`NativeFactory.readScalar`, which checks its owner, polynomial and sign with
the ordinary kernel. `NativeCodecs.graph` applies this construction to a whole
graph at a retained owner. The [`KernelReplay.NativeChildren`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativeChildren.lean) fixture
checks five actual child keys for the nested generator and decodes its graph
with the strict codec; a changed cached child sign is rejected. Codec
saturation supplies literal decoding coverage. Cached arithmetic inventories
are still required to validate arbitrary higher-level graphs in the kernel.

`Replay.Operations` groups supplied coefficient dictionaries and sign reads
with their equalities to the ordinary implementations. The packing, stored-sign
and inverse `readPacketOperations?` readers validate the literal graph with
these operations, then select equal supplied queries at the original owner.
Their result-equality theorems include rejection and the entire returned record.
`QueryOperations` computes original reduction, derivative prefixes, packing
differences, inverse equations and native inverse candidates (`Element.invert`)
with the supplied operations. An inverse's equal supplied candidate is checked
without recomputing the native inverse. `NativeReaders` builds these reader expressions
from the typed predecessor operations. The [`KernelReplay.NativeReaders`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativeReaders.lean)
fixture independently checks the original generator and canonical-zero packing
requests, stored operands and native inverse candidate with the ordinary kernel.
These interfaces require finite predecessor inventories to have been saturated
by the caller.

`NativeAssembly` composes strict recursive coefficient codecs with demanded
predecessor packing, stored-sign and inverse inventories. Each scalar reader
collects only records at earlier original owners. Packing compares its literal
supplied remainder with the original reduction; inversion checks the equal
native inverse candidate and retained operand. Native execution exports only
integer tags and JSON. Every resulting record is independently checked by its
original reader and the ordinary kernel. Closed checked records are retained as
private definitions, kernel checked before registration and compiled once per
retained record. Closed scalar, packing, stored-sign and inverse requests reuse
checked records keyed by the original owner, depth, kind and exact operand.
The environment-local cache rolls back with the environment; open requests are
not cached. Strict coefficient codecs and operation dictionaries are rebuilt;
discovery fuel bounds each uncached production;
exhaustion, unregistered owners and rejected packets remain explicit errors.
Missing-record discovery asserts no Boolean equation; complete reader acceptance
retains the audited simplification and ordinary-kernel Boolean checks.
Meta reduction may expose structural recursion helpers without native compiler
signatures. Packet production visits their arguments before restoring public
wrappers, identifies the extra structural `below` binder from the helper type,
and checks definitional equality of the complete producer expression with the
ordinary kernel. The
original reader and all record bindings remain the acceptance boundary.

`NativeModels.assembly` builds these original owners from the actual retained
chain and validated prefix models in their common ordered real-closed reference
field. `NativeChain.reconstructModels` supplies the demanded native records to
staged dependency discovery before the ordinary-real reconstruction chooses its
base interpretation and algebraic coordinates. This interface consumes a
retained chain; normalization of arbitrarily interleaved live contexts and their
shared dependencies is a separate input obligation. The joint ordinary-real
fixture does not exercise multi-level `reconstruct` or model-based predecessor
collection at positive depth.

The [`KernelReplay.NativeAssemblyStaged`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/NativeAssemblyStaged.lean) fixture extracts the actual
selected extension `X − (ε + δ)` over two successive infinitesimals, with its
full derivative-sign word `[1]`. It supplies the demanded native unit packing
through strict graph codecs, then exports one joint ordinary-real existential
for the base interpretation, selected algebraic coordinate and retained packing
conditions. Exhausted discovery is rejected before a record producer runs.
The prefix supplier reuses its actual descriptor and typed record premises
only after checking their complete requested types. Every discovered guard is included in the returned joint existential and
checked by the ordinary kernel. Reader substitution includes the types of local
hypotheses before they are quantified. The final existential is also kernel checked.
Its advertised proposition and proof are closed over the same used declarations;
closed guard proofs are shared as checked theorem constants. The fixture exports
the caller/owner bindings as `source_binding` and names its proposition `statement`.
A public downstream fixture unfolds the exposed statement, extracts both
witnesses and all eleven conjuncts, and proves the original defining polynomial
vanishes alongside the requested coefficient-zero addition equation at one
real coordinate and coefficient interpretation.
Stable public names expose its owner, unit and requested polynomial. A checked
positive index bound uses the exact dictionaries of the sum condition.
The consumer also proves that the retained owner's selected descriptor has
exactly the caller's original raw data, using the exported `root_raw` equality.
The checked `validated` equality links that descriptor to the original producer,
and the consumer derives `context = (base.adjoin owner.root).context` from it.
All three consumer proofs retain the standard-three axiom guard.
Caller-requested level statements are proved at the reconstructed real readers
and included in the same predicate, in addition to their lowered discovery
premises. `Reconstruction.requested` retains their exact translated types. The joint
fixture exercises a polynomial sum-law request on `1 + X` with coefficients
from a checked native unit packing. All eight discovered/requested guards are
exported. Computed coefficient operands and product-law requests enter the same
export path. The original nested product fixture has a checked joint existence
proof and an ordinary-module consumer for both defining-polynomial equations
and the native product at the same coordinates. Closed support and
witness terms are shared through kernel-checked definitions or theorems; the
existential predicate binds its interpretation directly from the bootstrap
predicate. This fixture consumes a retained algebraic suffix over a staged base;
normalization of arbitrary interleaved live contexts remains required.

`FrameOperand` checks the scalar sign of the original second generator's
computed remainder. `Element.ofPoly_restore` identifies its cached constructor
with the original native generator, including the actual storage reduction.
`beta_native` and `request_native` retain exact native-value and polynomial
identities. A normalized one-element coefficient array has literal size one;
its equality to the original constant polynomial follows from the checked
nonzero generator. `request_bound` and `request_coeff` prove that index zero
exists and contains that original generator. `FramePublic.product` consumes a
finite product at one fixed reader, interpretation and pair of coordinates,
and derives the original native generator's square equation. It does not
choose witnesses. `GuardJoint.exists_points` reconstructs the complete original
nested fixture: one base interpretation and two ordinary real coordinates satisfy
the ordered coefficient agreement, inherited provider values, both original
packing/sign/inverse inventories, all 3773 original guards and the native product
together. Its 3778 clauses retain the selected extension `X − (ε + δ)` and the
original positive selected root of `Y² − α`.

`GuardJointExport` names the original native contexts and finite readers and
shares nested proofs at their expected propositions. Its exported theorem is
kernel checked against the original joint theorem. Expected propositions matter
here: a cached proof can have an inferred `Bool.Reflects` type whose reduction
requires private computational bodies. Public clients instead receive checked
theorem constants with the propositions expected by their data constructors.
`GuardJointPublic` exports this full proposition. `GuardJointUse` imports it as
an ordinary module, extracts all three witnesses, and proves both original raw
defining-polynomial equations and the native product equation at the same real
points, using the independent finite operand reconstruction.
`GuardJointPublicAudit` directly compares guard clauses with the original
discovery templates at the shared readers and traverses actual checked private
and opaque proof bodies,
allowing only `propext`, `Classical.choice` and `Quot.sound` and rejecting the
whole-field reference constructions. It also rejects declarations originating
in [`KernelReplay.FrameOperand`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FrameOperand.lean), except its parametric constant constructor and
proof auxiliaries. The source snapshot of the complete fixed-fixture proof, its
reproduction commands and the exact evidence scope are pinned in
[`reports/real-closure-joint-replay.md`](../../reports/real-closure-joint-replay.md). The
`Guard*`, `Frame*` and `Native*` fixtures named in this section are at revision
[`50b0c538e`](https://github.com/kim-em/hex-dev/tree/50b0c538e/experiments/KernelReplay).
The recursive exporter for arbitrary live collections and interleaved stages
remains required.

The `NativeAssemblyStaged` and the `FrameDataProbe`, `FrameJoint`, `FrameOwners`,
`FrameOperand` and `FrameFrontier` fixtures at that revision inspect the validated native
producer result through an exact `import all HexSturm.Basic` allowlist entry
and construct no unchecked prepared domains. No module in this library has that access;
public consumers construct prepared domains only with their guard and producer-equation proofs.

The [`KernelReplay.FiniteJoint.exists_joint`](../../conformance/KernelReplay/FiniteJoint.lean) fixture consumes the actual
retained rational packing and cached-sign inventories for the nested positive
roots of `X²−2` and `Y²−α`. It constructs the decoded node's complete finite
descriptor premises, checks the literal descriptor through those inventories,
and derives two ordinary real coordinates satisfying both root selections and
the retained first-level packing and cached value-sign conditions together.
Its second context is the original `FiniteTowerUse.next`, including the original
cleanliness policy and replay. Named conversion theorems retain the graph/node
bindings, and the joint statement identifies the first generator with the first
real coordinate. No algebraic-carrier
field instance, whole algebraic reader law or independent real sign-agreement
assumption is used. This fixture has no infinitesimal stage. The general
recursive collector and ordinary-real realization through arbitrary interleaved
stages remain required.

The native `PackingReplay` checks the complete
graph and descriptor through these record boundaries and restores native
operations and callbacks only in acceptance proofs. Its reader-agreement laws
cover acceptance and rejection for every inventory; compiled missing-record
fallback remains native arithmetic. The recursive accepted-conjunction exporter
must construct these
premises and all required guards through interleaved stages. These interfaces
do not establish that exporter.

The proof consumer [`KernelReplay.FiniteTowerReal`](https://github.com/kim-em/hex-dev/blob/50b0c538e/experiments/KernelReplay/FiniteTowerReal.lean) identifies the concrete
retained α and β descriptors with ordinary real values: the actual stored
first generator denotes α, α² = 2, β² = α, both values lie in (1, 2), and
β⁴ = 2. It also proves α = √2 and β = √α. Both descriptors’ derivative-sign
lists are empty; `alpha_roots` and `beta_roots` prove their original interval
root sets are {α} and {β}, respectively. The whole-line Thom-word subject in
`FiniteTowerThom` is a separate packet control and is not interpreted here. This purely algebraic
fixture uses no infinitesimal stage and does not discharge the recursive
finite-data exporter through arbitrary interleavings.

## Trivial towers, reconstruction and adversarial examples

With no transcendental or infinitesimal levels, interpret the compatible
algebraic towers in `RealAlgebraicNumber`. `Trivial.compare_eq` agrees with
`RealAlgebraicNumber.compare`, hence `AlgebraicNumber.realCompare`, using
[the existing comparison theorem](../../HexRealAlgebraicTheory/Basic.lean).
`Trivial.roots_eq` agrees extensionally with `RealAlgebraicPoly.roots`,
including `all`, increasing order and exact multiplicities, by
[`contains_roots_iff`, `roots_all_iff`, `roots_sorted`, `roots_multiplicity`](../../HexRealAlgebraicTheory/Roots.lean).
It covers coefficients in the rational-base algebraic fragment, not only
integer polynomials. Prove conversion round trips and arithmetic agreement;
both the delegated backend and generic backend obey these statements.
`NumberField.present_roundtrip` is the round trip for a generator: every real
algebraic number has a native presentation whose root `Trivial.Map.rational`
converts back to that number, and whose real model gives its real value.
Do not copy the zero-polynomial empty-array convention of a convenience API.

The `repr_roundtrip` theorems (`Tower.Root`, `RootSet`, `PackedElement`,
`PackedPolynomial`, `PackedRoot`, `PackedRootSet`) use the same caller-supplied
validated base catalog, with an exact lookup `catalog.read base.signature = some
base` of the object's origin base, for
packed values, or the original indexed parent for roots and root sets. The
printed direct-value reconstruction expression retains the context DAG,
stage order, coefficients, intervals and derivative signs. The computational
reader proves success and exact native reconstruction without a lexical
acceptance premise;
compose that equality with the original context's interpretation to preserve
denotation and selected-root identity. This includes the rational-base
[Repr correspondence](../../HexRealAlgebraicTheory/Repr.lean).
A changed oracle registration/version, missing guard or stale reference is
rejected; display decimals are not reconstruction data.

For a positive infinitesimal `ε` over an ordered base, prove the universal
statement `∀ n : ℤ, (n : R)<1/ε` and, for the selected positive square root,
`0<ε<sqrt(ε)<1`. For positive `n`, compare `ε` with the positive base element
`1/n`; nonpositive `n` follow from positivity. The square-root inequalities
use `0<ε<1` and order on nonnegative squares. These are statements in the
ambient extension, not universally realizable inequalities in `ℝ`.

Validate the corrected [paper Example 3](https://www.cl.cam.ac.uk/~gp351/infinitesimals.pdf):

```text
P = (εX²-1)(εX³-1) = ε²X⁵-εX³-εX²+1.
roots(P) = [-ε^(-1/2), ε^(-1/3), ε^(-1/2)], all multiplicity one.
```

Fractional powers here name unique positive roots/inverses, not an assumed
analytic power operation on `R`. Put `u=ε^(-1/3)`, `v=ε^(-1/2)`; then
`1<u<v`. Since `P'''=60ε²X²-6ε`, its signs at `u,v` are negative and
positive respectively (`ε*u²` is the positive cube root of `ε`, smaller
than `1/10`). Thus the positive roots can share `(0,+∞)` while Thom data
separates them. No extra negative cubic root is present.

## Checking and proof-generation contracts

Three contracts are separate here. Accepting a certificate in compiled code
is not a kernel proof. A compiled checker's `true` establishes a statement
only through a soundness theorem about that checker, applied to an
acceptance hypothesis the caller proves. This library does not turn compiled
acceptance into a kernel-checked theorem automatically.

### Finite sample checking and realization (unreleased)

These interfaces build with `HexRealCoefficientsSamples`, not with this companion.

The nested sample checker and its realization are proved
([Finite-sign realization](#finite-sign-realization)). `Sample.check?` is a
native checker, not a literal-certificate checker: for a selected-sign claim
it builds the joint replay itself with `Descriptor.buildSigns`, and
`Sample.Packing.build?` builds a packing record's replay the same way.

- `Tower.Sample.check?_isSome`: for a model of the context in a real closed
  field, the checker accepts a claim list exactly when every claim holds in
  that model. `Claim.check?_isSome` is the per-claim form; `Term.check?_isSome`
  accepts a term exactly when it is defined in the model, with no inverse of
  zero or division by zero.
- `Tower.Sample.holds`: a closed reader (`Transport.Closed read domain`) that
  satisfies the obligations an accepted run reached satisfies every accepted
  claim.
- `Tower.Sample.Term.read_check`: for a closed reader whose domain and signs
  agree with the native signs and reflect zero on the guards an accepted term
  reached (`Transport.Inventory.Agreement`), the term's native value is its native
  evaluation, lies in the domain and reads as the same expression in ℝ.
- `Tower.Live.Nested.check?_isSome`: given a model of each owner, the nested
  checker accepts exactly when every submitted claim of each owner holds in
  that owner's model. `Nested.export?_isSome` and `Nested.exportReconciled?_isSome`
  give the same iff for the ordered and reconciled exporters, given also a
  realization `following` of the target base, a reference model of that base,
  and each owner's base compatibility with it (provider keys a sublist, or
  after reconciliation a duplicate-free subset, and no more infinitesimals).
- `Tower.Live.Collection.realizeClaimsWith`: given a lawful canonical model of
  an actual gather, the target's supplied packing records, and successful
  `Sample.check?` runs on the final-context claims and on each owner's claims,
  one ordinary reader satisfies every reached obligation, every final-context
  claim and every owner's claims through its inclusion.
  `Collection.realizeClaims` and `Collection.realizeReconciledClaims` take a
  realization `following : base.Realization` and a successful ordered or
  reconciled gather in place of the model.
  `Enlargement.realizeClaims_model` and
  `Enlargement.realizeReconciledClaims_model` take a successful enlargement
  (`enlarge? = some result`), a model of the predecessor collection and a list
  of predecessor values; the reconciled form requires that model to be built
  with `OwnerReader.reconciled`.

These are library interfaces of `HexRealClosureTheory.SampleExport` and
`HexRealClosureTheory.SampleComplete`, built with `HexRealCoefficientsSamples`. The `rcf` tactic family (the
`HexRealTactic`, `HexRCF` and `HexRealCoefficients` libraries) imports neither
module.

### Literal certificate validation

A literal certificate is caller-supplied finite data. Its checker validates
the supplied data and does not rerun root isolation or BKR production for
that evidence. Coefficient signs inside it are evaluated with the
caller's `sign` operation, which in a tower is the predecessor's native sign.
One row per evidence kind gives the checker and the theorem that interprets
its acceptance. Lean namespaces are abbreviated: `Sturm` is `Hex.Sturm`,
`SignDet` is `Hex.SignDet`, `Bounds` and `Yun` are under `Hex.RealClosure`,
`Algebraic` is `Hex.RealClosure.Algebraic`, and `Tower` is
`Hex.RealClosure.Tower`.

A lawful interpretation is a map `f : E → K` into a real closed ordered field
`K` that reflects zero (`f a = 0 ↔ a = 0`), preserves `1`, `+`, `-`, `*` and
natural-number casts, and agrees with the checker's sign
(`sign a = SignType.sign (f a)`). The theorems in the last column assume:

- a lawful interpretation: Tarski query, BKR tree form, selected-root
  descriptor, serialized descriptor and frame, completion, signs at a selected
  root, re-encoding, root comparison, complete root list and inverse equation;
- a lawful interpretation that also preserves negation and inverse: scalar
  sign fact, serialized sign requests and sign-evidence packet;
- moment and query reductions (`Reduction.check_sign`,
  `QueryReduction.check_signs`): an ordered field with zero reflection,
  preservation of `1`, `+`, `-` and `*`, and positivity agreement
  (`sign a = 1 ↔ 0 < f a`);
- root bound: an ordered field `K` (not necessarily real closed) with zero
  reflection, preservation of `1`, negation, `-` and `*`, and sign agreement;
- common product: any field, with zero reflection and preservation of `+`,
  `-` and `*`;
- Yun decomposition: no interpretation; the theorems are stated over the
  coefficient field itself, an ordered field;
- original packing record, cached input sign, inverse record and
  `Inverse.Equation.atPoint`: a reader `read : E → K` into a real closed field
  with `read 0 = 0` and `read 1 = 1`, the descriptor's finite data
  (`Transport.Finite.DescriptorData`) and the record's `Data` (for the inverse
  equation, `Inverse.Equation.Data`);
- literal conclusions: the literal-binding theorems (`*_fields`, `*_evidence`)
  take the interpretation parameters of the reader they describe, since the
  reader itself takes them, but conclude only literal bindings;
  `Dag.check_replay`, `SignEvidence.check_evidence` and
  `Element.signCodec_sound` take no interpretation.

| Evidence kind | Checker | What acceptance establishes |
| --- | --- | --- |
| Root bound | `Bounds.check` | `Bounds.check_sound`: `1 < φ bound` and every root of the interpreted polynomial lies strictly inside the bound, over any ordered field. |
| Yun decomposition | `Yun.check` | For `.factors`: `Yun.check_roots_iff`, `Yun.check_rootMultiplicity` and `Yun.check_factor_squarefree` show the factors cover exactly the roots, each with the labelled multiplicity, and each factor is squarefree. For `.zero`: `Yun.check_zero_iff` shows acceptance exactly when the input is zero. |
| Tarski query | `Sturm.check` | `HexSturmTheory.check_sound`: the query domain is valid and the stored value is the Tarski root sum of the interpreted polynomials on the interpreted interval. |
| BKR sign table, tree form | `SignDet.Replay.check` (each node checks its serialized `Matrix.RankCert`, which stores rank, row and column indices, scale and inverse block, with `Matrix.checkRank` and the scaled left-inverse identity, and binds its Tarski queries to their moments with `SignDet.checkMoment`, directly or through the optional per-node `SignDet.QueryReduction` and per-moment `SignDet.Reduction` witnesses) | `SignDet.Replay.check_domain`, `Replay.check_support`, `Replay.check_counts`, `Replay.count_roots`: the support is exactly the realizable sign conditions, and stored and looked-up counts equal the numbers of distinct roots realizing each condition, including zero. `HexMatrixTheory.checkRank_sound`: a checked certificate determines the rank of the matrix over a domain. `SignDet.Reduction.check_sign`: an accepted reduced moment has the full moment's sign at every root of the head; `SignDet.QueryReduction.check_signs`: an accepted query reduction preserves the ordered query-sign vector at every root. |
| BKR sign table, graph form | `SignDet.Dag.check` | `SignDet.Dag.check_replay`: an accepted graph expands to an accepted tree replay on the same context, head, interval and query list. |
| Selected-root descriptor | `SignDet.RawDescriptor.check`, `SignDet.Descriptor.ofReplay?` (tree evidence), `SignDet.Dag.descriptor?` (graph evidence) | The accepted descriptor satisfies `SignDet.Descriptor.existsUnique_root`: exactly one root of the interpreted head in the interval carries the recorded derivative signs. |
| Derivative-word completion | `SignDet.RawDescriptor.completes`, between two accepted descriptors (the `agrees` field of `SignDet.Completion`) | `SignDet.Completion.root_eq_source`: the completed descriptor selects the same root as the partial one. |
| Signs at a selected root | `SignDet.Descriptor.checkSigns` (the `accepted` field of `SignDet.SelectedSigns`); graph form `Algebraic.SignEvidence.check?` | `SignDet.SelectedSigns.values_at_root`: each returned sign is the sign of its query at the descriptor's root. `Algebraic.SignEvidence.check_evidence` retains the exact requested keys, signs and graph. |
| Scalar sign fact | `Algebraic.Context.readSignPacket?` (decodes and validates the supplied graph at the actual predecessor and descriptor, then selects the original reduced query) | The returned `Algebraic.SignFact` carries `SignFact.checked`: the context's native sign of the polynomial equals the stored sign, proved from the supplied graph under a lawful interpretation. `Context.readSignPacket_fields`: the fact is for the requested polynomial and claimed sign; `Context.readSignPacket_evidence`: it comes from the exact supplied graph. |
| Serialized sign requests | `Algebraic.SignRequests.codec` (decodes the bound selected-root subject and ordered requests), then `Algebraic.Context.decodeRequests` (resolves every request against the supplied checked memo; adds no graph or query production) | `Context.decodeRequests_evidence`: success decodes the actual bytes and resolves the complete request list, so no request is omitted. `Context.readRequests_fields`: each returned `SignFact` has its request's polynomial and sign. |
| Sign-evidence packet | `Algebraic.Context.decodeEvidence` (decodes the context-bound child packet, then checks its graph and exact required key list with `SignEvidence.check?`) | `Context.decodeEvidence_evidence`: success comes from the actual decoded bytes and an accepted `readEvidence?`; `Context.readEvidence_evidence`: the facts are exactly those derived from the accepted joint row. |
| Serialized algebraic coefficient literal | `Algebraic.Element.signCodec` (decodes the stored polynomial and sign against supplied `SignFact`s; zero needs no fact, and a missing fact rejects without calling the sign producer) | `Element.signCodec_sound`: every accepted literal is the value the native decoder `Element.codec` accepts. No completeness is claimed for the fact list. |
| Serialized descriptor and frame | `Algebraic.RootReplay.decodeDescriptor`, `Tower.Context.readDescriptor`, `Tower.Context.readFrame` (each yields a validated `SignDet.Descriptor`; `readFrame` rejects a differently encoded replay as a different binding). Decoding validates each stored algebraic coefficient of the head, endpoints and graph through `Element.codec`, whose `Element.restore?` recomputes its sign with the predecessor's `Context.signPoly`. That reaches the BKR producer `Context.signQuery` when the predecessor's selected interval holds more than one root and the reduced query is neither constant nor decided by its endpoint signs; otherwise it is a count-one Sturm query or the linear endpoint test. In the Phase-4 depth tower (`α₁ = √2`, `αⱼ₊₁ = √αⱼ`), every predecessor descriptor has a count-one interval, so decoding runs no BKR, and reading the top frame took 0.089, 0.245 and 0.447 ms at depths 1–3 (medians of six rounds at source `ffd0cd6888`, [Phase-4 report](../../reports/real-closure-phase4.md#certificate-sizes-and-sharing)); towers with a predecessor whose interval holds more than one root were not measured. Apart from this decoding, graph validation runs no producer; `readFrame` then calls `parent.adjoin`, which builds the generator with `Element.ofPoly X`, and that sign can fall through to `Context.signQuery`, running the BKR producer in the reconstructed context (for example for a whole-line descriptor of a root of `X²−2`) | The returned descriptor satisfies `SignDet.Descriptor.existsUnique_root`. `Context.readDescriptor_data` and `Context.readFrame_adjoin` reconstruct every printed descriptor and its native extension. |
| Re-encoding of a selected root | `SignDet.Descriptor.checkReencoding` (the `accepted` field of `SignDet.Reencoding`) | `SignDet.Reencoding.root_eq_source`: the target descriptor selects the same root as the source. |
| Common product of two heads | `SignDet.CommonProduct.check` | `SignDet.CommonProduct.check_roots`: the common head vanishes exactly where one of the two heads vanishes. Squarefreeness is not established. |
| Root comparison | `SignDet.CommonProduct.check` on both heads, `Descriptor.checkReencoding` of each root onto the common head over the whole line, and `Descriptor.fullOrder` of the two re-encoded words (the fields of `SignDet.Comparison`) | The common-product evidence puts both roots on one head with the same root set as the two heads together; the re-encodings keep each root. `SignDet.Comparison.order_root` and `Comparison.eq_iff_root_eq`: the stored order is the order of the two selected roots. |
| Original packing record | `Algebraic.Packing.readPacket?` (decodes and validates the supplied joint graph, binds it to the original polynomial and its native reduction; a missing scalar fact rejects) | `Algebraic.Packing.atPoint`: given the descriptor's finite data (`Transport.Finite.DescriptorData`) and the record's reached replay and coefficient difference (`Packing.Data`), at the common finite point the packed value equals the original polynomial and has the cached sign. |
| Cached input sign | `Algebraic.ValueSign.readPacket?` | `Algebraic.ValueSign.atPoint`: under the descriptor's finite data and the record's reached replay (`ValueSign.Data`), the stored operand has its cached sign at the common finite point. |
| Inverse record | `Algebraic.InverseFact.readPacket?` (checks the exact operand, native inverse candidate and cached tag; zero rejects) | `Algebraic.InverseFact.atPoint`: under the descriptor's finite data and the record's reached replays, product and difference operations (`InverseFact.Data`), at the common finite point the packed value equals the original polynomial and is the inverse of the operand, and both cached signs hold. |
| Inverse equation | `Algebraic.Packing.Inverse.Equation.readMemo?` (reads a supplied equation from a checked graph memo; computes no inverse candidate) | `Algebraic.Packing.Inverse.Equation.denote_inv`: under a lawful predecessor interpretation into a real closed field, the packed value denotes the field inverse of the operand at the selected root. `Inverse.Equation.atPoint` gives the same at the common finite point from finite data. |
| Persisted split | none | No checker of a supplied split certificate exists; `Tower.Split.build?` recomputes the split, and `Split.build?_spec` interprets its result. Literal split validation is part of the uniform result certificate below. |
| Complete root list | `SignDet.Descriptor.rootsFrom` (single polynomial, over rows of a supplied full-derivative replay) | `SignDet.Descriptor.rootsFrom_coverage`: when extraction runs over all rows of the accepted replay's table, the extracted descriptors select every root in the interval exactly once. `Descriptor.rootsFrom_ordered`: any successful extraction is strictly increasing. Extraction over an empty row list returns `.ok []`, so coverage needs the complete table. No multiplicities are checked. `Tower.Context.readRootSet` reads a supplied tower root-set packet, checking positive multiplicities and validating each selected root's frame (`Context.readRootSet_data` round-trips it); it does not check order, completeness or exact multiplicities against the input polynomial. Open: validating an independently supplied tower `RootSet` against its input polynomial, including multiplicities; root lists produced natively are interpreted by `Tower.Context.roots_correct`. That validation is part of the uniform result certificate below. |
| Section/sector sample realization | none | `Realization.check` is not implemented. Literal validation of independently supplied section and sector sample certificates is part of the uniform result certificate below. |
| Uniform result certificate | none | The core SPEC's `certify` and `Replay.check`, and the companion theorems `Replay.check_sound` and `Replay.checks`, are not implemented. |

`Realization.check` is an open row in
[`reports/deferrals/HexRealClosure.md`](../../reports/deferrals/HexRealClosure.md),
and the uniform result certificate is open in both that file and
[`reports/deferrals/HexRealClosureTheory.md`](../../reports/deferrals/HexRealClosureTheory.md).
Literal validation of supplied splits, tower root sets and section/sector
samples has no separate deferral; it closes with the uniform result
certificate. Tower value and polynomial readers
(`Tower.Context.readBytes`, `Context.readText`, `Context.readPolyBytes`,
`Context.readPolyText`) restore data and reject stale bindings
(`Context.readBytes_reject`, `readText_reject`, `readPolyBytes_reject` and
`readPolyText_reject` for every input that parses to a packet with a different
binding; `Context.readBytes_stale` for printed bytes). At an algebraic level the stored-value codec
(`Algebraic.Element.codec`) recomputes each stored coefficient's cached sign
natively and rejects a mismatch; these readers certify no arithmetic result.

### Automatic kernel-proof generation (experimental, deferred)

Automatic generation of an ordinary-kernel proof of a tower computation's
correctness, from an accepted tower conjunction and without caller-written
proof terms, is experimental and deferred. It is not part of the released
contract. The `rcf` tactic libraries do not use it: no module of the
`HexRealTactic`, `HexRCF` or `HexRealCoefficients` libraries imports,
directly or transitively, `HexRealClosureTheory.KernelReplay`, `FiniteData`, `FiniteDependencies`,
`SampleExport` or `SampleComplete`, nor the finite real readers of
`HexRealClosureTheory.NativeRealization` and `FinitePoint`. Among library
modules outside this companion, only the unreleased `HexRealCoefficientsSamples`
imports those readers; conformance and the manual also import them. The partial assembly
code is imported by the companion umbrella (`HexRealClosureTheory.lean`
imports `KernelReplay`, `FiniteData` and `FiniteDependencies`) and by
conformance fixtures such as `conformance/HexRCF/SelectedRoot/PackingReplay.lean`
and `conformance/KernelReplay/FiniteData.lean`. The ordinary-kernel
assembly interfaces and fixtures described under
[Original packing equations](#original-packing-equations) and the two
subsections after it are this contract's current partial state. Open parts of this
contract: the recursive collector over arbitrary live contexts and interleaved
stages, dependency-closed normalization of interleaved live contexts and
simultaneous ordinary-real realization through them, the proof that the compiled checker and the kernel checker agree, and
kernel validation through arbitrary higher-level graphs. The deferral is
tracked in [#11889](https://github.com/kim-em/hex-dev/issues/11889), whose
`Level.lower` cost on a canonical cast is reached only through this contract.

The generator must support supplied proofs of exact coefficient facts,
composed from child queries and finite caller approximation evidence:
proof-founded transcendental sign may contain opaque accessibility evidence and
need not reduce in the kernel. For reducible coefficient domains the same path
can avoid repeating expensive sign search. Its structural checks must reject
cycles and forward or missing references.

Make the generator's composition costs explicit. If level `d` has local replay
cost `L_d`, `m_d` coefficient-proof references and lower-level upper bound `T_(d-1)`,
an unshared upper bound is `T_d ≤ L_d + m_d*T_(d-1)` (use the sum of actual
child costs for unequal children). Serialized evidence satisfies the analogous
recurrence. A checked DAG may share identical claims; report unique nodes and
expanded reference work, and preserve or account for sharing in kernel
quotation. There is no constant-cost coefficient oracle or blanket polynomial
bound in tower depth. Measure bytes, nodes, depth, integer bit lengths and
array/matrix dimensions; these are complexity obligations, not an alternative
fallible arithmetic interface.

## Conformance and Phase-4 evidence

Follow [testing](../../SPEC/testing.md) and [benchmarking](../../SPEC/benchmarking.md).
`HexRealClosure` owns executable constructors, readers, algorithms, closed
tower conformance and Mathlib-free benchmarks. This companion proves their
interpretation, semantic quotient
laws and validity/completeness. Build-only proof examples and optional
`CrossCheck` modules audit those statements; they do not supply erased law
arguments merely to run the algebraic algorithms.

For infinitesimal bases the semantic proofs require actual Tau Ceti ordered
real-closure existence and univariate correctness. A Hahn field alone or a
roadmap is not that proof. Success of the core differential tests is not
reported as proof completion.

Use computational Z3 fixtures (pinned version/command/input/output) for
infinitesimal signs, selected roots and comparisons, and python-flint plus
Hex's independent real-algebraic path on rational cases. A differential oracle
is not proof evidence; multiplicities absent from its output require separate
exact checks. Companion conformance must also produce kernel-checked theorem
instances and negative checker regressions for:

- Zero/constants, repeated factors, semantic leading cancellation, zero
  roots and exact multiplicities; Yun iterations with no degree drop.
- Example 3, `sqrt(ε)>ε`, integer inverse bounds, multiple infinitesimals,
  infinite roots, and `(X-ε)(X-2ε)` inside finite bounds without dyadic separation.
- Reducible `p=(X-1)(X+1)` at `1`: zero of `X-1`, rejection of its checked
  inverse, successful inversion of `X+1` after splitting, and preserved live
  downstream roots. Also `(X²-2)(X²-3)` at `sqrt(2)` inverting `X²-3`, which
  requires a shorter, recomputed derivative encoding.
- Non-monic clean definitions and high-degree representatives; negative
  scale mistakes, false Bézout/Yun identities, stale context evidence and
  local versus persistent split agreement.
- Root endpoints/deflation, failed dyadic bounds, a policy omitting bisection and
  complete fallback; omitted realizable BKR rows and incompatible root choices.
- All section/sector types, enlargement after algebraics, joint nested
  realization, missing denominator/boundary/consumer constraints, and rejection
  of a symbolic infinitesimal offered directly as a real witness (no raw export for an unsupported coordinate; the checker rejects
  fabricated real-witness evidence).
- Trivial backend agreement, Repr round trips, forged/nonconvergent enclosures,
  optional inconclusive sign attempts, invalid stages and cyclic DAGs.

The kernel-checked instances are the `HexRealClosureTheory.Kernel*Conformance` modules
(`KernelYun`, `KernelTower`, `KernelInfinitesimal`, `KernelChecker`, `KernelIsolation`),
each proved with `decide +kernel` or a term from companion theorems at the default heartbeat
limit, with rejections for bullets 1–5 and 7. Where an instance needs a non-exposed
executable body, the test module alone uses `import all`, as the other companion
conformance modules do. The root text round trips are `Root.repr_roundtrip`,
`RootSet.repr_roundtrip` and the packed forms in `HexRealClosure/TowerRepr.lean`; the
companion composes `Root.repr_roundtrip` with interpretation in `KernelIsolation`.

The following items have no kernel-checked instance, or only a partial one. Each entry names
its native check, or why no runtime check exists.

- Example 3 root count: there is no kernel instance for the three roots of the degree-5
  product `(εX²-1)(εX³-1)`. The product's third derivative, and the root of the cubic
  factor `εX³-1` above `1`, are kernel-checked; the full count, order and multiplicities are
  `#eval run` in `conformance/HexRealClosure/ExplorationTests.lean:104` and the Z3 fixture in
  `scripts/oracle/real_closure_basic.py`.
- `(X-ε)(X-2ε)`: the kernel instance checks two simple ordered roots through their signs
  against `X-ε`. The native fixture `close roots` in
  `conformance-fixtures/HexRealClosure/bounds.jsonl` checks its finite bound `2`, and the
  isolation fixture `inseparable by rational bisection`
  (`conformance-fixtures/HexRealClosure/isolation.jsonl`, checked by
  `scripts/oracle/real_closure_isolation.py`) checks that capped bisection leaves both roots in
  one cell and that BKR completion recovers both in order.
- Preserved live downstream roots after the reducible splits (the `(X-1)(X+1)` suffix and the
  `(X²-2)(X²-3)` frame), and stale context evidence: validating a descriptor over an adjoined
  level decides equality of context signatures, which encodes the root frame through
  `Dag.encode` (`HexSignDet/DagEncode.lean:72`, called from `HexRealClosure/TowerContext.lean:195`).
  Its encoder's `Std.HashMap` (`HexSignDet/DagEncode.lean:44`) indexes buckets by `USize`,
  which depends on the opaque `System.Platform.getNumBits`, so the kernel does not reduce it.
  The kernel instance for the `(X²-2)(X²-3)` split checks the re-encoding's Thom indices and
  signs only. The `#guard` `splitSample` (`conformance/HexRealClosure/TowerRefinementTests.lean:294`)
  checks that split's target head, inverse law, downstream frame and the rejection of a
  descriptor carrying the previous context's signature; there is no native check of the
  `(X-1)(X+1)` suffix. `tenth_stale` in `KernelChecker` rejects a stale sign within one context.
- Local versus persistent split agreement: `splitSample` above checks that inverses agree
  across the persistent split (`map operand⁻¹ = (map operand)⁻¹`). No test compares the local
  cofactor or its replay records directly with the persistent split; the local cofactor's
  constant Bézout gcd is `splitBezout` (`conformance/HexRealClosure/Tests.lean:236`, `#eval`),
  on a different fixture: operand `X-3` over the head `(X²-2)(X-3)`.
- False Bézout identities: `HexRealClosure` has no checker of a Bézout identity, because the
  inverse is recomputed from the operand and the defining polynomial (`Element.invert`:
  pseudo-division when the first remainder is linear and the pseudo-remainder is a nonzero
  constant, otherwise the extended gcd) rather than supplied, so no false-identity instance applies. The inverse record checker `Packing.Inverse.make?` binds the record's original
  polynomial to the operand's native cofactor. In `KernelTower`, `nativeCofactor_accepted`
  accepts the native cofactor `X/2` of `2X` at `1`, and `falseCofactor_rejected` rejects the
  value-correct cofactor `1/2`, whose replayed signs `[1, 0]` pass. `falseInverse_rejected` in
  `KernelChecker` rejects a false inverse equation at the selected root through its joint signs.
- A policy omitting bisection with complete fallback: the policy loop
  (`conformance/HexRealClosure/RootPolicyTests.lean:89`, `#eval run`) runs the `.bounded` and
  `.whole` policies against `.standard`.
- Enlargement after an algebraic level: `#eval run` in
  `conformance/HexRealClosure/ExplorationTests.lean:104` adjoins a second infinitesimal after
  `sqrt(ε)` and checks the retained root.
- The bounded sector between two roots: `cell_kinds` in `KernelIsolation` kernel-checks the
  cell kinds of a section, both rays and the whole line. The bounded sector is proved generically in
  `HexRealClosureTheory/LocalSampleTests.lean:97` and run natively in
  `conformance/HexRealClosure/LocalSampleTests.lean:125` (`#eval run`).
- Joint nested realization: there is no kernel instance of `Nested.export?`. The concrete run is `#eval run` in
  `adapters/HexRealClosureTheory/SampleExportTests.lean:222`; `export_holds` proves the
  general statement.
- Trivial backend agreement: proved for every suffix by the examples in
  `HexRealClosureTheory/TrivialTowerTests.lean:40`; the compiled runner
  `conformance/HexRealClosure/TrivialTowerTests.lean` compares native and real-algebraic results
  on concrete fixtures.
- Missing denominator, boundary or consumer constraints, and a symbolic infinitesimal offered
  as a real witness: no checker exists to reject them. They rest on the deferred
  `Realization.check` (`reports/deferrals/HexRealClosure.md`) and the deferred symbolic clause
  of `Sample.realize` (`reports/deferrals/HexRealClosureTheory.md`).
- Forged or nonconvergent enclosures: there is no runtime rejection, since
  `RealContext.constant` takes its search-progress proofs as arguments and no reader accepts
  serialized progress evidence (`conformance/HexRealClosure/Conformance.lean:154`).

Phase 4 separates computational production from proof evidence under
[the repository policy](../../PLAN/Phase4.md#evidence-tracks). The Mathlib-free
owner measures `tower8`, clean-versus-eager normalization, coefficient growth,
depth, splitting and nested evidence. This companion supplies correspondence theorems and the
proof generators of the deferred contract of
[Automatic kernel-proof generation](#automatic-kernel-proof-generation-experimental-deferred)
([#11889](https://github.com/kim-em/hex-dev/issues/11889)), among them `KernelReplay.assemble`
and `KernelReplay.FiniteData.reconstruct`. Its Phase 4 deliverable is the
`proof_probes` root `bench/HexRealClosureTheory/ProofProbe`, built in CI by
`HexRealClosureTheoryProofProbe`: `assemble` proves a true and a false closed claim and
rejects a term blocked without missing evidence, and `reconstruct` rejects an unsaturated
discovery. `NativeChain.reconstructModels` is public and `unsafe` and has no caller in the
repository. `NativeChain.reconstruct` is called only by it, and `FiniteData.reconstruct` only
by `NativeChain.reconstruct` and the probe. All three belong to the deferred contract under
#11889. The probe exercises only rejection paths of `reconstruct`. The supplied-fact boundaries and
interleaved collection are exercised by `KernelReplay.ProofProbe` and the `KernelReplayTests`
modules, built in CI by the `HexRealClosureReplayTests` library (`ci: lib`). The companion's correctness tests
include ordinary-kernel certificate checking and nested specialization,
rejected replays and transitive axiom audits.
Ordinary theorem applications do not require dedicated timing sweeps.
No `native_decide`, introduced axiom or trusted oracle is permitted.

Measure proof elaboration, replay, quotation or sharing only to resolve an
identified implementation choice or observed cost problem. Record the question,
matched workloads, proof/serialized sizes and lower-level evidence costs;
retain completed observations. Such diagnostics do not replace computational
performance requirements or establish a new mandatory proof-performance gate.
Shared-host comparisons follow the existing automatic CPU selection and
adjacent alternating AB/BA discipline. Extend existing CI scripts rather than
adding workflows. This contract does not advance a phase or publish a library.
