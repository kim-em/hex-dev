# HexRealCoefficientsSamples

The unreleased tower-sample development for the closed real coefficients of `rcf`
(`lean_lib HexRealCoefficientsSamples`, built in CI). No `rcf` handler reaches these
modules; see the
[SPEC](../../HexRealCoefficients/SPEC/hex-real-coefficients.md#tower-samples).

`RepresentationSpecialize.prepare` also specializes shared atoms into native
coefficient representations using their ordinary arithmetic. Its evaluation
and degree proofs use operation preservation and zero reflection, without
asserting field laws on stored values. The [native sample regressions](../../conformance/HexRCF/TowerSamples.lean)
compose it with the owner's complete real-cell and ordinary-sample laws over
a selected algebraic coefficient field, retaining repeated and zero atoms and
half-open guards. `Samples.run` uses those native cells and the shared strict Boolean/quantifier
folds; `run_spec` proves the exact `Prenex.toProp` meaning at arbitrary fixed
coordinates in one parent with an actual real model. The
[formula regressions](../../conformance/HexRCF/Samples.lean) distinguish selected
conjugates, coefficient order, diagnostic false results and half-open domains.
`NumberField.run` constructs the native parent directly from an existing
`RealAlgebraicNumber` and accepts its original `QAdjoin` coordinates. The
owner's checked presentation preserves the minimal polynomial and selected
real embedding; `run_spec` proves shared sentence truth at those original
values. `value_eq_ofField` identifies them with the existing frontend
`Coefficients.ofField` conversion, and `run_coefficients` states the result
at those converted real values. `runWith` and `runWith_spec` reuse one checked
presentation across formulas. The [number-field controls](../../conformance/HexRCF/NumberField.lean)
find further roots over selected quadratic and cubic fields, distinguish
conjugates and swapped irrational coordinates, include several-real-root,
non-monic and rational generators and a degree-two cubic-field coordinate,
and check zero/cancelled atoms and
half-open endpoints. This is diagnostic production, with ordinary-kernel
correctness laws, rather than frozen replay or source-goal quotation.
`Gather.values` transports ordered coefficients from independently constructed
native contexts through the owner's checked common-context maps. Its
`prepare_eval` and `run_spec` laws preserve coordinates in supplied compatible
models. `gather_subsequence` proves gathering and decision production when each
owner's registered keys form an ordered subsequence of the target keys and its
infinitesimal depth does not exceed the target depth. For example, an owner over
`[β]` can enter a supplied target over `[α, β]`; provider versions and key order
remain fixed. `gather_spec` retains the prefix API. `run_original` additionally
binds coordinates to separately authenticated original models and selected
embeddings. The
[gathering regressions](../../conformance/HexRCF/Gather.lean) exercise different
polynomials, selected conjugates, repeated owners, cancellation and a further
root over the common coefficient field. Ordinary-kernel theorems cover
provider-constructed non-prefix gathering and refusal of reordered and stale keys.
`Gather.runFrom?` selects a validated catalog base automatically before native
production. `gather_catalog` proves actual gathering and decision production
from models of admissible catalog prefixes and compatible depth-zero owners;
`runFrom?_original` preserves supplied owner-model values under explicit
factory equations at the selected target realization; keys alone do not
identify an independently registered model.
`Gather.runReconciled?` consumes the owner's reconciled catalog gathering:
distinct contained provider paths may occur in any order. `gather_reconciled`
derives native production from actual models of the installed prefixes and
depth-zero original bases. A conditional reversed-path regression rejects the
ordered route and accepts the reconciled route for an arbitrary algebraic suffix;
it constructs no two-key joint model or independence premise. `gather_history`
retains the selected provider and exact realization/reference-model identities.
The actual one-provider native
controls take the ordered fast path and retain coefficient order, false verdicts, stale refusal and empty
rational selection. Literal reversed/duplicate-key controls test metadata alone.
`runReconciled?_original` keeps original model values under explicit reconciled
factory equations. This supplies neither source authentication nor frozen replay.
For an ordered nonempty list of base-field values in a caller's actual
`RealPrefix.Model`, installed as the only nonrational prefix,
`Gather.run_registered_many` derives target selection and the identity-factory
equations and preserves every original value at its source index.
`Gather.run_registered` is its singleton case.
The model carries provider interpretations and relative-transcendence/progress
laws; a bounded `rcf_constant` registration alone does not construct it.
[Catalog controls](../../conformance/HexRCF/GatherCatalog.lean) include a false
existential and refusal when no installed prefix admits every original key path.
This is a producer API, not literal replay or source-goal quotation. The manual
gives direct API examples. The owner's actual native finite-joint realization
law is available. General frozen tower replay and source authentication still
need checked owner data connected by the adapter's certificate assembly.

`InverseReplay.check` validates a supplied closed-coefficient inverse equation after
preflighting the supplied original divisors. Its source theorem binds the output to
the inverse of an authenticated real coefficient; its domain theorem proves every
supplied guard nonzero at the same selected root. The frozen √2 regression checks
scalar, original-packing and inverse graphs independently of their Mathlib-free
producer. Zero guards precede missing evidence. This is coefficient-source replay,
not a complete tower certificate or new syntax recognition. Original guard collection,
source identities and the ordinary-real predecessor model remain explicit inputs.

`Realization.exists_real` turns an accepted one-infinitesimal BKR replay into
an ordinary real witness for the complete shared source formula. The fixed
coefficient field has a supplied ordered real embedding; constant lifting
preserves all source atoms, including domain guards. The
[realization regressions](../../conformance/HexRCF/Realization.lean) freeze a root
of `X − (1 + ε)` and prove the whole conjunction `1 < x ∧ x ≤ 2`, with changed
context/coefficient, missing-child and invalid-row controls. This direct API
still requires frontend coefficient/divisor authentication and source reification;
it does not discharge general nested or successive-infinitesimal realization.

`NativeFormula.row_real` connects the owner's actual `Context.realize_values`
to every coordinate and atom of the existing shared formula at one native
point. `exists_real` preserves explicitly inherited-base coefficient identities
and realizes a true row at one ordinary witness; `not_forall` gives a real
counterexample from a false point row. The
[native formula proofs](../../conformance/HexRCF/NativeFormulaConformance.lean)
use a positive infinitesimal sample and authenticated coefficient `2` for joint
affine bounds. A second fixture realizes two successive native infinitesimals
jointly in `0 < b < a²` and `0 < a < 1`, using one ordinary reader. These
internal finite values do not expand the one-variable frontend. The proofs
audit their complete dependencies. The row is a
standalone point evaluator; `Samples.run` and `Tower.Sample.signs` do not
use it. It performs native sign production. Frozen replay,
original-source/divisor authentication, automatic selected-conjugate
binding and global root coverage remain separate.

`NativeSpecialize.eval_read` connects the actual coefficient grouping and
Horner evaluation to the source atom on a partial closed domain, without
assuming a global injective real interpretation. `row_real` realizes every
specialized atom and requested original divisor at one ordinary reader, and
derives normalized sizes (hence degrees) at reader coefficient coordinates from
the recorded leading signs. It also exports the domain-relative negation law.
`true_real` preserves the inherited coefficient identities and proves the
matrix, sizes at the original coordinates and all requested real divisor nonvanishing; `not_forall` uses a false
point row as a universal counterexample. The
[native specialization proofs](../../conformance/HexRCF/NativeSpecializeConformance.lean)
exercise affine inequalities with `2 - x ≠ 0`, a false row, successive
infinitesimals, distinct zero/constant sizes, leading cancellation and a
nonzero infinitesimal leading coefficient.

`NativeSamples.row_converted` proves agreement with `Tower.Sample.signs` after
its actual coefficient conversion, using the owner conversion model in an
ordered model field. The shared specialization proof works in that field;
its existing real API is preserved. Conversion preserves original divisor signs
and, in an infinite model field, the ambient polynomials, degrees and normalized
sizes. `true_real` and `not_forall` connect true and false point rows with
inherited base/provider coordinates to finite ordinary realization. Provider
history and those inherited identities are explicit; `true_real` retains supplied
original divisors, while `not_forall` takes no guards. `Origin.RealValue` does not
fix arbitrary selected-root coordinates such as √2 in an algebraic suffix;
a separate finite-reader source identity proof is still needed for them.
The [sample conversion tests](../../conformance/HexRCF/NativeSamplesConformance.lean)
check the actual positive `X²-2` section, repeated and zero atoms, leading
cancellation, half-open guards, an empty traversal and changed source
coordinates, plus original/converted size vectors distinguishing zero and
constants. A nested section retains the actual selected √2 coefficient and
checks conversion of its row and sizes. Its coefficient identity is in the owner
model, not the finite point reader. Kernel proofs check its positive and
wrong-conjugate rows; actual true/false point consumers construct inherited
rational identities and retain a parent guard. Complete cell certificates and frozen
assembly remain obligations.

`NativeSources.true_real` realizes a proved unique shared coefficient-selection
formula together with the source matrix. Selected algebraic suffix coordinates
are identified at the same finite reader as the sample, with supplied guards and
source sizes retained. `not_forall` retains those identities and guards for a
universal counterexample. The [source-identity tests](../../conformance/HexRCF/NativeSourcesConformance.lean)
use the actual positive √2 coefficient and a further selected root, reject its
negative conjugate and retain a supplied nonzero guard in the counterexample.
The uniqueness
proof, provider history and native row remain explicit; this does not implement
generic source quotation or frozen cell coverage.

`NativeSelection.selection` translates the owner's checked rational-root
constraints to the shared integer schema and reuses its uniqueness proof.
`translate_identity` identifies the root through a proved rational projection
of wrapped predecessor values;
`relation` authenticates rational-polynomial coordinates in a selected generator.
Positive denominator clearing preserves all six comparisons and value equations.
The [generated-selector tests](../../conformance/HexRCF/NativeSelectionConformance.lean)
use frozen √2 descriptors with derivative signs and rational endpoints, a
further-root finite-reader witness composed from an existing source fact,
negative-conjugate native rows and nontrivial denominator clearing. This is
source-selection construction; general frozen context/cell replay and source
quotation still require their checked assembly.

`SectionBuild.build` produces a proposed frozen selected section and its ordered
joint row. `SectionReplay.check` validates those records, preflighting supplied
original divisors before parsing; `check_sound` returns one real witness and
`check_false` returns only a point counterexample. `checkWith` rejects missing stored literals and retains missing
intermediate arithmetic requests through the owner's supplied equal operations.
`ScalarPacket.read`/`restore` check and retain demanded scalar evidence.
`ScalarPacket.quoteWith`, inside `RootQuote.runWith`, restores the exact original
optional-reader equation through a supplied checked equality of contexts. Its
legacy-fixture regression uses depth 32768; fully frozen public-module replay
still needs the owner's signature-codec literal equation.
The public packet regression
instead retains canonical encoder expressions in node and nested-moment context
slots. It quotes a nonconstant scalar query, decodes a coefficient from that
fact alone and proves its selected real value. Dependent branch proofs move
by checked equality elimination; explicit replay functions remain abstract
during conversion before instantiation. A fresh audit rechecks imported bodies
with the unchanged producer guard. This does not install the general tactic.
`RootHeader.quoteWith` reconstructs a root and independently parses its original
raw subject through `RootReplay.readDescriptor_subject`. Their checked binding,
quoted under one reflection budget, supplies the raw-root identity needed by a
subsequent scalar packet. The [public consumer](../../conformance/HexRCF/RootHeaderPacket.lean)
constructs a new root/context, and the [coefficient consumer](../../conformance/HexRCF/RootHeaderValues.lean)
proves its selected real value and positivity without the old fixture's root
identity. Canonical signature roundtrips use the existing public law at the
actual encoded subject. `SignatureQuote.decoder` consumes the owner's public
literal equation and a checked binding to the exact supplied signature. The
new cubic packet retains frozen numerical node and nested-moment signatures;
the [fresh signature tests](../../conformance/HexRCF/FrozenSignatureProofs.lean)
check distinct subjects and wrong bindings. This does not authenticate arbitrary
registries or construct origin histories or deeper frozen root frames.
`RootContext.packWith` assembles the actual native child from a closed retained
parent and a checked descriptor, retaining the owner's serialization expression
and checking its signature. The [ordinary-model regression](../../conformance/HexRCF/RootContextConformance.lean)
retains the coefficient's selected value and positive sign; its fresh audit
also excludes serialization and graph encoding in the new packing bodies.
This is checked typed-context construction, not fully frozen history assembly.
`RootPrepare.prepareWith` retains a reconstructed descriptor and native context
behind checked private definitions, with exact header and context equations.
The [anonymous-reader regression](../../conformance/HexRCF/RootPreparePacket.lean)
composes its decoder with `ScalarPacket.quoteWith` to recover the original
reader's equation. Header reconstruction, retention and replay share one
request; retention and simplification poll heartbeats and cancellation.
`SectionQuote.finish` freshly reifies the original target and checks its matrix,
valuation and ordered original-divisor identities before transporting a proof.
The [fresh-source tests](../../conformance/HexRCF/SectionProduceConformance.lean)
produce new evidence for the actual reified matrix over an authenticated √2
fixture; a [separate compilation unit](../../conformance/HexRCF/SectionOrdinaryConformance.lean)
quotes it again, audits its complete axiom inventory, and scans its local
proof body and auxiliaries for five producer names; imported bodies are leaves.
This selected-section boundary
does not discover arbitrary source coefficients, cover point roots/sectors or
register a new tactic handler. General frozen context/history and cell coverage,
all reached packing/inverse assembly and accepted algebraic completeness remain
extension obligations.

`PointBuild.build` proposes ordinary parent-field witnesses from the owner's
root family, including sectors whose boundaries have point or linear heads.
`PointReplay.check`/`checkWith` independently restore the literal point and
check its entire matrix after original divisor preflight. `check_sound` gives
one witness, while `check_false` gives a universal counterexample.
The shared `Quote.finish` boundary behind point/section quotation validates
the canonical checker's exact arity and enforces original-divisor identities
as mandatory input checks; the source equivalence remains unconditional.
`PointQuote.finish` authenticates the original existential matrix, coefficient
valuation and ordered divisors before quotation. The
[source tests](../../conformance/HexRCF/PointProduceConformance.lean) produce √2,
a point above it, a point between 1 and √2, and a guarded point using two
ordered divisors, a zero section and a left ray; a
[fresh module](../../conformance/HexRCF/PointOrdinaryConformance.lean)
quotes the between-roots source again. This is fixed-parent point quotation,
not complete cell replay or a new handler. Nonlinear selected boundaries and
arbitrary source/history reconstruction remain outside this producer.

`RootReplay.read` checks a frozen full-derivative graph for one polynomial and
extracts descriptors from its accepted shared table. It retains every table
word and the exact head/open endpoints; supplied guards are checked first.
The [frozen tests](../../conformance/HexRCF/RootReplayConformance.lean) check both
roots of X²−2, constant/empty tables and exact evidence/divisor rejection.
A [fresh ordinary proof](../../conformance/HexRCF/RootReplayOrdinaryConformance.lean)
consumes emitted-root and domain laws. `RootReplay.Result.coverage` and
`ordered` compose the owner's supplied-replay exports to prove exact
interpreted-root coverage, value Nodup and strict ordering in a lawful
real-closed parent model, without a native producer equation. Query heads must
be squarefree; this reader installs no new handler.

`RootReplay.readWith` uses five equal supplied predecessor operations during
graph replay and derivative extraction. The shared `RootTable` implementation
transports checked descriptors through the owner's operation equality and
retains the accepted tree and extraction equation. Its equality theorem
preserves the canonical reader's exact result and errors. The
[nested table regression](../../conformance/HexRCF/NestedRootProduceConformance.lean)
restores X²−√2 in (1,2), producing and independently checking five scalar
seeds and three reached records without pre-supplied row facts. Its ordinary
real witness and [fresh import audit](../../conformance/HexRCF/NestedRootOrdinaryConformance.lean)
use the authenticated positive √2 parent. Missing records, same-degree changed heads
and changed endpoints reject; a zero collection budget exposes a missing record without production.
Arbitrary recursive history assembly remains required. The generic
ordinary-model `CellReplay.check_sound` theorem derives complete-cell soundness
from the accepted whole-line root table, checked radical identities,
adjacent-root bounds and whole same-point rows. Regressions cover both the rational base
and ℚ(√2). The fixed algebraic matrix
checks two root sections and three ordinary sectors for X²−√2 with 21 frozen
scalar packets, quotes two original real sources and audits their actual proof
bodies. Original divisor preflight precedes decoding; accepted false remains
diagnostic. These are finite supplied certificates, not general algebraic
construction, source/provider-history reconstruction, all-live transport or a
strict compiled checker with arbitrary missing predecessor records.

`SelectedFormula.checkRow` and `checkRowWith` check a complete shared-formula
row at one ordinary selected real root. `row_sound`, `row_false` and
`row_domains` preserve the source row and supplied divisor values. The
[frozen selected-root regression](../../conformance/HexRCF/SelectedRoot/Proofs.lean)
proves `∃ x : ℝ, x² = Real.sqrt 2 ∧ 1 < x ∧ x < 2` in the original native
field, with ordinary kernel and producer-exclusion checks. This row interface
requires a faithful parent model and authenticated source inputs; it is not
complete root coverage, a generic tactic certificate or nested infinitesimal
realization.

`SelectedFormula.checkBytes` and `checkBytesWith` compose the owner's lexical
byte decoder with this row check. Supplied original divisors are checked before
parsing. The outer error preserves decoding and authentication failures,
including version, root-binding and stored-sign failures; evidence rejection
can occur in either layer. Replay errors and diagnostic false remain distinct.
The limits bound lexical decoding only: compiled canonical arithmetic, or cached
arithmetic on a fact miss, can run native production outside those limits.
Decoding also depends on the value codec; the fixture uses the strict sign-fact
codec and its kernel proofs use writer/parser laws without evaluating production.
The fresh byte regression proves the same original real sentence through a
checked writer binding and lexical-limit proof. This still requires a faithful
parent model and source authentication.

`RootTransport.read` checks the full mapped descriptor identity before assembling
a selected-root context conversion. `readWith` uses equal supplied coefficient
maps and operation dictionaries; the owner’s `adjoinWith` law preserves every
original context value at the same selected root. The
[frozen transport regressions](../../conformance/HexRCF/RootTransportConformance.lean)
accept nonempty divisor guards, reject a valid wrong conjugate and altered
derivative word as binding errors, reject stale or missing records as evidence
errors, and reject a zero divisor before parsing. A
[fresh ordinary consumer](../../conformance/HexRCF/RootTransportOrdinaryConformance.lean)
checks the actual theorem bodies, owner laws and exact three-axiom inventory.
The accepted result retains its source guards and proves their conversion
preserves nonzero values. Producer exclusion is checked during acceptance,
while local body scans treat imported declarations as leaves. This is one checked
conversion step; general history and finite scalar packing still require their
own assembly.

The [deeper frozen transport](../../conformance/HexRCF/NestedTransport/Read.lean)
checks a second selected descriptor after rebuilding its coefficient context.
Its [ordinary source proof](../../conformance/HexRCF/NestedTransport/Ordinary.lean)
uses the actual converted root as the witness for
`∃ x : ℝ, x² = Real.sqrt 2 ∧ 1<x ∧ x<2`. Conversion identity links it to
the original descriptor, whose membership and endpoints prove the property.
A checked frame retains the exact context signature; supplied predecessor
operations and proved monic reduction avoid native sign production in
ordinary-kernel replay.
The [controls](../../conformance/HexRCF/NestedTransport/Controls.lean) reject a
different source descriptor and a self-consistent different endpoint at the
binding boundary; they also reject an omitted individual higher-level record
and malformed endpoint evidence, pin refusal to decode without a required
predecessor literal, and preflight zero guards before malformed data. This consumes one fixed
authenticated parent and its finite records; arbitrary history and complete
root/cell assembly remain required.

`FiniteSigns.check` validates all original guard signs and a complete matrix
at one ordinary selected point through the owner's joint finite replay laws.
`FiniteQuote.finish` authenticates the exact source formula, coefficient
valuation and ordered original divisors, derives their nonvanishing in the
kernel, and checks the quoted proof against the original goal. False rows are
point diagnostics. They do not refute an existential goal or imply complete
root/cell coverage.
The [frozen source regression](../../conformance/HexRCF/FiniteMatrix/Quote.lean)
quotes the whole nested-root matrix and a source with a retained divisor.
Its [fresh audit](../../conformance/HexRCF/FiniteMatrix/Ordinary.lean) follows all
project types and bodies, excludes the named earlier source proofs and reuse of the other quoted source, and pins the
standard three axioms. Actual reader conversions and rebuilt decisions also
pass active kernel producer diagnostics. This fixed-parent API regression
uses 31 scalar facts, 43 packing records and 21 stored-sign records; it does
not complete general history restoration or complete cell search.

`CellRead.read` restores a complete supplied section/sector matrix over a
parent with a lawful ordinary real model. `CellReplay.check` checks every
original divisor and the radical identities connecting all specialized atoms
to the full root table, then strictly folds the checked rows. Coverage, sample
membership and sign constancy are proved from accepted evidence.
`CellQuote.finish` authenticates the freshly reified source, ordered divisor
identities and fixed coefficient valuation before emitting its kernel proof.
The [five-cell regressions](../../conformance/HexRCF/CellReplay/Quoted.lean) cover
both quantifiers, diagnostic false results and a retained negative divisor.
The [packet controls](../../conformance/HexRCF/CellReplay/Refusals.lean) reject
changed point/root identities, invalid context indices, cyclic graphs, missing basis evidence
and an invalid later row. The reader decodes all rows regardless of the matrix. These frozen rational
regressions validate the generic assembly. Additional controls authenticate a
nonempty coefficient valuation, two ordered original divisors, endpoint presence
and an empty root table with one unbounded sector. The
[algebraic matrix](../../conformance/HexRCF/CellReplay/Algebraic/Quoted.lean)
uses `CellRead.collect` with the shared operation-parametric row/sector readers
and transports their accepted data into `CellReplay.check_sound`.
`CellReplay.Evidence.changeFormula` reuses checked rows only when the entire
ordered specialization list is equal, including repeated, zero and domain-guard
atoms. The new formula still needs a fresh strict fold and original-source
quotation. Comparison and Boolean controls
cover both quantifiers, all six comparisons and changed-order refusal over the
same algebraic packet.

`CellBuild.prepare` preflights original guards, then constructs the actual
radical carrier and complete root table through `RootBuild.prepare`. Its
progress theorem consumes the ordinary parent model and owner laws without
assuming a carrier, squarefreeness or a returned root list. `CellBuild.build`
produces all rows at proposed ordinary points, whose strict boundary signs
are checked. Construction controls reproduce
the existing algebraic packet and retain constant/zero cases and refusals.
Complete algebraic source production,
source/provider history, automatic common-field certification and accepted
algebraic completeness remain separate obligations.

`CellDiscover.run` obtains ordinary sector points from the owner’s
complete partition and converts every coefficient and original divisor into
its actual common context. `CellAlignment.aligned` proves exact agreement of
the partition’s ordered real boundaries with the independently checked radical
root table; `dimensions` derives the sector count. Accepted replay preserves
the original shared sentence and guards through the actual collection model.
Discovery controls cover enlarged-context
refusal, selected conjugates, zero atoms and half-open endpoint guards. Native
conversion history is not frozen history evidence, and total frontend
acceptance and strict arbitrary-missing-record compiled replay remain open.

`CellDiscover.run` uses `SectorRequest.points` and `SectorRequest.Cut` to select
points through the owner’s proved endpoint requests. `CellAlignment.sector_vector` relates the exact returned points to the
independently checked ordered root cells. `CellProgress` proves existence of typed
section, sector and exact ordinary-point rows from the actual owner producers.
`CellDecision.complete` proves mathematical existence of accepted typed evidence
and exact true/false diagnostic semantics at the original coefficient values,
under an explicit ordinary-real parent model and nonzero original guards.
Row production has a substantial observed cost. Frozen histories and strict arbitrary-missing-record compiled checking remain
separate from the finite-codec restoration and quotation laws below.

`CellBuild.evidence` produces typed cells before freezing them in the existing
layout. `CellDiscover.run_success` proves that the actual native discovery
returns those frozen rows and both exact original-coefficient verdicts under
an ordinary-real parent model and nonzero original guards. The exact returned
vector is covered by `CellAlignment.sector_vector`. Native construction is
separate from the frozen-history and general frontend acceptance obligations.

`CompleteReplay.read` independently restores the full root table and complete
cell payload before `check` validates the radical identities and strict fold.
`check_sound` and `check_domains` apply to arbitrary supplied literal packets.
`RootCodec.read_covered` and `RootTableCodec.read_covered` derive exact descriptor
and full-table restoration from finite literal coverage through the public
owner binding and graph laws. `CellFootprint.coefficients` retains every stored
row/point/graph coefficient, including unreachable entries and duplicates.
`CellBuild.packet_read` requires the same encoder when replacing a decoder.

`CellDiscover.run` emits both `rootGraph` and `cells`; `Packet.rootGraph_eq`
binds its serialized root graph to its actual typed root table under the native
writer's hashing. `run_replay` restores the cell payload, and `run_complete`
checks both emitted packets with the returned native context's codec, retaining
both original-coefficient verdicts. `CellQuote.finishPacket` authenticates that
complete check against the freshly reified original goal, ordered original
divisors and fixed coefficient valuation. Its fresh source-body audits reuse
independently checked typed fixture data and finite codec laws; this is not a
new literal-reader reduction measurement.

`GatherCells.build` preflights original typed guards, gathers independently
owned native values, and emits complete packets. Coefficient arity and original
guard order are independent of owner count; repeated coordinates are retained.
`build_complete` derives gathering and both accepted verdicts from compatible
origins and an ordinary base interpretation. `NumberField.model_read` and
`GatherCells.field_value` identify transported selected-field coordinates with
their original real values through the actual canonical owner reader.
`build_sound` also derives compatible origins, guard validity and both accepted
verdicts from the successful return, within the ordinary base interpretation.

`AlgebraicCells.build` automatically constructs checked presentations
from original `RealAlgebraicNumber` inputs. Exactly recognized rationals remain
parent points in the rational predecessor; other inputs use selected roots.
Independent finite indices retain
coefficient order, repeated coordinates and every original guard. Its complete
progress theorem derives the rational interpretation, compatible owners and
both original-value verdicts; `build_domains` concludes nonzero original real
divisors. `build_sound` concludes both verdicts from the successful build equation
without assuming guard validity. Every declared input is presented and gathered;
unused irrational inputs can enlarge the tower. A stronger stress case
does not finish within a 15-minute limit.

`RationalQuote.decoder` proposes public decoding equations for canonical
rational-base payloads. Its codec check uses reducible transparency and declines
selected-root child codecs without unfolding their producer. The enclosing
`RootQuote.quote` checks the exact proposed equations. This does not handle
extension-context scalars or authenticate source/provider histories.

`AlgebraicPreparation.prepare` returns ordered `AlgebraicPreparation.Inputs`
from a source goal, with ordinary-kernel coefficient/divisor identities and one
shared reflection budget. Its prepared record retains separate ordered indices
and can invoke the native packet producer without a primitive common-field
certificate. Computed proposals still require literal authentication before
quotation; this API installs no additional tactic handler.

`CellOperations.check` replays a complete packet with the owner's existing
checked `Replay.Operations` dictionary. `check_eq` preserves every canonical
result and error, including original guard preflight, both verdicts and the
root/cut indices. `accept?` exposes only true acceptance to record assembly;
the public checker retains its typed failures and diagnostic false result.
`RealModel.build` constructs the ordinary-real interpretation of a closed
retained base/root context from its actual descriptors, encoding proofs and
supplied real base model. Original source-value identities remain required.
`CellQuote.finishOperations` checks an ordinary proof of the exact supplied
predicate, transports acceptance to the canonical checker and authenticates
the original goal, fixed valuation and every source divisor. Failed calls
restore metavariables and auxiliary declarations.

These results do not reconstruct general frozen source/provider/predecessor
histories, collect every intermediate reached arithmetic record, establish
strict compiled rejection of arbitrary missing records or complete frontend
acceptance. Native codec lawfulness is not a replacement for those obligations.

`NumberField.cells` starts native complete-cell production from an original
selected real algebraic generator and its `QAdjoin` coordinates. It preflights
original guards before the existing owner factory, and `cellsWith` reuses a
checked presentation. `cellsWith_spec` retains the actual execution trace and
both original-coefficient verdicts without a supplied parent model.
`cellsWith_complete` and `cells_complete` extend that composition to independent
checking of both emitted root/cell fields at the original selected-coordinate
values. General frozen-history restoration and frontend acceptance remain
separate. The algebraic-cell manual gives a runnable API example.
