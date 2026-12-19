# Phase-2 scaffolding review: HexRealClosure

- Source basis: `9486e4a75740443e09712facf02d2ecbaa1d1049`, read together with the module docstrings of #11519
- SPEC: `HexRealClosure/SPEC/hex-real-closure.md` (also `HexRealClosure/README.md`, `HexRealClosure/OVERVIEW.md`)
- Also consulted: `reports/real-closure-inverse-api.md`
- Reviewer: Claude sub-agent, independent of the authors

Scope: all 104 non-test modules under `HexRealClosure/` were read in full. The 46 `*Tests`/`*Checks`
modules were read only where they bear on a review question. Downstream consumers checked:
`HexRealClosureTheory`, `HexRealCoefficients`, `HexRealTactic`.

## Declaration ledger

Line numbers point at the `def`/`structure`/`theorem` unless noted.

| SPEC item | Status | Location |
| --- | --- | --- |
| `Yun.decompose`, `decomposeRaw`, `check`, `reconstruct` | present; loop matches SPEC (monic `z`, `u = lc F`, fuel `deg+1`; `check` verifies product, multiplicities, monic, squarefree, pairwise gcd, degree sum) | `Yun.lean:188`, `:320`, `:342` |
| `Bounds.find?` / `Bounds.check` | present; dyadic `2^j`, `j = 1..2(n+1)`, then height `2 + Σ|aᵢ|`, as SPEC | `Bounds.lean:73`, `:32` |
| Bisection frontier, budget `2(deg+1)`, deflation on root cuts | present, as SPEC | `Bisection*.lean`, `IsolationRoots.lean` |
| Cell completion (count 0 / 1 / at least 2; BKR on all derivatives) | present, as SPEC; re-prepares domains (Finding 3) | `IsolationRoots.lean:94` (`Route.complete`) |
| Root comparison order (linear monic heads, shared Thom order, endpoints, joint descriptor) | present, as SPEC | `RootOrder.lean` |
| Step 5 "merge factor lists" | present but by insertion sort, quadratic (Finding 1) | `RootOrder.lean:148`, `CompleteRoots.lean:38`, `RootPolicy.lean:129` |
| `roots` / `roots?` (generic) | present; `roots` is a total form with `panic!` (Finding 2) | `CompleteRoots.lean:32`, `:44-50` |
| `Tower.Context.roots` | present | `TowerRoots.lean:149` |
| `Context.constant`, `Context.infinitesimal` | present as `RealContext.constant` and the infinitesimal stage of `BaseContext` | `BaseContext.lean:108` |
| `Context.adjoin` | present (tower: total `.get` of `adjoin?`; algebraic: `Algebraic.Context.adjoin`/`extend`) | `FrameFormat.lean:40`, `TowerContext.lean:342`, `AlgebraicContext.lean:24` |
| `Element` ops `add/neg/mul/inv/sign/compare/equal`, `inv 0 = 0` | present; inverse is `monicize(gcd(p,q))`, `h = p/g`, `xgcdLeft(q,h)`, scaled by the gcd leading coefficient inverse; zero maps to zero. `neg` re-queries sign (Finding 9) | `Algebraic.lean:701` (`neg`), `Algebraic.lean:747` (`inv?`), `BaseContext.lean:580` |
| `Element.inv?` | present | `Algebraic.lean:747`, `BaseContext.lean:580` |
| `Context.equal` / `compare` | present | `TowerOrder.lean:25` |
| `Context.transport`, `enlarge` | functionality present as `Conversion`/`Context.refine`/`Context.enlarge?`; no declaration named `Context.transport` (Finding 10) | `TowerRefinement.lean:44`, `TowerEnlarge.lean:63` |
| `Sample.section`, `sector` | `section`, `Partition`, `Family.sector?`/`sectorBetween?` present; no `Sample.sector` (Finding 10) | `Sample.lean:117`, `:354` |
| `certify`, `Replay.check` | absent from core (Finding 10) | none |
| `Realization.check` | absent from core; its statement quantifies over `ℝ`, so it belongs to the companion | none |
| `Replay.Operations`, query operations | present | `RecordReaders.lean:33`, `QueryOperations.lean` |
| `Element.pack`, `SignFact`, `Element.missing` | present; `pack` matches SPEC (a constant remainder without a fact uses the predecessor sign; a missing nonconstant fact maps to `Element.missing`) | `SignFacts.lean:108`, `:116` |
| `Element.signCodec`, `Context.childPackets` | present | `SignCodec.lean`, `ChildPackets.lean:37` |
| `Shared`, `Shared.value/polynomial/register?/gather?/enlarge?` | present | `LiveContext.lean:87`, `:163`, `:361`, `:367`, `:384`, `:510` |
| `Request.gather?`, `Collection.enlarge?` (zero-check fast path, transport fallback) | present, as SPEC | `LiveRequest.lean` |
| `RealChain.reorder?`, `Inclusion.make?` (adjacent exchanges), `make?_success` | present | `BasePermutation.lean`, `BasePermutationTotal.lean`, `BaseStagedReorder.lean:78` |
| `BaseReconciliation.make?`, `value_eq_ordered`, `eq_ofOrdered` | present | `BaseReconciliation.lean:56`, `:105` |
| `Inclusion.reconcileBase?`, `Shared.gatherReconciled?`, `SharedBase.chooseReconciled?` | present | `TowerInclusion.lean`, `ReconciledGather.lean`, `ReconciledBase.lean` |
| `Collection.preserve_twice` | in companion (correct placement) | `HexRealClosureTheory/LiveRequest.lean:710` |
| `NumberField.present?`, `packQAdjoin`/`packQAdjoin?` | present | `NumberFieldTower.lean:95`, `QAdjoin.lean:27` |
| `Trivial.roots`/`compare`, `Trivial.Map` | present; `Map.canonical` total form with `panicWith` (Finding 2) | `Trivial.lean:52`, `TrivialTower.lean:105-109` |
| Serialization (`writeBytes`/`readBytes`/text/`Repr`, round-trip theorems) | present; `ReprFormat.unwrap` fallback (Finding 2) | `TowerBytes.lean`, `RootFrame.lean`, `FrameRoundtrip.lean`, `RootFormat.lean`, `RootBytes.lean`, `TowerRepr.lean:34` |
| `Packing.Inverse.Equation`, `make?`, `readMemo?`, `toEquation` (Supplied inverse proof and API review) | present. Confirmed: private constructor; `make?` checks `argument.sign ≠ 0` and observed signs `[argument.sign, 0]`; no producer runs | `InverseEquation.lean` |
| `Trivial.compare_eq`, `roots_eq`, `present?_success`, `packQAdjoin_checked`, `*_sound` theorems | in companion (correct placement) | `HexRealClosureTheory/*` |

## Phase-2 questions

### Does each upstream library expose everything this one needs?

Mostly. One gap: `HexSignDet` has no prepared-domain variant of `Descriptor.buildRoots`
(`HexSignDet/RootList.lean:368`). So `Route.complete` prepares each Sturm domain a second time even
though the cell already holds a prepared domain (`IsolationRoots.lean:90-92`, Finding 3). No other
upstream gap: the imports of HexPoly, HexSturm, HexSignDet, HexRealAlgebraic, HexRealRoots,
HexRationalFn, HexOrderedFn and HexNumberField are all used through their public API.

### Lemmas about intermediate quantities that the SPEC doesn't mention

The companion opens `import all` on core modules in 15 files (`BaseContext`, `InversePacking`,
`Sample`, `Packing`, `ValueSigns`, `RecordPackets`, `InversePackets`, `Algebraic`,
`BasePresentation`, `BasePermutation`, `TowerCache`, `LiveContext`, `ReconciledGather`, ...). So the
correspondence proofs need characterization lemmas about private intermediate state that the core
does not export (Finding 12). The core already carries the unfolding lemmas the proofs use, for
example `Map.canonical?_eq`, `Shared.*_spec/_maps`, `Root.sortBy_perm` and `Context.signQuery_const`.

### Are the theorem statements faithful to the SPEC?

Yes for the core-resident theorems: `adjoin_isSome`, `make?_success`, `make?_ordered`,
`reorder?_success`, `repr_roundtrip`, the serialization round trips and the `*_perm` sort lemmas.
Semantic theorems (`*_sound`, `roots_spec`, `transport_sound`, `Replay.check_sound`) are companion
obligations and are out of scope here. Note that every unreachability theorem cited in Finding 2
is conditional on a `Model`, meaning an interpretation into an ordered field.

### Missing imports or DAG violations

None. HexRealClosure imports modules from HexPoly, HexSturm, HexSignDet, HexRealAlgebraic,
HexOrderedFn, HexRationalFn, HexRealRoots and HexNumberField. The last three are not direct
`libraries.yml` deps (`libraries.yml:727-728`), but all three are in the transitive closure I
computed with `libgraph.reachable_dependencies`, which is what `check_dag.py`/`may_import` accept.
No Mathlib import. `HexRealTactic` does not import HexRealClosure (grep: no hits).

Precondition note (at the source basis): `libraries.yml:730` has `done_through: 0`, so Phase 1 is not recorded as done
for this library.

### Does every committed data body implement the SPEC contract (no data placeholders)?

Searches: `sorry`, `axiom`, `@[extern]`, `implemented_by`, `partial`, `unsafe`, `native_decide`
across the 104 modules: no hits. No body returns its input unchanged, `0`, `none` or an empty list
as a stand-in.

There are nine fallback sites. Every fallback value is correct or unreachable, and each docstring
says the companion proves it unreachable. None is classified in the SPEC as design-principles §8
requires (Finding 2):

| Site | Fallback | Unreachability theorem |
| --- | --- | --- |
| `CompleteRoots.lean:50` `Roots.roots` | `panic!`, `.all` | `HexRealClosureTheory/RootTotal.lean:134` `roots?_success`, `:147` `roots_success` |
| `RootPolicy.lean:150` `Roots.Policy.roots` | `panic!`, `.all` | `HexRealClosureTheory/RootPolicy.lean:248`, `:305` |
| `TowerRoots.lean:121` `Tower.Root.compare` | `panic!`, `.eq` | `HexRealClosureTheory/TowerRoots.lean:132` `Root.compare?_correct` |
| `RootCollection.lean:106` `Tower.Context.collect` | `panic!`, `Collection.empty` (would drop every root) | `HexRealClosureTheory/RootCollection.lean:157` `Context.collect_success` |
| `Canonical.lean:63` `Root.toCanonical` | `panicWith 0` | `HexRealClosureTheory/Canonical.lean:250` `Root.canonical?_isSome` |
| `TrivialTower.lean:109` `Trivial.Map.canonical` | `panicWith 0` | `HexRealClosureTheory/TrivialTower.lean:163` `Map.Model.canonical?_isSome` |
| `Algebraic.lean:226` `Context.signQuery` | silent `0` on `.error`; if reached, a nonzero value would be packed as zero | `HexRealClosureTheory/Algebraic.lean:98` `Context.signQuery_spec` |
| `TowerRepr.lean:34` `ReprFormat.unwrap` | `panicWith` (base `0`, `.point 0`, `.all`) | reachable only on non-printed text; `repr_roundtrip` theorems; `Except String` readers exist for untrusted input (the standard `!` convention) |
| `Sample.lean` `Region.sample` `.between` | `headD 0` | follows from `Context.collect_success` |

Opaque values: `SignFacts.lean:108` `Element.missing`, `ValueSigns.lean:116` `missingSign` and
`InverseReplay.lean:77` `missingInverse`. Each is a subtype whose stored value is the correct one
(`⟨Element.ofPoly p, rfl⟩`, `value.sign`, `argument⁻¹`). They block kernel reduction by design and
are not placeholders. The SPEC names only `Element.missing` (Finding 13).

### Does each data body match the SPEC's algorithmic shape?

Yes, except root ordering (Finding 1). Verified against the SPEC:

- the Yun loop;
- the bounds schedule;
- the bisection budget and depth-first order;
- cell completion by count;
- comparison precedence;
- the inverse by gcd/xgcd, reducing only when the result is monic and clean;
- the `Collection.enlarge?` zero-check fast path;
- sample midpoints and the `±1` / `0` choices;
- `SampleSigns` at `r ± ε` via the first nonzero derivative;
- adjacent-exchange base permutation;
- linear `SignFact` lookup, which the SPEC states explicitly;
- `InclusionCache.rebuild?` reuse before appending a level (`TowerCache.lean`);
- `SignRequest.signs?` binding the stored slot without re-reduction (`SignRequests.lean`).

### `@[extern]` bodies

None. Grep for `@[extern]` found no hits, and there is no `HexRealClosure/ffi/` directory.

### Native numeric types round-tripping through Nat/Int

None at the source basis. The one native type in a signature is `TowerCatalog.lean`
`CatalogItem.digest : UInt64`, a lookup digest compared directly as a `UInt64`, not a round trip
through `Nat`/`Int`. Signs are `Int` by design; `Fin` appears only as an index
(`SignRequest.Checked.index`).

### Grep for `scaffold`, `for now`, `eventual`, `placeholder`, `Phase 1`, `bridge for` (plus `currently`)

The first six terms have no hits in the `.lean` files. `currently`/`yet` hits:

- `IsolationRoots.lean:91`: "Unresolved and whole-line enumeration currently prepares these domains
  again" (Finding 3).
- `Basic.lean:15` "producer currently returns `Except BuildError`" and `Basic.lean:20` "does not yet
  own a dependency graph" (Finding 4).
- `RootFactors.lean:21` "not yet ordered": accurate, not a violation.

OVERVIEW.md hits: `:1158` (the constructor does not deflate by previously collected roots, so tower
representation size can reach `n^r`), `:1477` (one sign query per converted coefficient) and
`:3224`. See Finding 5.

### Canonical fast complexity

There is one violation: quadratic root sorting (Finding 1). Constant-factor issues are Findings 3
and 9.

### One-line aliases, core-lemma duplicates, misleading names

- About 70 pairs of a private `X_proof` and a public `X := X_proof ...`, for example
  `BaseContext.lean:82-89` (Finding 6).
- Identity aliases `Literal.toJson`/`Literal.ofJson := some` (`ContextData.lean:46,49`) and the
  always-`some` `Context.adjoin?` (Finding 7).
- Duplicated bodies (Finding 8).
- No local `Nat`/`List`/`Array` lemma duplicating core was found (grep for `theorem .*List\.` and
  `Nat\.` statements).
- No name with more than 3 qualifiers that misrepresents its body.
- Namespace leak: `RecordQueries.lean:29` (Finding 11).

### Missing downstream API

- `HexRealCoefficients/SectorRequest.lean:15` `valueOf` casts a sample value through
  `sample.input = family.collection.input`. A sector sample that returns its value directly in
  `family.collection.input.context` is missing (Finding 12).
- The companion's 15 `import all` files are covered in the lemmas question above.
- `HexRealTactic` has no dependency.

### Inverse API report (`reports/real-closure-inverse-api.md`)

Every claim checks out against the source basis (`InverseEquation.lean`): private `Equation`
constructor, the `make?` checks, `readMemo?` via `SelectedSigns.readMemo?`, and `toEquation`
forgetting the candidate. Its consolidation note about `SuppliedInverse` importing `FinitePoint` is
about adapters and does not affect this library.

## Findings

1. **blocker: quadratic insertion sort where the SPEC prescribes a merge.**
   - Locations:
     - `RootOrder.lean:148` `Isolation.Root.sortBy` (insertion through `Root.insertBy`), used by
       `CompleteRoots.lean:38` and `RootPolicy.lean:129`;
     - `RootList.lean:25,35` `Tower.Root.insert`/`sort`, whose docstring admits "the worst case of
       insertion sorting remains quadratic", used by `Sample.lean:351,355`;
     - `Sample.lean:95,104` `Sample.insert`/`boundaries`.
   - Evidence: each comparison is a certified, BKR-backed or common-product sign query. Insertion
     sorting costs Θ(n²) of them for n roots. SPEC step 5 (`hex-real-closure.md:462`) says "Merge
     factor lists", and design-principles §7 requires the canonical O(n log n) comparison count.
   - Fix: replace `sortBy` with an `Except`-threaded merge sort, and give `Tower.Root.sort` and
     `Sample.boundaries` a merge sort with adjacent deduplication on `.eq`. Keep the `*_perm`
     theorems.
2. **follow-up: §8 classification missing for total forms.**
   - Sites: the nine listed above.
   - Evidence: the docstrings cite companion theorems, but `hex-real-closure.md` never classifies
     any of them as `unreachable-by-pipeline-invariant` with the theorem name and invariant.
     `Context.signQuery` silently returns `0`. `Context.collect` falls back to `Collection.empty`.
   - Fix: add SPEC text citing `roots?_success`/`roots_success`, `Root.compare?_correct`,
     `Context.collect_success`, `Root.canonical?_isSome`, `Map.Model.canonical?_isSome` and
     `Context.signQuery_spec`, together with the `Model` invariant. Classify `ReprFormat.unwrap` as
     the `!`-reader convention with `Except` readers for untrusted input. A strict reading of §8
     makes this a SPEC violation; it needs SPEC text, not code.
3. **follow-up: `IsolationRoots.lean:90-92` `Route.complete` re-prepares Sturm domains**, and its
   docstring says "currently".
   - Fix: add a prepared-domain `buildRoots` to `HexSignDet` (`RootList.lean:368`) and pass the
     cell's domain. Otherwise reword the docstring as a permanent cost statement.
4. **follow-up: `Basic.lean:15,20` uses "currently"/"yet" wording** in its module docstring.
   - Fix: state the current contract without temporal qualifiers.
5. **follow-up: OVERVIEW.md `:1158`** records that `collect` does not deflate by previously
   collected roots, giving up to `n^r` representation size and leaving the scaling evaluation open.
   `:1477` records that each coefficient runs its own sign query.
   - Fix: record the decision in the SPEC (accepted cost or planned deflation) and drop "currently".
6. **follow-up: about 70 `private X_proof` / public `X := X_proof` alias pairs.**
   - Locations: BaseContext 36, TowerTransport 24, Algebraic 20, LiveContext 20 and others, for
     example `BaseContext.lean:82-89`.
   - Fix: state the public theorem directly. Theorem bodies are elaborated privately, so the
     indirection appears unnecessary. If the module system does need it, document why once in the
     SPEC.
7. **follow-up: vestigial `Option`.**
   - Evidence: `TowerContext.lean:342` `Context.adjoin?` always succeeds (`FrameFormat.lean:32`
     `adjoin_isSome`) because `Literal.ofJson := some` (`ContextData.lean:49`) and
     `Literal.toJson` is the identity (`:46`).
   - Fix: make `adjoin` total directly and delete the identity aliases.
8. **follow-up: duplicated bodies.**
   - `RootPolicy.lean:34,100` `Roots.Policy.factorEntries`/`assemble` duplicate
     `RootFactors.lean:46,90`. Fix: define the latter as the default policy instance.
   - `FactOperations` (`factAdd..factDiv`), `ReplayOperations` (`replayAdd..replayDiv`) and
     `SignFacts` (`cachedAdd..cachedDiv`) differ only in the pack function. Fix: parametrize once.
   - `Basic.lean` `Expression.inverseCandidate` duplicates the rational slice of the `Algebraic`
     inverse.
9. **follow-up: `Algebraic.lean:701` `Element.neg := ofPoly (0 - a.polynomial)`** re-runs
   `signPoly`, although the sign is the negation of the cached sign. `factNeg`/`replayNeg`/
   `cachedNeg` do the same.
   - Fix: construct the result with the negated cached sign, plus a lemma.
10. **follow-up: SPEC names with no declaration in core.**
    - `certify`, `Replay.check` (`hex-real-closure.md:513`), `Context.transport` (`:510`),
      `Sample.sector` (`:512`), `Context.constant` (implemented as `RealContext.constant`, `:505`).
    - Fix: rename the SPEC rows to the implemented names (`Conversion`/`Context.refine`,
      `Family.sector?`/`sectorBetween?`, `RealContext.constant`) and mark `certify`/`Replay.check`
      as not yet committed. Omitting them is allowed by Phase 1.
11. **follow-up: `RecordQueries.lean:29` opens `namespace Hex.SignDet`** and defines
    `SelectedSigns.readQueries?` in the upstream namespace.
    - Fix: move it into `Hex.RealClosure` or upstream it into HexSignDet.
12. **follow-up: missing downstream API.**
    - `HexRealCoefficients/SectorRequest.lean:15` `valueOf` needs a cast through
      `sample.input = family.collection.input`. Fix: add a `Partition`/`Family` sector accessor that
      returns a value in `family.collection.input.context`.
    - The companion needs `import all` in 15 files. Fix: export the characterization lemmas those
      proofs use.
13. **follow-up: the SPEC names only `Element.missing`.** It should also name the opaques
    `Element.missingSign` (`ValueSigns.lean:116`) and `Element.missingInverse`
    (`InverseReplay.lean:77`) and the kernel-blocking rationale.
14. **follow-up: the `RootCollection.lean` module docstring has no title line**, unlike the other
    modules.

## Verdict

1 blocker (Finding 1) and 13 follow-ups. The fallbacks, opaques and serialization behaviour are
sound, and there are no data placeholders, fake externs or DAG violations. The
`scaffolding-reviewed` token can be committed once the root sorting uses a merge (Finding 1) and
`libraries.yml` records Phase 1 for HexRealClosure (`done_through: 0` at `libraries.yml:730`). I
strongly recommend landing the §8 SPEC classification (Finding 2) together with the token.

## Delta review

- Range: `9486e4a75740443e09712facf02d2ecbaa1d1049..0cb1a09d01d43f26b6f8624929c33d460a665202`, read-only at the range end
- Reviewer: a second Claude sub-agent, independent of the authors and of the review above

Verdict: one blocker, `Algebraic.Element.neg` re-running `signPoly` (finding 9). It is resolved by
#11690, which states in the SPEC and the docstring why negation runs the sign query under the
executable invariant; the fast path is #11684.

Follow-ups, all applied by #11690 or tracked by #11683:

- stale docstrings at `RootOrder.lean:23`, `RootList.lean:16` and `RootPolicy.lean:20-21`;
- the `Output.entries` alias and the redundant `Partition.values` (#11683);
- two implementations of the sector list;
- four module docstrings without a title;
- `OVERVIEW.md` test commands naming modules that moved, and "currently" wording.

No `sorry`, `axiom` or `@[extern]` was added in the range, and the new bodies implement the SPEC
algorithms.

### Second delta review

- Range: `0cb1a09d01d43f26b6f8624929c33d460a665202..f7fea26055bb154c3e0d6058ec0770fbfae04347`
- Reviewer: a third Claude sub-agent, independent of the authors and of the reviews above, read-only

Every def, structure, instance and opaque body changed in the range under `HexRealClosure/` and
`HexRealClosureTheory/` was read against both SPECs and the `PLAN/Phase2.md` questions: data
placeholders, wrong-shape bodies, canonical complexity (§7), externs, native numeric types, grep
words, aliases/duplicates/naming, SPEC faithfulness, DAG/imports, and no `sorry`/`axiom`/`native_decide`.
No blockers; six follow-ups.

From `f7fea26055` to the token base `4bf7a9d227`, the HexRealClosure, HexRealClosureTheory,
HexSignDet and HexSturm sources are unchanged. HexRealRoots gains the root-sum layer of #12021
(`checkSquarefree`, `checkRootSum`, `certifyRootSum`, `queryRootSum` and their theorems), which
adds declarations and leaves the Sturm count and replay definitions used here unchanged.
