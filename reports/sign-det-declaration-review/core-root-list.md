# Full root-list assembly assessment

This assessment covers the 49 named declarations in `HexSignDet/RootList.lean`
and all ten finite comparison laws in `HexSignDet/ThomOrder.lean`.
It is partial computational core review. Finite acceptance and actual successful
producer execution are distinguished from root interpretation and producer
totality, which use the companion's explicit lawful semantic hypotheses.
No phase promotion or performance verdict follows from this assessment.

| Declaration | Assessment |
| --- | --- |
| `Thom.merge` | Merges two lists by the actual full-word comparator. A strictly smaller head is emitted first and a strictly larger one second; equality, undefined comparison and rejected head or slot bindings return an internal system error, never a guessed order. Terminates on the combined length. |
| `Thom.sort` | Top-down merge sort: lists of length below two are returned unchanged, otherwise the two halves are sorted and merged. Every pair adjacent in a successful result was compared by `merge`, so a duplicate word reaches the comparator and is rejected. |
| `Thom.sort_nil` | Sorting the empty list succeeds with no comparison, without a comparator or arithmetic premise. |
| `Thom.sort_singleton` | Normalizes sorting one descriptor to that descriptor, with no comparison; used by the literal replay consumer and the single-row producer theorem. |
| `Thom.merge_perm` | The private merge law: a successful merge returns a permutation of the concatenated inputs. The proof follows the executed comparison branches. |
| `Thom.merge_sorted` | The private merge law: merging two strictly sorted lists gives a strictly sorted result. Each emitted head is related to the remaining elements by the executed comparison, `fullOrder_trans` and `fullOrder_reverse`, without caller-supplied order axioms. |
| `Thom.merge_success` | The private merge law: a merge succeeds if every cross pair compares strictly. Same-side pairs need no premise because merge never compares them. |
| `Thom.sort_perm` | Successful sorting preserves exactly the supplied descriptors, by the merge permutation law on the two halves and `take_append_drop`. |
| `Thom.sort_sorted` | Successful sorting is strictly pairwise ordered by the actual finite comparator; short lists are ordered vacuously. |
| `Thom.sort_success` | Sorting succeeds when every pair of supplied descriptors compares strictly (`Thom.Comparable`). It does not assume that arbitrary comparison results have root semantics. |
| `Descriptor.ofFullRow` | Constructs a full descriptor from a member of an accepted full table with positive degree, literal context identity and count one. The table supplies word width, ternary entries and exact lookup. |
| `Descriptor.ofFullRow_raw` | Identifies the complete raw descriptor as the caller's full descriptor with the row's literal sign word. |
| `Descriptor.ofReplay_ofFullRow` | Rechecking the same checked row returns precisely the constructed full descriptor; allows reuse of the tree-level interface. |
| `Descriptor.extractTable` | Shares accepted table/domain/query evidence across rows. Checks count one for every supplied row and builds its descriptor with `ofFullRow`, in row order; any other count is an internal system error. The supplied membership proof need not claim every table row was passed. |
| `Descriptor.rootsFromTable` | Shared-table extraction followed by `Thom.sort`; an extraction error is returned unchanged. |
| `Descriptor.rootsFromTable_eq_sort` | States that composition as `(extractTable …).bind Thom.sort`, so consumers rewrite through extraction and sorting separately. |
| `Descriptor.rootsFromTable_nil` | Empty supplied row list yields an empty result without a comparison or an arithmetic checker. |
| `Descriptor.extractTable_nil` | Extraction of no rows succeeds with no descriptors. |
| `Descriptor.extractTable_cons` | Exposes the actual count-one recursive branch; retains the exact table membership and constructed descriptor in front of the remaining extraction. |
| `Descriptor.extractTable_success` | Extraction succeeds whenever every supplied row has count one; no comparator premise is involved. |
| `Descriptor.extract` | Literal reference extraction rechecks each full descriptor against the same replay, in row order. Rejects nonunit counts (internal system error), failed descriptor replay (replay error) and recursive failure separately. |
| `Descriptor.rootsFrom` | Literal reference path: `extract` followed by `Thom.sort`, so invalid ordering is rejected separately from extraction errors. |
| `Descriptor.extractTable_eq` | Shared extraction agrees exactly with literal per-descriptor checking for supplied members of the checked table, including errors and row order. It does not silently extend a partial row list to full coverage. |
| `Descriptor.rootsFromTable_eq` | Transfers that agreement through the common `Thom.sort`, including ordering and diagnostics. |
| `Descriptor.extract_signs` | Successful literal extraction keeps exactly the rows' encoding words, in row order. |
| `Descriptor.extract_counts` | Successful literal extraction implies count one for every supplied row; the proof follows each count guard. |
| `Descriptor.extract_raw` | Every extracted descriptor is the caller's literal descriptor with canonical full derivative slots and some sign word. |
| `Descriptor.rootsFrom_extract` | Private: a successful reference result factors through a successful extraction and a successful sort of its output. |
| `Descriptor.rootsFrom_perm` | Successful extraction preserves precisely the supplied encoding words up to permutation. It neither introduces nor drops a supplied row. |
| `Descriptor.rootsFrom_length` | Derives exact output length from the existing permutation law, without unfolding recursion downstream. This is an assembly count, not a theorem about polynomial multiplicity. |
| `Descriptor.rootsFrom_counts` | Arbitrary successful extraction implies count one for every supplied row, through `extract_counts`; no producer provenance is assumed. |
| `Descriptor.rootsFrom_raw` | Every output retains the original literal head, interval and context and canonical full derivative slots. Sorting changes only positions. |
| `Descriptor.rootsFrom_sorted` | Success gives strict pairwise order by the actual finite comparator. Mathematical order is established separately in the companion. |
| `Descriptor.rootsFromTable_perm` | Transfers exact supplied-word preservation through the proved shared/reference-path agreement. |
| `Descriptor.rootsFromTable_sorted` | Transfers strict finite order through that same agreement. |
| `Descriptor.buildRoots` | Prepares the requested domain and builds its full derivative table. Positive-degree heads use shared extraction; constants use the literal reference path. Internal errors are retained; invalid domains return absence. |
| `Descriptor.buildRoots_none` | Public absence is equivalent to failed actual preparation. Internal errors and successful extraction cannot be mistaken for absence. |
| `Descriptor.buildRootsWith` | `buildRoots` on new endpoints for an already prepared head: retargets the domain with `withEndpoints?` instead of preparing again, and takes moment data from and adds it to a `MomentCache`. Absence, internal errors and both degree branches are those of `buildRoots`. |
| `Descriptor.buildRootsWith_eq` | The result component is exactly `buildRoots` for the same head and endpoints, through `withEndpoints_eq` and `buildPreparedWith_eq`; retargeting and the cache change no output. |
| `Descriptor.buildRootsImpl` | The compiled form: prepares once, then runs `buildRootsWith` with an empty cache, so every node shares one domain replay and each moment chain is replayed once. |
| `Descriptor.buildRoots_eq_impl` | The `@[csimp]` registration replacing `buildRoots` by `buildRootsImpl` in compiled code, proved by `buildRootsWith_eq`; kernel and proof clients still see `buildRoots`. |
| `Descriptor.buildRoots_ofTable` | Given actual preparation, table production and extraction equations, returns the actual positive-degree producer result. It is an assembly theorem, not an unconditional success assertion. |
| `Descriptor.buildRoots_ofEmpty` | An actual empty produced full table yields successful empty output in both degree branches, without an ordering assumption. |
| `Descriptor.buildRoots_ofSingle` | Actual single-row production with count one and positive degree gives success; sorting one descriptor needs no comparator result. |
| `Descriptor.buildRoots_spec` | Every successful public output arises from its actual preparation and full table, with literal extraction agreeing in both degree branches. |
| `Descriptor.buildRoots_raw` | All returned descriptors retain the requested subject and full indices, including singleton lists. |
| `Descriptor.buildRoots_constant` | A successful constant-head result is empty by the positive-degree shape requirement on every possible descriptor; this alone does not claim all constant inputs prepare successfully. |
| `Descriptor.buildRoots_perm` | Successful public output preserves every full word of the actual produced table, including the constant/empty case. |
| `Descriptor.buildRoots_sorted` | Successful output is strictly pairwise ordered by the actual comparator; companion root-order interpretation remains explicit. |

The module introduces no structures or instances. `Thom.Comparable` is an
abbreviation for strict comparison in either direction, used only as the
premise of `Thom.sort_success` and the private merge law; it adds no data. Its two previously undocumented
full-row correspondence theorems now have docstrings. The new length and count-one
laws characterize arbitrary successful row extraction, rather than relying on
successful sample output. Root multiplicities for nonsquarefree polynomials are
outside this shared squarefree-domain interface and remain in the real-closure
layer. Semantic completeness of an arbitrary accepted full root table is supplied
by `Descriptor.rootsFrom_coverage`; `rootsFrom_ordered` interprets successful
finite sorting, including partial row extraction.

## Finite comparison laws

The first seven names below live in `Hex.SignDet.Thom`; the descriptor laws
live in `Hex.SignDet`. These statements prove finite comparison behavior,
without interpreting any vector as a polynomial root.

| Declaration | Assessment |
| --- | --- |
| `compareFrom_cons_lt` | Strict comparison either comes from a strictly ordered tail or from equal tails whose next sign is 1 or -1 and orients the current entries. Zero or absent next signs do not furnish the second branch. |
| `compareFrom_drop` | A strict result on equally long suffixes determines the full result; equality is excluded explicitly because earlier entries can change it. |
| `compareFrom_at_lt` | Equal suffixes after a valid last differing coordinate and a correctly oriented nonzero next sign imply the actual strict result. Equal lengths ensure both indexed lookups exist. |
| `compareFrom_trans` | Proves strict transitivity of the executed recursive comparator, including arbitrary integer entries. It uses accepted strict premises rather than assuming every pair is comparable. |
| `compareFrom_swap` | Swapping words swaps the entire optional result, preserving failure and equality as well as strict order. |
| `compareSigns_trans` | Retains both shape/ternary checks when composing strict comparisons, then applies finite recursive transitivity. |
| `compareSigns_swap` | Symmetric shape guards and recursive reversal establish exact optional-result reversal. |
| `Descriptor.fullOrder_trans` | Composes literal head and canonical full-slot bindings through `fullOrder_iff` with strict sign-word transitivity, without unfolding the checker. It requires no equal endpoints or interpreted-field axioms. |
| `Descriptor.fullOrder_swap` | Reverses both the literal binding guards and the finite word result, including rejected pairs. |
| `Descriptor.fullOrder_reverse` | Converts a successful greater-than comparison into the reverse less-than result via the full swap law. |

The merge's strict sortedness proof uses `fullOrder_trans` and
`fullOrder_reverse` directly. These comparator laws do not assert mathematical
root order or replace the companion's lawful ordered real-closed interpretation.
All ten declarations already have useful docstrings; recursive laws remain
explicit rather than being installed as uncontrolled global simplifications.

The existing literal `fullReplay` is used directly by
`RootSemantics.literal_extraction` and `literal_roots`. Public extraction
and single-descriptor sorting equations establish successful finite extraction; the
supplied-replay exports then establish real coverage, no duplicate values
and strict order. Neither example evaluates a prepared-domain or root producer.
Both consumer proofs and all five new public lemmas have ordinary-kernel
axiom guards in the existing diagnostics/conformance targets.

Adoption by the frozen RCF reader and its manual/report availability text
remains with [#10358](https://github.com/kim-em/hex-dev/issues/10358). Its
`RootTable.Result` supplies the accepted replay and complete-table extraction
premises required here; this assessment adds no second adapter implementation.
