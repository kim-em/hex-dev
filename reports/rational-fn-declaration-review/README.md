# RationalFn declaration review

Phase-6 "no dead or unreferenced declarations" evidence for `HexRationalFn`
(ten computational modules, Mathlib-free) and `HexRationalFnTheory` (the
`Correspondence` and `Eval` companion modules). `HexRationalFnTheory/Tests.lean`
is a test module and is used only as evidence of anonymous examples.
Everything here refers to the commit that introduces this version of the
inventory, the one whose `declaration-use.json` has the `output_sha256` in
[manifest.json](manifest.json); check the production module hashes in the
manifest after checking it out. Reference counts are those of its import
closure.

- [computational.md](computational.md): individual assessment of all 235
  handwritten computational declarations (generality, hypotheses, whether they
  characterize the executed operation).
- [companion.md](companion.md): the same for all 63 handwritten companion
  declarations; [theory-acceptance.md](theory-acceptance.md) summarizes the
  companion's acceptance.
- [zero-references.md](zero-references.md) and
  [zero-reference-dispositions.json](zero-reference-dispositions.json): the 56
  retained handwritten declarations with no named user, each with a
  disposition, reason and file/line link, and the 11 declarations removed by
  this review with their replacements.

## Inventory

[declaration-use.json](declaration-use.json) records, for each of the 673
compiled constants attributed to the twelve production modules (including
generated structure declarations, equation lemmas and proofs), its kind,
declaration line, instance flag, named users and axioms. It was produced by
the retained [producer](audit.lean.txt), which imports the reverse-dependency
closure of the two libraries in `libraries.yml` rather than all of
`HexManual`:

- `HexRationalFn`, `HexRationalFnTheory`, `HexRationalFnTheory.Tests` (imported
  explicitly; it is in the `HexRationalFnTests` library, not the umbrella),
  `HexManual.Chapters.HexRationalFn`;
- `HexOrderedFn`, `HexOrderedFnTheory` and the OrderedFn test modules
  (`Tests`, `InfinitesimalTests`, `ExtensionTests`, `LiouvilleTests`);
- `HexRealClosure`, `HexRealClosureTheory`,
  `HexRealClosureTheory.CoefficientEmbeddingTests`, `HexRealCoefficients`.

To reproduce, check out that commit, copy the producer to
`HexRationalFnTheory/UsageAudit.lean`
(inside the `HexRationalFnTheory` library root) and run
`lake build HexRationalFnTheory.UsageAudit` from the repository root; it writes
`reports/rational-fn-declaration-review/declaration-use.json`. Remove the
temporary module afterwards. The output and producer hashes are in the
manifest.

Handwritten declarations were identified by matching each source declaration
to its compiled constant; every non-generated compiled constant was matched.

| Module | Handwritten | Zero named users |
| --- | ---: | ---: |
| `HexRationalFn/Basic` | 26 | 5 |
| `HexRationalFn/Normalize` | 27 | 5 |
| `HexRationalFn/Arithmetic` | 39 | 3 |
| `HexRationalFn/Field` | 41 | 0 |
| `HexRationalFn/Map` | 16 | 2 |
| `HexRationalFn/Eval` | 18 | 3 |
| `HexRationalFn/Cert` | 9 | 3 |
| `HexRationalFn/Derivative` | 13 | 3 |
| `HexRationalFn/Split` | 13 | 1 |
| `HexRationalFn/Rat` | 33 | 8 |
| `HexRationalFnTheory/Correspondence` | 58 | 20 |
| `HexRationalFnTheory/Eval` | 5 | 3 |
| **Total** | **298** | **56** |

Named proof-body references count non-rfl simp/ext/instance uses. Anonymous
examples, `#guard`s, `@[csimp]` replacements, rfl/dsimp reductions and
unfolded elaboration instances leave no named reference; the `bench/` and
`conformance/` trees are not imported. A nonzero count may come from a test.
Neither count alone decides production use.

## Results

**Axioms.** The union over all 673 constants is exactly `propext`,
`Classical.choice`, `Quot.sound`. No constant depends on `sorryAx` or another
axiom.

**Removed.** Eleven declarations were deleted, and their former call sites now
use the replacements listed in [zero-references.md](zero-references.md#removed):

- computational: `inv_ne_zero`, `exact_remainder`, `eval_ne_zero_of_dvd`,
  `remainder_bound`;
- companion: `monic_den`, `coeff_zero_iff` (now Mathlib's `map_eq_zero`,
  including three uses in `HexOrderedFnTheory/Infinitesimal.lean`),
  `coeffMap_injective`, `coeffMap_add`, `coeffMap_mul`, `coeffMap_C`,
  `coeffMap_X`.

`HexRationalFnTheory.Tests` moved out of the `HexRationalFnTheory` umbrella
into the `HexRationalFnTests` library, together with `LintTests`.

**Retained zero-reference declarations.** The remaining 56 are SPEC-named or
SPEC-required characterizations, `*With_eq` plan-independence laws, `*By_eq`
common-factor independence laws, `@[csimp]`
replacements, the `LawfulBEq` instance and two `RationalFn Rat` instances
(`instAddRat`, `instCommRingRat`), an rfl characterization, existing
anonymous examples, or public characterizing API. All four private helpers have named users.
