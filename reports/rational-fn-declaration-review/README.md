# RationalFn declaration review

Phase-6 "no dead or unreferenced declarations" evidence for `HexRationalFn`
(nine computational modules, Mathlib-free) and `HexRationalFnTheory` (the
`Correspondence` and `Eval` companion modules). `HexRationalFnTheory/Tests.lean`
is a test module and is used only as evidence of anonymous examples.
Everything here refers to source commit
`9486e4a75740443e09712facf02d2ecbaa1d1049`; module hashes are in
[manifest.json](manifest.json).

- [computational.md](computational.md): individual assessment of all 206
  handwritten computational declarations (generality, hypotheses, whether they
  characterize the executed operation).
- [companion.md](companion.md): the same for all 70 handwritten companion
  declarations; [theory-acceptance.md](theory-acceptance.md) summarizes the
  companion's acceptance.
- [zero-references.md](zero-references.md) and
  [zero-reference-dispositions.json](zero-reference-dispositions.json): the 53
  handwritten declarations with no named user, each with a disposition and a
  file/line link.

## Inventory

[declaration-use.json](declaration-use.json) records, for each of the 583
compiled constants attributed to the eleven production modules (including
generated structure declarations, equation lemmas and proofs), its kind,
declaration line, instance flag, named users and axioms. It was produced by
the retained [producer](audit.lean.txt), which imports the reverse-dependency
closure of the two libraries in `libraries.yml` rather than all of
`HexManual`:

- `HexRationalFn`, `HexRationalFnTheory`, `HexRationalFnTheory.Tests`,
  `HexManual.Chapters.HexRationalFn`;
- `HexOrderedFn`, `HexOrderedFnTheory` and the OrderedFn test modules
  (`Tests`, `InfinitesimalTests`, `ExtensionTests`, `LiouvilleTests`);
- `HexRealClosure`, `HexRealClosureTheory`,
  `HexRealClosureTheory.CoefficientEmbeddingTests`, `HexRealCoefficients`.

To reproduce, copy the producer to `HexRationalFnTheory/UsageAudit.lean`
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
| `HexRationalFn/Normalize` | 29 | 6 |
| `HexRationalFn/Arithmetic` | 39 | 3 |
| `HexRationalFn/Field` | 41 | 0 |
| `HexRationalFn/Map` | 16 | 2 |
| `HexRationalFn/Eval` | 19 | 3 |
| `HexRationalFn/Cert` | 9 | 3 |
| `HexRationalFn/Derivative` | 13 | 3 |
| `HexRationalFn/Split` | 14 | 1 |
| `HexRationalFnTheory/Correspondence` | 65 | 24 |
| `HexRationalFnTheory/Eval` | 5 | 3 |
| **Total** | **276** | **53** |

Named proof-body references count non-rfl simp/ext/instance uses. Anonymous
examples, `#guard`s, `@[csimp]` replacements, rfl/dsimp reductions and
unfolded elaboration instances leave no named reference; the `bench/` and
`conformance/` trees are not imported. A nonzero count may come from a test.
Neither count alone decides production use.

## Results

**Axioms.** The union over all 583 constants is exactly `propext`,
`Classical.choice`, `Quot.sound`. No constant depends on `sorryAx` or another
axiom.

**Dead declarations.** None. All 53 zero-reference declarations are retained:
SPEC-named or SPEC-required characterizations, `*With_eq` plan-independence
laws, `@[csimp]` replacements, the `LawfulBEq` instance, an rfl
characterization, existing anonymous examples, or public characterizing API.
All four private helpers have named users.

**Generality and placement observations** (none is dead; each has users):

- `Hex.RationalFn.inv_ne_zero`
  ([Normalize.lean:23](../../HexRationalFn/Normalize.lean#L23)) is a
  coefficient-field fact `a ≠ 0 → a⁻¹ ≠ 0` named as though it concerned
  rational-function inversion.
- `Hex.RationalFn.eval_ne_zero_of_dvd`
  ([Eval.lean:48](../../HexRationalFn/Eval.lean#L48)) is a `DensePoly` fact in
  the `RationalFn` namespace.
- `Hex.RationalFn.remainder_bound`
  ([Split.lean:35](../../HexRationalFn/Split.lean#L35)) restates
  `DensePoly.divModWith_size_lt` with no added content.
- `HexRationalFnTheory.coeff_zero_iff`
  ([Correspondence.lean:397](../../HexRationalFnTheory/Correspondence.lean#L397))
  is Mathlib's `map_eq_zero f`; `HexOrderedFnTheory` uses it by name.
- The `HexRationalFnTheory` umbrella publicly imports
  `HexRationalFnTheory.Tests`.
