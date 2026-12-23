# CAD declaration review

The review covers `HexCAD` at source commit `c2f9d31d06`.

The [compiled inventory](declaration-use.json) comes from
[audit.lean.txt](audit.lean.txt), compiled by Lake as a module of a
temporary library. The producer imports `HexCAD` with its corpus and
conformance modules, the Mathlib companion `HexCADTheory` with its
conformance, replay and proof-probe modules, and the downstream libraries
`HexRealTactic` (with its test modules) and `HexRealCoefficients`. It selects
the constants owned by the `HexCAD` root, excluding the imported corpus and
conformance modules as inventory entries. A private declaration is classified
by its user-facing name, so a handwritten private helper is inventoried like a
public one, and each row records whether it is private. It records incoming
references from named constants across the imported environment, including
test and generated declarations, and collects the transitive kernel axioms of
each inventoried constant.

The bench driver `HexCAD.Bench` and the fixture emitter `HexCAD.EmitFixtures`
are roots of executables, not of a library, so the producer does not import
them; their uses are cited from source in the dispositions.

| Library | Constants | Handwritten | Handwritten with zero named users |
| --- | ---: | ---: | ---: |
| `HexCAD` | 913 | 239 (9 private) | 25 (4 private) |

The [zero-reference dispositions](zero-references.md) give the evidence for
each of the 25. None is removed: each is a SPEC-named entry point, a field or
derived instance of an exported structure, a definition the bench driver
calls, or a proof-only lemma whose use leaves no constant reference. Phase 6
removed the unused `nonzeroSign`, `Problem.holds`, `Problem.fixed?`,
`generatorOf`, `linkOf`, `generatorOfM_id` and `linkOfM_id` before this
inventory was taken.

The counts depend on the import closure and the producer's
generated-declaration filter. Anonymous examples and `#guard`s, executables
outside the import closure, definitional rewriting by `simp` and structural
recursion can leave no named reference, and a named reference can come from a
test or generated declaration.

The axiom union of the inventory is `propext`, `Classical.choice` and
`Quot.sound`.
