# CAD theory declaration review

The review covers `HexCADTheory` at source commit `814b6ba3e8`.

The [compiled inventory](declaration-use.json) comes from
[audit.lean.txt](audit.lean.txt), compiled by Lake as the module
`CADTUsageAudit` in a temporary library. The producer imports
`HexCADTheory`, its conformance, replay and proof-probe modules, and the
downstream libraries `HexRealTactic` (with its test modules) and
`HexRealCoefficients`. It selects the constants owned by the `HexCADTheory`
root, excluding the imported conformance, replay and probe modules as
inventory entries. A private declaration is classified by its user-facing
name, so a handwritten private helper is inventoried like a public one, and
each row records whether it is private. It records incoming references from
named constants across the imported environment, including test and
generated declarations, and collects the transitive kernel axioms of each
inventoried constant.

| Library | Constants | Handwritten | Handwritten with zero named users |
| --- | ---: | ---: | ---: |
| `HexCADTheory` | 545 | 164 (35 private) | 6 (1 private) |

The [zero-reference dispositions](zero-references.md) give the evidence for
each of the 6. None is removed. All six are supported by uses the inventory
cannot see or by an exported contract: a SPEC-named theorem applied by
quotation in conformance, a lemma quoted into the tactic's proof term,
tactic syntax and its elaborator, a compiler implementation and a local
notation.

The counts depend on the import closure and the producer's
generated-declaration filter. Anonymous examples, elaborator registration,
reductions and compiler substitution can leave no named reference, and a
named reference can come from a test or generated declaration.

The axiom union of the inventory is `propext`, `Classical.choice` and
`Quot.sound`.
