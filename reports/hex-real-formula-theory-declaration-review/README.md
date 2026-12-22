# Real formula theory declaration review

The review covers `HexRealFormulaTheory` at source commit `69ec252c74`.

The [compiled inventory](declaration-use.json) comes from
[audit.lean.txt](audit.lean.txt), compiled by Lake as the module
`RFTUsageAudit` in a temporary library. The producer imports
`HexRealFormulaTheory`, its conformance modules, its proof probes and the
downstream libraries `HexRealCoefficients`, `HexVirtualSubstTheory`,
`HexCoveringsTheory`, `HexCADTheory` and `HexRealTactic`. It selects the
constants owned by the `HexRealFormulaTheory` root, excluding the imported
conformance and probe modules as inventory entries. It records incoming
references from named constants across the imported environment, including
test and generated declarations, and collects the transitive kernel axioms
of each inventoried constant.

| Library | Constants | Handwritten | Handwritten with zero named users |
| --- | ---: | ---: | ---: |
| `HexRealFormulaTheory` | 1,685 | 269 | 33 |

The [zero-reference dispositions](zero-references.md) give the evidence for
each of the 33. None is removed. Twenty-two are supported by uses the
inventory cannot see or by an exported contract: quotations in the reifier's
proof terms, SPEC-named correctness theorems, anonymous conformance examples,
a result field read by elaboration-time checks, a compiler implementation,
derived instances and a simp lemma. The remaining eleven are characterising
lemmas for the public semantics with no internal users, retained as public
API.

The counts depend on the import closure and the producer's
generated-declaration filter. Anonymous examples, elaborator registration,
reductions and compiler substitution can leave no named reference, and a
named reference can come from a test or generated declaration.

The axiom union of the inventory is `propext`, `Classical.choice` and
`Quot.sound`.
