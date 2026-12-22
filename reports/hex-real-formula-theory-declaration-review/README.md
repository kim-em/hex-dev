# Real formula theory declaration review

The review covers `HexRealFormulaTheory` at source commit `f4a81818c0`.

The [compiled inventory](declaration-use.json) comes from
[audit.lean.txt](audit.lean.txt), compiled by Lake as the module
`RFTUsageAudit` in a temporary library. The producer imports
`HexRealFormulaTheory`, its conformance modules, its proof probes and the
downstream libraries `HexRealCoefficients`, `HexVirtualSubstTheory`,
`HexCoveringsTheory`, `HexCADTheory` and `HexRealTactic`. It selects the
constants owned by the `HexRealFormulaTheory` root, excluding the imported
conformance and probe modules as inventory entries. A private declaration is
classified by its user-facing name, so a handwritten private helper is
inventoried like a public one, and each row records whether it is private. It records incoming
references from named constants across the imported environment, including
test and generated declarations, and collects the transitive kernel axioms
of each inventoried constant.

| Library | Constants | Handwritten | Handwritten with zero named users |
| --- | ---: | ---: | ---: |
| `HexRealFormulaTheory` | 1,675 | 360 (96 private) | 36 (1 private) |

The [zero-reference dispositions](zero-references.md) give the evidence for
each of the 36. None is removed. Twenty-five are supported by uses the
inventory cannot see or by an exported contract: quotations in the reifier's
proof terms, SPEC-named correctness theorems, anonymous conformance examples,
a result field read by elaboration-time checks, compiler implementations
and a simp lemma. The remaining eleven are characterising
lemmas for the public semantics with no internal users, retained as public
API.

The counts depend on the import closure and the producer's
generated-declaration filter. Anonymous examples, elaborator registration,
reductions and compiler substitution can leave no named reference, and a
named reference can come from a test or generated declaration.

The axiom union of the inventory is `propext`, `Classical.choice` and
`Quot.sound`.
