# HexReflectTheory declaration review

The [declaration review](computational.md) covers the six modules of `HexReflectTheory`. See also the [Phase 6 findings](findings.md) and the [zero-reference dispositions](zero-references.md).

The review covers the sources whose hashes are recorded in [manifest.json](manifest.json).

The [compiled inventory](declaration-use.json) comes from
[audit.lean.txt](audit.lean.txt), run with `lake lean` in the reviewed tree. It
imports HexReflect and HexReflectTheory, the conformance modules
`HexReflect.ScopeConformance`, `HexReflect.ResidueConformance` and
`HexReflectTheory.Conformance`, the proof probe
`HexReflectTheory.ProofProbe.ClosedNormNum`, and every library built on
HexReflectTheory: HexDeterminantalIdealTheory, HexGenericRankTheory,
HexKroneckerTheory, HexPolyDetTheory, HexRealFormulaTheory,
HexVirtualSubstTheory, HexCoveringsTheory, HexCADTheory, HexRealCoefficients
and HexRealTactic. It selects the constants of the modules under
`HexReflectTheory`, excluding the conformance module, the proof probe and the
lint module as inventory entries. For each one it records the named constants
anywhere in the imported environment that use it, ignoring its own companions,
and its transitive kernel axioms. Private declarations are classified by their
source names.

| Library | Constants | Handwritten | Handwritten with zero named users |
| --- | ---: | ---: | ---: |
| `HexReflectTheory` | 193 | 55 | 11 |

A theorem applied by name quotation in metaprogram code (`mkAppM ``foo`),
a provider found through its registration attribute, and the manual leave no
named user, so the [zero-reference dispositions](zero-references.md) cite those
uses directly.

The axiom union is `propext`, `Classical.choice` and `Quot.sound`.
