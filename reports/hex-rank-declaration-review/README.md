# Rank declaration review

The [computational assessment](computational.md) covers fraction-free elimination, rank certificates and witness replay. The Theory assessment covers the Mathlib rank correspondence, profile laws, scalar extension and rank tactics.
See the [Theory assessment](theory-acceptance.md) and [Phase 6 findings](findings.md).

The review covers source commit `b04021903`. The module hashes in
[manifest.json](manifest.json) identify the reviewed sources.

The [compiled inventory](declaration-use.json) comes from `UsageAudit.lean`,
compiled by Lake as `HexRankTheory.UsageAudit`. The producer imports both
library pairs, their test modules and selected downstream libraries. It
selects constants owned by the four library roots, excluding the imported
test modules as inventory entries. It records incoming references from
named constants across the imported environment, including test and generated
declarations, and collects the transitive kernel axioms of each inventoried
constant.

The shared capture contains 2,129 constants, of which 754 are classified
as handwritten and 116 handwritten declarations have zero named users.
The counts for this pair are below.

| Library | Constants | Handwritten | Handwritten with zero named users |
| --- | ---: | ---: | ---: |
| `HexRank` | 708 | 166 | 22 |
| `HexRankTheory` | 783 | 241 | 23 |
| Total | 1,491 | 407 | 45 |

The [zero-reference dispositions](zero-references.md) include evidence
from source uses and exported contracts. The counts depend on the import
closure and the producer's generated-declaration filter. Private helpers
classified as internal are reviewed in the module tables. Anonymous examples,
elaborator registration, reductions and compiler substitution can leave no
named reference, and a named reference can come from a test or generated
declaration.

The axiom union for both the reviewed pair and the shared capture is
`propext`, `Classical.choice` and `Quot.sound`.
