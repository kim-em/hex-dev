# Real algebraic declaration review

The [computational assessment](computational.md) covers the Mathlib-free real algebraic carrier, order, rounding, polynomial roots and square roots. The Theory assessment covers their interpretation, the ordered field and the root correctness theorems.
See the [Theory assessment](theory-acceptance.md) and [Phase 6 findings](findings.md).

The review covers source commit `d93071d21`. The module hashes in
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
| `HexRealAlgebraic` | 286 | 161 | 11 |
| `HexRealAlgebraicTheory` | 352 | 186 | 60 |
| Total | 638 | 347 | 71 |

The [zero-reference dispositions](zero-references.md) include evidence
from source uses and exported contracts. The counts depend on the import
closure and the producer's generated-declaration filter. Private helpers
classified as internal are reviewed in the module tables. Anonymous examples,
elaborator registration, reductions and compiler substitution can leave no
named reference, and a named reference can come from a test or generated
declaration.

The axiom union for both the reviewed pair and the shared capture is
`propext`, `Classical.choice` and `Quot.sound`.
