# MetiTarski degree ladder capture

This archive retains all command logs, functional and measured-input packets,
independent oracle outputs, raw timings, host metadata and seven measured
source snapshots. The two executables are omitted; their SHA-256 identities
remain in the original manifest and archive index. `analysis.json` and the
tables are recomputed from every retained raw point.

<!-- metitarski-results -->
## Retained results

Measured source: `04641923f47d72ba3bf5ce1c18ffa15e52726f97`.

Completed samples: 24 of 24 attempts.

| Degree | Completed trials | Median ms | Range ms | Median ms / n³ | Head bytes | Descriptor bytes |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 6 | 63.778 | 63.172–64.542 | 2.362 | 59 | 980 |
| 5 | 6 | 64.428 | 64.049–64.623 | 0.515 | 65 | 1034 |
| 7 | 6 | 64.494 | 63.841–64.952 | 0.188 | 71 | 1088 |
| 9 | 6 | 65.254 | 65.216–65.791 | 0.090 | 77 | 1142 |

Harness verdict: `inconclusive`; slope: `-2.981325`; leading points dropped: `0`.

The ranges and medians use every completed trial. The raw export retains each
batch duration, repeat count, signal-floor flag and failure status; the derived
analysis retains them by degree. The harness verdict is reported separately
from these descriptive observations. This finite ladder does not establish
asymptotic complexity or acceptance of the other Phase 4 families.
<!-- /metitarski-results -->
