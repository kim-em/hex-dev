# MetiTarski degree ladder capture

This archive retains all command logs, functional and measured-input packets,
independent oracle outputs, raw timings, host metadata and seven measured
source snapshots. The two executables are omitted; their SHA-256 identities
remain in the original manifest and archive index. `analysis.json` and the
tables are recomputed from every retained raw point.

<!-- metitarski-results -->
## Retained results

Measured source: `28a7b02c0faf04b5d0472f4a07cd7afebf190ca4`.

Completed samples: 24 of 24 attempts.

| Degree | Completed trials | Median ms | Range ms | Median ms / n | Head bytes | Descriptor bytes |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 6 | 73.007 | 70.754–76.950 | 24.336 | 59 | 980 |
| 5 | 6 | 74.623 | 72.057–79.156 | 14.925 | 65 | 1034 |
| 7 | 6 | 74.626 | 72.574–77.285 | 10.661 | 71 | 1088 |
| 9 | 6 | 75.265 | 74.310–77.908 | 8.363 | 77 | 1142 |

Harness verdict: `inconclusive`; slope: `-0.973986`; leading points dropped: `0`.

The ranges and medians use every completed trial. The raw export retains each
batch duration, repeat count, signal-floor flag and failure status; the derived
analysis retains them by degree. The harness verdict is reported separately
from these descriptive observations. This finite ladder does not establish
asymptotic complexity or acceptance of the other Phase 4 families.
<!-- /metitarski-results -->
