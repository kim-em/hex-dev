# MetiTarski degree ladder capture

This archive retains all command logs, functional and measured-input packets,
independent oracle outputs, raw timings, host metadata and seven measured
source snapshots. The two executables are omitted; their SHA-256 identities
remain in the original manifest and archive index. `analysis.json` and the
tables are recomputed from every retained raw point.

<!-- metitarski-results -->
## Retained results

Measured source: `10893cb49ffc451e7a24bfafdcd8eb82202132dd`.

Completed samples: 24 of 24 attempts.

| Degree | Completed trials | Median ms | Range ms | Median ms / n³ | Head bytes | Descriptor bytes |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 6 | 138.248 | 137.441–139.623 | 5.120 | 59 | 21688 |
| 5 | 6 | 273.828 | 271.173–289.029 | 2.191 | 65 | 60790 |
| 7 | 6 | 501.106 | 494.845–504.609 | 1.461 | 71 | 121854 |
| 9 | 6 | 830.343 | 823.108–844.323 | 1.139 | 77 | 204318 |

Harness verdict: `inconclusive`; slope: `-1.377891`; leading points dropped: `0`.

The ranges and medians use every completed trial. The raw export retains each
batch duration, repeat count, signal-floor flag and failure status; the derived
analysis retains them by degree. The harness verdict is reported separately
from these descriptive observations. This finite ladder does not establish
asymptotic complexity or acceptance of the other Phase 4 families.
<!-- /metitarski-results -->
