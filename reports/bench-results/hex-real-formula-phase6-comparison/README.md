# HexRealFormula Phase 6 regression check: paired AB/BA

A is `b882deea08`, the Phase 5 head. B is `907610dbf9`, the first Phase 6 commit as measured; it was later rebased onto main unchanged as `5af216e731`. HexRealFormula is not released, so the baseline is the most recent committed one, [`compiled-dfcb4880a0.jsonl`](../../data/hex-real-formula/compiled-dfcb4880a0.jsonl). Between `dfcb4880a0` and `b882deea08`, `lean-toolchain` is unchanged and `lake-manifest.json` differs only in the NautyFFI pin, which HexRealFormula does not depend on (`git diff --quiet dfcb4880a0 b882deea08 -- lean-toolchain lake-manifest.json` exits 1 on that one hunk). In the Lean sources of HexRealFormula, HexMvPoly and the bench driver, the only change is one comment in `bench/HexRealFormula/Bench.lean` (the SPEC also changed). The new module `HexBasic/Float.lean` is not imported by any of them. A therefore runs the baseline's compiled code with current main's packages.

The Phase 6 commits after `907610dbf9` add theorems and docstrings, and delete the unused `IndexMap.push` and the unused derived equality on `Prenex.View`. None of these is reached by a benchmark registration.

[`abba.py.txt`](abba.py.txt) leased one CPU (CPU 122, recorded in [`abba.context.json`](abba.context.json) with the start time, load and commit of each arm). It ran `hexrealformula_bench run` over all 34 registrations in each arm, in the order AB, BA, AB, BA. Every export and log is kept. [`summary.py.txt`](summary.py.txt) (`python3 summary.py.txt DIR BASELINE`) produces [the table](table.md):

| Registration | Params | B/A at largest param, per block | Median B/A, all params and blocks | Largest spread | Hashes agree | B / baseline at largest param (unpaired) |
|---|---|---|---|---:|---|---:|
| `biconditional` | 64–2048 | 1.001 0.999 0.989 0.936 | 0.991 | 0.15 | yes | 0.943 |
| `dag` | 64–2048 | 0.997 0.987 1.005 0.937 | 0.996 | 0.58 | yes | 0.956 |
| `decode` | 64–2048 | 0.988 1.001 1.006 0.857 | 0.990 | 0.16 | yes | 0.890 |
| `decodeTerms` | 256–8192 | 0.984 1.003 1.006 0.970 | 0.999 | 0.18 | yes | 0.836 |
| `degree` | 64–2048 | 1.006 1.003 0.987 0.973 | 0.997 | 0.09 | yes | 0.971 |
| `drop` | 64–2048 | 1.006 1.001 1.014 0.821 | 1.002 | 0.13 | yes | 0.992 |
| `encode` | 64–2048 | 1.008 0.995 1.009 0.944 | 1.002 | 0.17 | yes | 0.918 |
| `equality` | 64–2048 | 0.999 1.006 0.997 0.876 | 0.997 | 0.45 | yes | 0.969 |
| `evalArity` | 64–2048 | 1.608 0.999 1.378 0.440 | 1.141 | 1.74 | yes | 1.183 |
| `evalBits` | 65536–2097152 | 0.979 1.000 0.964 0.936 | 0.979 | 0.18 | yes | 0.956 |
| `evalExponent` | 256–281474976710656 | 1.019 1.156 1.072 1.001 | 0.985 | 0.67 | yes | 0.916 |
| `evalTerms` | 32–1024 | 1.831 1.429 0.814 0.813 | 0.997 | 1.37 | yes | 0.746 |
| `evaluate` | 64–2048 | 0.942 0.996 1.007 0.858 | 0.962 | 0.16 | yes | 0.815 |
| `evaluateKernel` | 64–2048 | 0.965 1.002 1.022 0.844 | 0.973 | 0.16 | yes | 0.989 |
| `implication` | 64–2048 | 0.926 1.016 1.013 0.973 | 0.987 | 0.12 | yes | 0.863 |
| `lift` | 64–2048 | 0.954 0.996 0.982 0.885 | 0.954 | 0.47 | yes | 0.904 |
| `move` | 64–2048 | 0.992 1.000 0.992 0.987 | 0.995 | 0.18 | yes | 0.913 |
| `nnf` | 64–2048 | 0.998 1.001 1.003 0.900 | 0.997 | 0.16 | yes | 0.936 |
| `nodes` | 64–2048 | 1.011 0.975 1.160 0.927 | 1.004 | 0.26 | yes | 1.028 |
| `ofView` | 64–2048 | 0.964 0.994 0.924 0.964 | 0.965 | 0.19 | yes | 0.979 |
| `polys` | 64–2048 | 0.975 1.020 1.064 0.902 | 0.985 | 0.12 | yes | 0.986 |
| `prefixDecode` | 64–2048 | 0.942 1.005 0.999 0.938 | 0.992 | 0.24 | yes | 0.917 |
| `prefixEncode` | 64–2048 | 1.005 0.981 1.016 1.022 | 1.002 | 0.07 | yes | 0.978 |
| `prefixEquality` | 64–2048 | 1.003 0.999 0.998 0.976 | 0.998 | 0.08 | yes | 0.987 |
| `prefixNodes` | 64–2048 | 1.176 0.884 1.301 0.814 | 0.983 | 0.86 | yes | 1.036 |
| `prefixRename` | 64–2048 | 1.001 0.995 0.999 0.955 | 0.994 | 0.12 | yes | 0.956 |
| `rename` | 64–2048 | 0.990 1.003 1.004 0.812 | 0.996 | 0.19 | yes | 0.933 |
| `renameArity` | 64–2048 | 0.939 0.990 1.007 0.846 | 0.984 | 0.23 | yes | 0.836 |
| `renameTerms` | 32–1024 | 0.950 0.995 1.001 0.960 | 0.984 | 0.12 | yes | 0.984 |
| `support` | 64–2048 | 1.007 1.001 0.993 1.011 | 1.000 | 0.08 | yes | 0.987 |
| `supportArity` | 64–2048 | nan 0.988 1.000 0.892 | 0.989 | 0.14 | yes | 0.998 |
| `swap` | 64–2048 | 1.006 0.997 0.998 0.935 | 0.998 | 0.12 | yes | 0.940 |
| `validate` | 64–2048 | 0.972 1.001 1.010 0.811 | 0.987 | 0.24 | yes | 0.990 |
| `view` | 64–2048 | 0.945 1.002 1.014 0.915 | 0.975 | 0.17 | yes | 0.945 |

The ratio is B's median per-call time over A's. "Largest spread" is the largest per-rung relative spread in either arm. The last column is unpaired: the median of B's four blocks at the largest parameter, over the committed baseline's median.

- Every result hash agrees between the arms.
- Every registration's median B/A over all parameters and blocks is at most 1.004, except `evalArity`.
- `evalArity` has median 1.141, with per-block ratios 1.608, 0.999, 1.378 and 0.440 at 2048, and spread 1.74. It is inconclusive and was not rerun: the ratio swings in both directions by less than its own spread, and the arms run identical evaluation code. This is consistent with the layout-sensitive variation recorded for `evalTerms` ([performance report, Concerns](../../hex-real-formula-performance.md#L266)); the records do not establish a shared cause.
- `supportArity` has no block-1 pairing: in arm 1A its spawn floor was 609.9 ms, against 30–114 ms elsewhere, so all its rows fell below the 10× filter and it has no trial summaries. It pairs in blocks 2–4 (median 0.989), so it was not rerun.
- Block 4 ran B first; its ratios fall below 1 on most registrations (0.81–1.02). The load at the start of the final arm was the highest of the campaign apart from arm 1A.
