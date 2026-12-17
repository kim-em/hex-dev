# HexReflect Phase 6: paired cost check

Adjacent `AB BA AB BA` blocks on one leased CPU of the shared build host
(`ab_key.sh.txt`), each arm running all six `hexreflect_bench`
registrations with lean-bench's default schedule. Arm A is `main` at
`d67fba118`, whose `HexReflect`, `HexMvPoly`, `HexBasic` and bench Lean sources
are those of `58a3c6a4c`, the Phase 5 baseline; the toolchain is Lean 4.37.0
in both arms. Arm B is the Phase 6 branch: its binary was built from a
checkout whose `HexReflect.lean`, `HexReflect/*.lean` and
`bench/HexReflect/Bench.lean` are byte-identical to those of `e069ce672`. Both
arms ran from that checkout, whose `HEAD` was the earlier `b82a34c` with those
sources uncommitted, so every log records `b82a34c-dirty`. B changes
docstrings, instance names and dead declarations only; it also removes the
unused `PolyOps.scalar` field from the structure that normalization threads
through.

Per-rung B/A ratio of the medians, per block:

| Registration | Rung | B/A, blocks 1–4 | Median |
| --- | ---: | --- | ---: |
| `runConvert` | 4 | 1.017 1.028 1.057 1.009 | 1.022 |
| `runConvert` | 6 | 0.991 1.025 0.989 1.019 | 1.005 |
| `runConvert` | 8 | 1.010 1.016 0.993 1.011 | 1.010 |
| `runConvert` | 10 | 1.003 0.996 0.998 0.999 | 0.998 |
| `runConvert` | 12 | 1.007 0.995 1.005 0.997 | 1.001 |
| `runConvertChar3` | 4 | 1.006 1.021 0.999 1.060 | 1.014 |
| `runConvertChar3` | 6 | 0.988 0.996 0.993 1.011 | 0.994 |
| `runConvertChar3` | 8 | 1.002 1.000 0.996 0.997 | 0.998 |
| `runConvertChar3` | 10 | 0.995 1.013 1.005 1.011 | 1.008 |
| `runConvertChar3` | 12 | 1.011 0.999 0.996 1.004 | 1.001 |
| `runDedupConditions` | 64 | 1.001 1.011 1.021 1.023 | 1.016 |
| `runDedupConditions` | 256 | 0.995 0.993 0.955 1.143 | 0.994 |
| `runDedupConditions` | 1024 | 1.000 1.002 0.995 0.994 | 0.997 |
| `runDedupConditions` | 4096 | 0.988 1.005 0.999 1.013 | 1.002 |
| `runDedupConditions` | 16384 | 1.003 1.007 1.012 1.013 | 1.009 |
| `runDedupConditions` | 65536 | 1.008 1.001 1.037 0.998 | 1.004 |
| `runQuoteAtoms` | 16 | 0.983 0.995 1.017 1.002 | 0.998 |
| `runQuoteAtoms` | 64 | 0.987 1.012 1.003 0.991 | 0.997 |
| `runQuoteAtoms` | 256 | 1.026 0.989 1.018 1.028 | 1.022 |
| `runQuoteAtoms` | 1024 | 1.034 0.995 1.048 0.999 | 1.017 |
| `runQuoteAtoms` | 4096 | 1.017 0.989 1.009 0.989 | 0.999 |
| `runQuoteTerms` | 16 | 0.963 0.965 0.929 0.996 | 0.964 |
| `runQuoteTerms` | 64 | 1.035 1.041 0.976 0.998 | 1.017 |
| `runQuoteTerms` | 256 | 1.000 1.027 0.945 0.986 | 0.993 |
| `runQuoteTerms` | 1024 | 0.991 1.023 1.033 1.006 | 1.015 |
| `runQuoteTerms` | 4096 | 1.018 0.984 0.982 0.998 | 0.991 |
| `runSession` | 64 | 1.011 1.007 1.020 1.001 | 1.009 |
| `runSession` | 128 | 1.010 1.024 1.004 1.015 | 1.012 |
| `runSession` | 256 | 1.005 0.996 1.003 1.012 | 1.004 |
| `runSession` | 512 | 1.027 0.996 0.995 1.009 | 1.003 |
| `runSession` | 1024 | 1.010 1.009 1.008 1.000 | 1.008 |
| `runSession` | 2048 | 1.003 0.998 1.001 1.027 | 1.002 |
| `runSession` | 4096 | 1.005 0.999 1.032 1.005 | 1.005 |

Every median is within 1.000 ± 0.025 except `runQuoteTerms` at rung 16
(0.964, the smallest rung, where one block reads 0.929). `runConvertChar3` is
inconclusive in both arms, as in the committed baseline
`hex-reflect-64587c154`. There is no regression.
