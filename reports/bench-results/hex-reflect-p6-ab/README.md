# HexReflect Phase 6: paired cost check against the Phase 5 baseline

Every comparison is four adjacent `AB BA AB BA` blocks on one leased CPU of the
shared build host, each arm running the six `hexreflect_bench` registrations
with lean-bench's default schedule (`ab_pair.sh.txt`). Each arm runs from its
own checkout with `LD_LIBRARY_PATH` unset, so an arm never loads the other
toolchain's runtime. The arms are:

- `58a3c6a4c`: the Phase 5 baseline, Lean 4.37.0-rc2;
- `d67fba118`: `main` after the toolchain bump to Lean 4.37.0, with the same
  `HexReflect`, `HexMvPoly`, `HexBasic` and bench Lean sources as the baseline;
- `f7a11f520`: the Phase 6 branch, Lean 4.37.0. It changes docstrings, instance
  names and dead declarations, and removes the unused `PolyOps.scalar` field
  from the structure that normalization threads through.

The three comparisons attribute a change: baseline to Phase 6 is the Phase 6
claim, baseline to `d67fba118` is the toolchain bump, and `d67fba118` to Phase 6
is the Phase 6 change alone. The logs label a checkout with untracked
measurement output `-dirty`.

Tables give the per-rung B/A ratio of the medians, per block; ⚑ marks a median
outside 1.00 ± 0.05.

## Baseline `58a3c6a4c` (A) against Phase 6 `f7a11f520` (B)

| Registration | Rung | B/A, blocks 1–4 | Median |
| --- | ---: | --- | ---: |
| `runConvert` | 4 | 1.016 1.044 1.015 1.007 | 1.015 |
| `runConvert` | 6 | 0.969 1.017 0.943 0.986 | 0.977 |
| `runConvert` | 8 | 0.993 1.013 1.000 1.018 | 1.006 |
| `runConvert` | 10 | 1.004 1.008 0.980 1.003 | 1.004 |
| `runConvert` | 12 | 0.996 1.006 1.014 1.018 | 1.010 |
| `runConvertChar3` | 4 | 1.015 0.981 1.057 1.003 | 1.009 |
| `runConvertChar3` | 6 | 0.987 0.974 1.000 0.995 | 0.991 |
| `runConvertChar3` | 8 | 1.001 0.993 0.996 0.995 | 0.995 |
| `runConvertChar3` | 10 | 1.016 1.005 0.977 0.988 | 0.997 |
| `runConvertChar3` | 12 | 1.004 0.987 1.017 0.983 | 0.996 |
| `runDedupConditions` | 64 | 0.990 0.986 0.988 0.944 | 0.987 |
| `runDedupConditions` | 256 | 0.975 1.014 1.005 0.966 | 0.990 |
| `runDedupConditions` | 1024 | 0.980 0.999 1.001 0.984 | 0.991 |
| `runDedupConditions` | 4096 | 1.005 1.007 0.993 0.993 | 0.999 |
| `runDedupConditions` | 16384 | 0.992 1.011 1.037 0.960 | 1.001 |
| `runDedupConditions` | 65536 | 1.264 0.878 0.890 1.411 | 1.077 ⚑ |
| `runQuoteAtoms` | 16 | 0.980 0.971 1.007 1.000 | 0.990 |
| `runQuoteAtoms` | 64 | 0.958 1.000 1.003 0.996 | 0.998 |
| `runQuoteAtoms` | 256 | 1.041 0.989 1.026 0.960 | 1.007 |
| `runQuoteAtoms` | 1024 | 1.007 1.032 1.015 1.029 | 1.022 |
| `runQuoteAtoms` | 4096 | 0.996 0.990 1.003 0.981 | 0.993 |
| `runQuoteTerms` | 16 | 1.025 0.980 1.018 0.969 | 0.999 |
| `runQuoteTerms` | 64 | 1.104 0.993 0.952 1.044 | 1.019 |
| `runQuoteTerms` | 256 | 1.002 0.999 1.000 1.016 | 1.001 |
| `runQuoteTerms` | 1024 | 0.986 0.990 0.997 0.983 | 0.988 |
| `runQuoteTerms` | 4096 | 0.922 1.067 1.955 0.962 | 1.015 |
| `runSession` | 64 | 0.951 1.075 0.962 0.985 | 0.974 |
| `runSession` | 128 | 0.962 0.953 0.966 1.079 | 0.964 |
| `runSession` | 256 | 1.037 0.954 1.019 1.044 | 1.028 |
| `runSession` | 512 | 0.980 0.988 1.004 1.080 | 0.996 |
| `runSession` | 1024 | 0.927 0.955 0.964 1.020 | 0.960 |
| `runSession` | 2048 | 0.960 1.042 0.989 0.966 | 0.978 |
| `runSession` | 4096 | 0.980 0.957 0.974 0.992 | 0.977 |

## Baseline `58a3c6a4c` (A) against `d67fba118` (B): the toolchain bump

| Registration | Rung | B/A, blocks 1–4 | Median |
| --- | ---: | --- | ---: |
| `runConvert` | 4 | 0.917 1.025 0.978 1.004 | 0.991 |
| `runConvert` | 6 | 0.985 1.008 1.011 1.009 | 1.008 |
| `runConvert` | 8 | 1.002 1.014 1.008 1.003 | 1.005 |
| `runConvert` | 10 | 1.020 1.017 1.009 1.011 | 1.014 |
| `runConvert` | 12 | 1.012 1.011 0.997 1.003 | 1.007 |
| `runConvertChar3` | 4 | 0.972 0.978 0.980 1.004 | 0.979 |
| `runConvertChar3` | 6 | 0.996 1.023 1.017 0.989 | 1.007 |
| `runConvertChar3` | 8 | 1.006 1.038 1.007 1.001 | 1.007 |
| `runConvertChar3` | 10 | 0.991 1.011 1.004 0.992 | 0.998 |
| `runConvertChar3` | 12 | 0.991 0.985 1.001 0.989 | 0.990 |
| `runDedupConditions` | 64 | 0.978 0.998 1.042 1.017 | 1.007 |
| `runDedupConditions` | 256 | 0.986 0.996 0.919 0.999 | 0.991 |
| `runDedupConditions` | 1024 | 1.003 1.015 0.997 1.005 | 1.004 |
| `runDedupConditions` | 4096 | 0.989 0.991 1.030 1.003 | 0.997 |
| `runDedupConditions` | 16384 | 0.968 0.989 1.043 1.008 | 0.998 |
| `runDedupConditions` | 65536 | 0.401 0.813 1.355 1.577 | 1.084 ⚑ |
| `runQuoteAtoms` | 16 | 0.953 1.007 1.003 1.022 | 1.005 |
| `runQuoteAtoms` | 64 | 0.941 1.013 0.981 1.012 | 0.997 |
| `runQuoteAtoms` | 256 | 0.983 0.995 0.991 1.019 | 0.993 |
| `runQuoteAtoms` | 1024 | 0.996 0.970 1.059 0.979 | 0.987 |
| `runQuoteAtoms` | 4096 | 0.967 0.984 1.032 0.976 | 0.980 |
| `runQuoteTerms` | 16 | 1.006 0.976 0.983 1.042 | 0.994 |
| `runQuoteTerms` | 64 | 1.033 1.060 1.005 1.017 | 1.025 |
| `runQuoteTerms` | 256 | 1.003 1.037 1.032 0.943 | 1.018 |
| `runQuoteTerms` | 1024 | 0.990 0.996 0.973 1.104 | 0.993 |
| `runQuoteTerms` | 4096 | 0.936 2.109 0.983 0.945 | 0.964 |
| `runSession` | 64 | 0.969 0.995 0.860 0.968 | 0.969 |
| `runSession` | 128 | 1.038 1.006 0.892 0.998 | 1.002 |
| `runSession` | 256 | 0.944 0.963 0.953 1.047 | 0.958 |
| `runSession` | 512 | 0.934 0.997 0.900 1.061 | 0.966 |
| `runSession` | 1024 | 0.919 1.068 0.976 1.043 | 1.010 |
| `runSession` | 2048 | 0.940 1.025 0.994 1.076 | 1.009 |
| `runSession` | 4096 | 0.981 0.993 1.018 1.055 | 1.006 |

## `d67fba118` (A) against Phase 6 `f7a11f520` (B)

| Registration | Rung | B/A, blocks 1–4 | Median |
| --- | ---: | --- | ---: |
| `runConvert` | 4 | 1.017 1.038 1.045 1.006 | 1.027 |
| `runConvert` | 6 | 1.009 1.033 0.988 0.997 | 1.003 |
| `runConvert` | 8 | 1.015 1.004 1.021 1.000 | 1.010 |
| `runConvert` | 10 | 1.003 1.010 0.994 0.998 | 1.000 |
| `runConvert` | 12 | 0.997 1.004 1.013 1.015 | 1.009 |
| `runConvertChar3` | 4 | 1.006 1.005 1.016 0.935 | 1.005 |
| `runConvertChar3` | 6 | 1.005 0.985 1.010 1.017 | 1.007 |
| `runConvertChar3` | 8 | 0.995 1.001 1.012 1.009 | 1.005 |
| `runConvertChar3` | 10 | 0.989 1.000 1.007 0.999 | 0.999 |
| `runConvertChar3` | 12 | 0.970 0.988 1.020 0.990 | 0.989 |
| `runDedupConditions` | 64 | 0.994 1.048 1.009 1.044 | 1.026 |
| `runDedupConditions` | 256 | 1.018 0.991 1.014 1.006 | 1.010 |
| `runDedupConditions` | 1024 | 0.999 0.975 1.005 1.014 | 1.002 |
| `runDedupConditions` | 4096 | 0.998 0.994 0.992 1.048 | 0.996 |
| `runDedupConditions` | 16384 | 1.027 0.996 0.997 1.023 | 1.010 |
| `runDedupConditions` | 65536 | 0.830 0.927 0.575 1.562 | 0.878 ⚑ |
| `runQuoteAtoms` | 16 | 0.982 1.003 0.990 0.997 | 0.994 |
| `runQuoteAtoms` | 64 | 0.979 0.999 0.969 0.959 | 0.974 |
| `runQuoteAtoms` | 256 | 1.004 1.023 0.996 1.007 | 1.006 |
| `runQuoteAtoms` | 1024 | 1.034 0.987 0.900 0.981 | 0.984 |
| `runQuoteAtoms` | 4096 | 1.002 0.976 0.994 0.989 | 0.992 |
| `runQuoteTerms` | 16 | 0.974 0.985 0.986 1.101 | 0.985 |
| `runQuoteTerms` | 64 | 1.003 0.940 1.048 1.027 | 1.015 |
| `runQuoteTerms` | 256 | 1.012 1.029 0.993 1.025 | 1.019 |
| `runQuoteTerms` | 1024 | 1.008 1.006 1.028 0.981 | 1.007 |
| `runQuoteTerms` | 4096 | 1.013 0.938 0.923 1.864 | 0.976 |
| `runSession` | 64 | 0.995 0.979 0.960 0.957 | 0.970 |
| `runSession` | 128 | 0.992 0.931 1.033 0.892 | 0.962 |
| `runSession` | 256 | 0.993 1.028 1.204 0.995 | 1.011 |
| `runSession` | 512 | 1.009 0.984 1.110 0.998 | 1.004 |
| `runSession` | 1024 | 1.021 0.977 0.944 0.995 | 0.986 |
| `runSession` | 2048 | 1.065 0.988 0.940 1.009 | 0.998 |
| `runSession` | 4096 | 0.982 1.013 0.992 0.982 | 0.987 |

## The `runDedupConditions` rerun

At its largest rung, 65 536 conditions, `runDedupConditions` varied by up to
a factor of 3.9 between blocks in all three comparisons, the two arms with
identical sources included, so the result is inconclusive. The one unchanged
rerun of that registration, in the same three comparisons:

Baseline against Phase 6:

| Registration | Rung | B/A, blocks 1–4 | Median |
| --- | ---: | --- | ---: |
| `runDedupConditions` | 64 | 1.009 0.991 0.982 0.968 | 0.987 |
| `runDedupConditions` | 256 | 1.001 1.015 0.995 1.003 | 1.002 |
| `runDedupConditions` | 1024 | 1.002 0.988 0.992 1.002 | 0.997 |
| `runDedupConditions` | 4096 | 0.999 1.028 0.978 1.001 | 1.000 |
| `runDedupConditions` | 16384 | 0.988 1.000 0.992 1.001 | 0.996 |
| `runDedupConditions` | 65536 | 1.003 0.992 1.004 1.003 | 1.003 |

Baseline against `d67fba118`:

| Registration | Rung | B/A, blocks 1–4 | Median |
| --- | ---: | --- | ---: |
| `runDedupConditions` | 64 | 0.984 1.000 0.982 1.002 | 0.992 |
| `runDedupConditions` | 256 | 0.997 0.984 1.004 1.006 | 1.001 |
| `runDedupConditions` | 1024 | 0.990 0.988 0.993 1.010 | 0.992 |
| `runDedupConditions` | 4096 | 1.011 0.985 1.003 0.972 | 0.994 |
| `runDedupConditions` | 16384 | 0.988 0.994 0.990 0.996 | 0.992 |
| `runDedupConditions` | 65536 | 0.989 0.995 0.928 1.001 | 0.992 |

`d67fba118` against Phase 6:

| Registration | Rung | B/A, blocks 1–4 | Median |
| --- | ---: | --- | ---: |
| `runDedupConditions` | 64 | 0.907 1.032 1.022 1.140 | 1.027 |
| `runDedupConditions` | 256 | 1.010 1.008 1.017 0.945 | 1.009 |
| `runDedupConditions` | 1024 | 0.995 0.996 0.998 1.001 | 0.997 |
| `runDedupConditions` | 4096 | 1.018 0.982 1.020 0.987 | 1.002 |
| `runDedupConditions` | 16384 | 1.000 1.026 1.006 0.995 | 1.003 |
| `runDedupConditions` | 65536 | 0.979 0.996 1.000 0.995 | 0.996 |

## Earlier run: `d67fba118` (A) against `e069ce672` (B)

The first comparison, before the review commits, of `d67fba118` against a
binary built from a checkout whose `HexReflect.lean`, `HexReflect/*.lean` and
`bench/HexReflect/Bench.lean` are byte-identical to those of `e069ce672`. Both
arms ran from that checkout, whose `HEAD` was the earlier `b82a34c`, so every
log records `b82a34c-dirty` (`ab_key-e069ce672.sh.txt`):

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

## Conclusion

Outside the inconclusive `runDedupConditions` rung at 65 536, every per-rung
median of every comparison is within 1.00 ± 0.05, and the rerun of that rung is
within 1.00 ± 0.01 in all three comparisons. The toolchain bump and the Phase 6
changes each cost nothing measurable, and Phase 6 does not regress against the
Phase 5 baseline.

lean-bench's complexity verdict is inconclusive for `runConvertChar3` in 31 of
the 32 full-run arms, as in the committed baseline `hex-reflect-64587c154`; for
`runDedupConditions` in every arm of the three comparisons that showed the
noisy largest rung, and in no rerun arm; and for `runQuoteTerms` in one arm of
each of those three comparisons. Every other verdict is consistent with the
declared complexity.
