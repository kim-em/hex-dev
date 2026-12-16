# HexReflect performance

Compiled-track evidence for `HexReflect`: four parametric registrations in
`Hex.ReflectBench` (`bench/HexReflect/Bench.lean`, `lake exe hexreflect_bench`),
and paired kernel-replay measurements for the literal-power claim of the SPEC's
§Kernel replay. All four registrations are consistent with their declared
models. The measured tables of the SPEC's §Budgets and declines are covered in
§Budget measurements below.

## Families

Each family is generated from its parameter. The bench module docstring and the
comment at each registration derive the model before measurement.

| Registration | Operation | Ladder | Declared model |
| --- | --- | --- | --- |
| `runSession` | `reflectRingBatch` over `n` constant-size inputs on four shared atoms, in an imported environment: reification, cache lookup, sealing, conversion and proof reconstruction | `n` = 64 … 4096 | `n` |
| `runConvert` | `convertTerms?` of `(x₀ + 1) ⋯ (x_{n-1} + 1)`, no characteristic | `n` = 4 … 12 | `4 ^ n` |
| `runConvertChar3` | the same product modulo 3 | `n` = 4 … 12 | `4 ^ n` |
| `runQuoteTerms` | `quoteTerms` of a dense two-variable term list of length `n` | `n` = 16 … 4096 | `n` |

`runConvert`'s product has `2 ^ n` monomials, and the sorted-list product inserts
each at a cost linear in the running term count, so the reference model is
`4 ^ n`. Modulo 3 no coefficient of the family vanishes, so the term count is
unchanged.

## Runs

Both runs used one CPU leased on the shared build host (AMD EPYC 9R14) through
`scripts/bench/reflect_sweep.py`, which pins itself with `sched_setaffinity` and
records the command, CPU, load, commit and the SHA-256 of every measured source.
Lean `4.37.0-rc2`, commit `fd00cad1d` (main after #11494) plus the sweep driver
(`b361c028c`); the measured `HexReflect`, `HexMvPoly` and bench sources are
`fd00cad1d`'s. lean-bench prints `-dirty` because the results directory was
untracked during the run; the tracked tree was clean (`"dirty": false` in each
context).

* [run1.jsonl](bench-results/hex-reflect-fd00cad1d/run1.jsonl)
  ([context](bench-results/hex-reflect-fd00cad1d/run1.context.json)):
  `python3 scripts/bench/reflect_sweep.py --output …/run1.jsonl`, one outer
  trial per rung. Every verdict was `consistent_with_declared_complexity`.
* [run2.jsonl](bench-results/hex-reflect-fd00cad1d/run2.jsonl)
  ([context](bench-results/hex-reflect-fd00cad1d/run2.context.json)):
  `HEX_BENCH_HOST=shared-build-host python3 scripts/bench/reflect_sweep.py
  --output …/run2.jsonl --outer-trials 4`, lean-bench's fixed trial-major
  schedule with 4 outer trials per rung. This is the scientific run; run1 is
  retained as a pilot with the same registrations.

## Verdicts (run2)

β is lean-bench's residual log-log slope against the declared model (`—` where
lean-bench reports none for an exponential model). "Local" lists the exponents
between adjacent rungs' medians, in the model's variable: the power of `n` for
`n`, and of `4 ^ n` for `4 ^ n`, so `1.00` matches the model. Spread is
`(max − min) / median` over the four trials.

| Registration | Rungs | Largest (median) | β | Local exponents | Spread | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| `runSession` | 64–4096 | 1.358 s | +0.032 | 0.95 0.98 1.08 1.00 1.04 1.05 | 2.6–10.3% | consistent |
| `runConvert` | 4–12 | 331.9 ms | — | 0.91 1.04 1.05 1.03 | 0.4–4.3% | consistent |
| `runConvertChar3` | 4–12 | 314.1 ms | — | 0.92 1.02 1.03 1.04 | 0.5–2.0% | consistent |
| `runQuoteTerms` | 16–4096 | 2.248 ms | +0.022 | 1.02 1.01 1.03 1.02 | 0.8–6.1% | consistent |

All four are `consistent_with_declared_complexity`, each with its smallest rung
dropped by the harness as below the signal floor. `runSession` at
`n = 4096` costs about 0.33 ms per input, through the whole session including
proof reconstruction; the indexed caches keep it linear (before the cache index
in #11568 the same batch grew quadratically). Characteristic-3 reduction costs
nothing measurable over the integer conversion on this family.

## Kernel replay of literal powers

`ringList` and `ringListMod` run in the kernel, not compiled, so they have no
lean-bench registration. The SPEC's claims about them (a monomial power scales
exponents in one step; other bases are powered by squaring with recursion depth
the bit length of the exponent; repeated multiplication exceeds the kernel's
recursion depth at a few thousand and is about twice as fast on
`(x + y + 1) ^ 10` modulo 7) rest on paired measurements in
[`kernel-power/`](bench-results/hex-reflect-fd00cad1d/kernel-power/).

Each probe elaborates one `decide +kernel` premise (or one `rank` goal of
`HexGenericRankTheory`) and records wall time and heartbeats around the command,
with `Elab.async false`. Arms A and B are the same tree except for `power` and
`powerMod`. Four blocks
in `AB BA AB BA` order, one leased CPU, adjacent arms
([`probe_ab.sh`](bench-results/hex-reflect-fd00cad1d/kernel-power/probe_ab.sh.txt)).

* [`monomial-ab.txt`](bench-results/hex-reflect-fd00cad1d/kernel-power/monomial-ab.txt)
  ([probe](bench-results/hex-reflect-fd00cad1d/kernel-power/KernelProbe.lean.txt)):
  A has the monomial fast path and otherwise repeated multiplication; B is
  `n`-fold repeated multiplication throughout, as before #11568.
* [`squaring-ab.txt`](bench-results/hex-reflect-fd00cad1d/kernel-power/squaring-ab.txt)
  ([probe](bench-results/hex-reflect-fd00cad1d/kernel-power/KernelProbe2.lean.txt)):
  A is the replay as merged in #11568 (monomial fast path, otherwise squaring);
  B keeps the monomial fast path and otherwise multiplies repeatedly.

Medians of four, in ms, from the squaring run unless marked ("depth" is
`(kernel) deep recursion detected`):

| Premise | A | B |
| --- | ---: | ---: |
| `x ^ 4096` | 1.5 | 1.7 |
| `x ^ 4096` mod 7 (monomial run) | 0.8 | depth |
| `(x + 1) ^ 30` | 180 | 619 |
| `(x + y) ^ 12` | 33 | 70 |
| `(2x) ^ 200` | 4.0 | 41.8 |
| `(x + 1) ^ 81` mod 3 | 363 | 1560 |
| `(1 + x) ^ 1024` mod 2 | 11.7 | depth |
| `(1 + x) ^ 1023` mod 2 | 151487 | depth |
| `(x + y + 1) ^ 10` mod 7 | 359 | 174 |
| `rank` of `X ^ 2000` mod 5 | 156 | 158 |
| `rank` of `X ^ 2000` mod 5 (monomial run) | 167 | depth |

The other probes, including the remaining `rank` goals, differ by less than
their spread. `(1 + x) ^ 1023` modulo 2 has 1024 nonzero terms in its last
squarings, so its cost is the dense product, not the recursion. The one
regression, `(x + y + 1) ^ 10` modulo 7, is the dense-base case the SPEC states:
squaring multiplies large intermediate powers where repeated multiplication
multiplies by the three-term base. Squaring is kept because repeated
multiplication fails outright past a few thousand.

## Budget measurements

The SPEC's §Budgets and declines also reports measured figures: wall times of
the `rcf` front end by coefficient size, `normalize` against `normalizeM`, the
time to stop at `maxHeartbeats`, the longest gap between polls of a large
product, and the kernel's time and resident memory against `maxHeartbeats`.
They are being re-run with retained raw data and context, and each SPEC
sentence will cite its data; a figure that cannot be reproduced in reasonable
time becomes a qualitative statement.

## Reproduction

```
lake build hexreflect_bench
python3 scripts/bench/reflect_sweep.py --output <out>.jsonl --outer-trials 4
lake exe hexreflect_bench verify
```
