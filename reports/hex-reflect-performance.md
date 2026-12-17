# HexReflect performance

Compiled-track evidence for `HexReflect`: six parametric registrations in
`Hex.ReflectBench` (`bench/HexReflect/Bench.lean`, `lake exe hexreflect_bench`),
and paired kernel-replay measurements for the literal-power claim of the SPEC's
§Kernel replay. Five registrations are consistent with their declared models;
condition deduplication is inconclusive above about 4096 conditions, explained
below by its working set. The proof track is the probe root
`bench/HexReflect/ProofProbe/`. The measured figures of the SPEC's §Budgets and
declines are covered in §Budget measurements below.

## Families

Each family is generated from its parameter. The bench module docstring and the
comment at each registration derive the model before measurement.

| Registration | Operation | Ladder | Declared model |
| --- | --- | --- | --- |
| `runSession` | `reflectRingBatch` over `n` constant-size inputs on four shared atoms, in an imported environment: reification, cache lookup, sealing, conversion and proof reconstruction | `n` = 64 … 4096 | `n` |
| `runConvert` | `convertTerms?` of `(x₀ + 1) ⋯ (x_{n-1} + 1)`, no characteristic | `n` = 4 … 12 | `4 ^ n` |
| `runConvertChar3` | the same product modulo 3 | `n` = 4 … 12 | `4 ^ n` |
| `runQuoteTerms` | `quoteTerms` of a dense two-variable term list of length `n` | `n` = 16 … 4096 | `n` |
| `runQuoteAtoms` | `quoteTerms` of 64 terms over `n` atoms | `n` = 16 … 4096 | `n` |
| `runDedupConditions` | `dedupConditions` of `2n` conditions on `n` distinct propositions | `n` = 64 … 65536 | `n` |

`runConvert`'s product has `2 ^ n` monomials, and the sorted-list product inserts
each at a cost linear in the running term count, so the reference model is
`4 ^ n`. Modulo 3 no coefficient of the family vanishes, so the term count is
unchanged. `runQuoteAtoms` fixes the term count of the SPEC's `O(terms · atoms)`
quotation cost and varies the atoms; `runQuoteTerms` varies the terms at two
atoms.

## Runs

Every run used one CPU leased on the shared build host (AMD EPYC 9R14) through
`scripts/bench/reflect_sweep.py`, which pins itself with `sched_setaffinity` and
records the command, CPU, load, commit and the SHA-256 of every measured source.
Lean `4.37.0-rc2`. lean-bench prints `-dirty` because the results directory was
untracked during each run; the tracked tree was clean (`"dirty": false` in each
context).

* [run.jsonl](bench-results/hex-reflect-6d2af9c7f/run.jsonl)
  ([context](bench-results/hex-reflect-6d2af9c7f/run.context.json)):
  `HEX_BENCH_HOST=shared-build-host python3 scripts/bench/reflect_sweep.py
  --output …/run.jsonl --outer-trials 4` at `6d2af9c7f`, whose measured sources
  are this report's. lean-bench's fixed trial-major schedule with 4 outer
  trials per rung. This is the scientific run.
* [dedup-rerun.jsonl](bench-results/hex-reflect-6d2af9c7f/dedup-rerun.jsonl)
  ([context](bench-results/hex-reflect-6d2af9c7f/dedup-rerun.context.json)):
  the one unchanged rerun of the inconclusive `runDedupConditions`, the same
  command with `--targets Hex.ReflectBench.runDedupConditions`.
* [run.jsonl](bench-results/hex-reflect-9838d6aa5/run.jsonl)
  ([context](bench-results/hex-reflect-9838d6aa5/run.context.json)): the first
  four registrations at `3dab67bfd` (sources of main `9838d6aa5`), before the
  `checkProofs` fix, which does not touch the measured paths. Every verdict was
  `consistent_with_declared_complexity`.
* [run2.jsonl](bench-results/hex-reflect-fd00cad1d/run2.jsonl)
  ([context](bench-results/hex-reflect-fd00cad1d/run2.context.json)): the same
  command at `fd00cad1d` (main after #11494) plus the sweep driver, before the
  session and conversion changes of #11671 and the compiled
  `Kernel.normalize` of #11705. Every verdict was
  `consistent_with_declared_complexity`, and each largest-rung median is within
  7% of the scientific run.
* [run1.jsonl](bench-results/hex-reflect-fd00cad1d/run1.jsonl)
  ([context](bench-results/hex-reflect-fd00cad1d/run1.context.json)): a pilot
  at `fd00cad1d` with one outer trial per rung. Every verdict was
  `consistent_with_declared_complexity`.

## Verdicts

From `run.jsonl`. β is lean-bench's residual log-log slope against the declared
model (`—` where lean-bench reports none for an exponential model). "Local"
lists the exponents between adjacent rungs' medians, in the model's variable:
the power of `n` for `n`, and of `4 ^ n` for `4 ^ n`, so `1.00` matches the
model. Spread is `(max − min) / median` over the four trials.

| Registration | Rungs | Largest (median) | β | Local exponents | Spread | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| `runSession` | 64–4096 | 1.388 s | +0.039 | 0.98 0.99 1.03 1.07 1.02 1.07 | 2.9–9.1% | consistent |
| `runConvert` | 4–12 | 328.9 ms | — | 0.92 1.04 1.05 1.03 | 0.5–1.9% | consistent |
| `runConvertChar3` | 4–12 | 311.2 ms | — | 0.92 1.02 1.04 1.03 | 0.3–1.5% | consistent |
| `runQuoteTerms` | 16–4096 | 2.332 ms | +0.028 | 1.03 0.98 1.08 1.01 | 1.1–7.3% | consistent |
| `runQuoteAtoms` | 16–4096 | 24.18 ms | +0.013 | 0.91 0.97 1.04 1.03 | 1.7–12.4% | consistent |
| `runDedupConditions` | 64–65536 | 39.47 ms | +0.220 | 1.03 1.05 1.18 1.20 1.48 | 0.7–91.2% | inconclusive; working set, below |

Five are `consistent_with_declared_complexity`, and lean-bench reports no
advisories. Each verdict omits the smallest rung, lean-bench's verdict warm-up
(`verdict_warmup_fraction` 0.2); no point is below the signal floor.
`runSession` at `n = 4096` costs about 0.34 ms per input, through the whole
session including proof reconstruction; the indexed caches keep it linear
(before the cache index in #11568 the same batch grew quadratically).
Characteristic-3 reduction costs nothing measurable over the integer
conversion on this family.

### Condition deduplication

`dedupConditions` performs one hash-set membership test and at most one insert
per condition, on a key whose derived hash mixes every identity field, so its
operation count is linear in the number of conditions. Median time per input
condition, in ns, by `n` (the run has `2n` conditions):

| `n` | 64 | 256 | 1024 | 4096 | 16384 | 65536 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `run.jsonl` | 164 | 171 | 183 | 235 | 311 | 602 |
| `dedup-rerun.jsonl` | 164 | 171 | 182 | 233 | 306 | 476 |

Both runs are inconclusive (β +0.220 and +0.185). The cost per condition is
flat to `n = 1024` and rises from `n = 4096`. The run's live data is about
300 bytes per proposition: two `Condition` records, one `Name` and one `Expr`,
and a hash-set node with its key. That is about 1.2 MB at `n = 4096`, past the
1 MB per-core L2 cache of the host, and about 20 MB at `n = 65536`, most of a
32 MB L3 slice shared with the other cores of its complex. The rise begins
where the working set leaves L2, and the top rung's spread (91% and 33%) is
that of a shared L3 on a loaded host (load about 75, in the context files). Deduplication
is expected linear in the hashing model; the rise beyond `n ≈ 4096` tracks
cache size, not the algorithm.

## Kernel replay of literal powers

`ringList` and `ringListMod` run in the kernel, not compiled, so they have no
lean-bench registration. The SPEC's claims about them (a monomial power scales
exponents in one step; other bases are powered by squaring with recursion depth
the bit length of the exponent; repeated multiplication exceeds the kernel's
recursion depth at a few thousand and is about twice as fast on
`(x + y + 1) ^ 10` modulo 7) rest on paired measurements in
[`kernel-power/`](bench-results/hex-reflect-fd00cad1d/kernel-power/), taken at
`fd00cad1d`. `HexReflect/Kernel.lean`, `HexReflect/KernelResidue.lean` and the
`Hex.MvPoly.Kernel` definitions they reduce are the same at `9838d6aa5`.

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

The SPEC's §Budgets and declines reports measured figures: wall times of the
`rcf` front end by coefficient size, `normalize` against `normalizeM`, the time
to stop at `maxHeartbeats`, the longest gap between polls of a large product,
and the kernel's time and resident memory against `maxHeartbeats`. Their raw
data and drivers are in
[`hex-reflect-fd531344/`](bench-results/hex-reflect-fd531344/README.md), which
the SPEC section links and which records each command, the leased core and the
one unchanged rerun. The `normalize` against `normalizeM` table is from a
re-run with six adjacent `AB`/`BA` blocks per input
([`hex-reflect-6d2af9c7f/normalize.jsonl`](bench-results/hex-reflect-6d2af9c7f/README.md));
the five-block run stays in `hex-reflect-fd531344/`. The coefficient-size
arms with the default and the raised limit ran as separate campaigns, and the
SPEC compares neither with the other. The longest gap of a product is measured
over normalizing the whole expression, factors included, an upper bound on
the gap within the product.

## Proof probes

`bench/HexReflect/ProofProbe/` (`libraries.yml: proof_probes`, the
`HexReflectProofProbe` library, built by CI) runs the proof-producing batch
with `checkProofs` on representative inputs and adds every reconstructed proof
as a theorem, so the kernel checks it: `Batch.lean`, the `runSession` input
shape at 64 entries over four atoms; `Power.lean`, `x ^ 4096`, `(x + 1) ^ 30`,
`(x + y + 1) ^ 10` and the 256-term product `(x₀ + 1) ⋯ (x₇ + 1)`. They carry
no timing obligation.

## Reproduction

```
lake build hexreflect_bench
python3 scripts/bench/reflect_sweep.py --output <out>.jsonl --outer-trials 4
lake exe hexreflect_bench verify
```
