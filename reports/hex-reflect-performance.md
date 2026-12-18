# HexReflect performance

Compiled-track evidence for `HexReflect`: six parametric registrations in
`Hex.ReflectBench` (`bench/HexReflect/Bench.lean`, `lake exe hexreflect_bench`),
and paired kernel-replay measurements for the literal-power claim of the SPEC's
§Kernel replay. Five registrations are consistent with their declared models;
the characteristic-3 conversion is inconclusive against its `n · 4 ^ n` model
because its lower-order `4 ^ n` term is still about half the cost at the top
rung, explained below. The proof track is the probe root
`bench/HexReflect/ProofProbe/`. The measured figures of the SPEC's §Budgets and
declines are covered in §Budget measurements below.

## Families

Each family is generated from its parameter. The bench module docstring and the
comment at each registration derive the model before measurement.

| Registration | Operation | Ladder | Declared model |
| --- | --- | --- | --- |
| `runSession` | `reflectRingBatch` over `n` constant-size inputs on four shared atoms, in an imported environment: reification, cache lookup, sealing, conversion and proof reconstruction | `n` = 64 … 4096 | `n` |
| `runConvert` | `convertTerms?` of `(x₀ + 1) ⋯ (x_{n-1} + 1)`, no characteristic | `n` = 4 … 12 | `n · 4 ^ n` |
| `runConvertChar3` | the same product modulo 3 | `n` = 4 … 12 | `n · 4 ^ n` |
| `runQuoteTerms` | `quoteTerms` of a dense two-variable term list of length `n` | `n` = 16 … 4096 | `n` |
| `runQuoteAtoms` | `quoteTerms` of 64 terms over `n` atoms | `n` = 16 … 4096 | `n` |
| `runDedupConditions` | `dedupConditions` of `2n` conditions on `n` distinct propositions | `n` = 64 … 65536 | `n` |

`runConvert`'s product has `2 ^ n` monomials. Core's `Poly.mul` multiplies the
running product of `k` factors by `x_k + 1` term by term, merging each partial
product into a sorted running list of up to `2 ^ (k + 1)` terms, so the step
makes `O(4 ^ k)` monomial comparisons. `Mon.grevlex` computes both monomials'
degrees and walks them, and a product monomial has up to `k` variables, so a
comparison costs `O(k)` and the reference model is `n · 4 ^ n`. Modulo 3 no
coefficient of the family vanishes, so the term count and the comparisons are
unchanged. `runQuoteAtoms` fixes the term count of the `O(terms · atoms)` cost
of quoting dense exponent vectors and varies the atoms; `runQuoteTerms` varies the terms at two
atoms.

## Runs

Every run used one CPU leased on the shared build host (AMD EPYC 9R14) through
`scripts/bench/reflect_sweep.py`, which pins itself with `sched_setaffinity` and
records the command, CPU, load, commit and the SHA-256 of every measured source.
Lean `4.37.0-rc2`. lean-bench prints `-dirty` because the results directory was
untracked during each run; the tracked tree was clean (`"dirty": false` in each
context).

* [run.jsonl](bench-results/hex-reflect-64587c154/run.jsonl)
  ([context](bench-results/hex-reflect-64587c154/run.context.json)):
  `HEX_BENCH_HOST=shared-build-host python3 scripts/bench/reflect_sweep.py
  --output …/run.jsonl --outer-trials 4` at `64587c154`. lean-bench's fixed
  trial-major schedule with 4 outer trials per rung. This is the scientific
  run. At `64587c154` proof reconstruction quoted dense term-list
  certificates, so its `runSession` timings measure that reconstruction, not
  the sparse normal-form certificates of the current session.
* [char3-rerun.jsonl](bench-results/hex-reflect-64587c154/char3-rerun.jsonl)
  ([context](bench-results/hex-reflect-64587c154/char3-rerun.context.json)):
  the one unchanged rerun of the inconclusive `runConvertChar3`, the same
  command with `--targets Hex.ReflectBench.runConvertChar3`.
* [run.jsonl](bench-results/hex-reflect-6d2af9c7f/run.jsonl)
  ([context](bench-results/hex-reflect-6d2af9c7f/run.context.json)) and
  [dedup-rerun.jsonl](bench-results/hex-reflect-6d2af9c7f/dedup-rerun.jsonl):
  the six registrations at `6d2af9c7f`, with the conversion families declared
  `4 ^ n` and a deduplication fixture whose two occurrences of a proposition
  were separate expressions, so pointer-identity keys never matched and every
  condition was kept. Every verdict was
  `consistent_with_declared_complexity` except deduplication, inconclusive in
  the run and its rerun (β +0.220 and +0.185). Its `runSession` also
  reconstructed proofs from dense term-list certificates.
* [run.jsonl](bench-results/hex-reflect-9838d6aa5/run.jsonl)
  ([context](bench-results/hex-reflect-9838d6aa5/run.context.json)): the first
  four registrations at `3dab67bfd` (sources of main `9838d6aa5`), before the
  `checkProofs` fix, which does not touch the measured paths, with the
  conversion families declared `4 ^ n`. Every verdict was
  `consistent_with_declared_complexity`.
* [run2.jsonl](bench-results/hex-reflect-fd00cad1d/run2.jsonl)
  ([context](bench-results/hex-reflect-fd00cad1d/run2.context.json)): the same
  command at `fd00cad1d` (main after #11494) plus the sweep driver, before the
  session and conversion changes of #11671 and the compiled
  `Kernel.normalize` of #11705, with the conversion families declared `4 ^ n`.
  Every verdict was
  `consistent_with_declared_complexity`, and each largest-rung median is within
  7% of the scientific run.
* [run1.jsonl](bench-results/hex-reflect-fd00cad1d/run1.jsonl)
  ([context](bench-results/hex-reflect-fd00cad1d/run1.context.json)): a pilot
  at `fd00cad1d` with one outer trial per rung. Every verdict was
  `consistent_with_declared_complexity`.

## Verdicts

From `run.jsonl`. β is lean-bench's residual log-log slope against the declared
model (`—` where lean-bench reports none for an exponential model). "Local"
lists the exponents between adjacent rungs' medians in units of the model:
`log(t₂ / t₁) / log(m₂ / m₁)` for the model `m`, so `1.00` matches the model. Spread is `(max − min) / median` over the four trials.

| Registration | Rungs | Largest (median) | β | Local exponents | Spread | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| `runSession` | 64–4096 | 1.349 s | +0.038 | 0.92 0.99 1.08 1.01 1.03 1.08 | 2.2–4.9% | consistent |
| `runConvert` | 4–12 | 331.7 ms | — | 0.80 0.94 0.97 0.97 | 0.3–3.9% | consistent |
| `runConvertChar3` | 4–12 | 312.9 ms | — | 0.80 0.92 0.96 0.97 | 1.0–2.5% | inconclusive; lower-order term, below |
| `runQuoteTerms` | 16–4096 | 2.279 ms | +0.023 | 1.03 1.00 1.05 1.02 | 2.1–5.8% | consistent |
| `runQuoteAtoms` | 16–4096 | 24.43 ms | +0.019 | 0.90 0.97 1.04 1.04 | 0.5–7.3% | consistent |
| `runDedupConditions` | 64–65536 | 15.23 ms | +0.133 | 1.03 1.04 1.11 1.18 1.20 | 0.3–7.0% | consistent |

lean-bench reports no advisories. Each verdict omits the smallest rung,
lean-bench's verdict warm-up (`verdict_warmup_fraction` 0.2); no point is below
the signal floor. `runSession` at `n = 4096` costs about 0.33 ms per input,
through the whole session including proof reconstruction; the indexed caches
keep it linear (before the cache index in #11568 the same batch grew
quadratically). Characteristic-3 reduction costs nothing measurable over the
integer conversion on this family.

### Conversion

The cost per comparison is not only the monomial walk. Each step of the merge
(`Poly.combine`, `Poly.combineC`) matches, allocates the result node and
adjusts reference counts, and each call of `Mon.degree`, `Mon.length` (the fuel
of `Mon.revlex`) and `Mon.revlexFuel` has a fixed cost besides its walk. The
cost is therefore `4 ^ n · (a + b n)`: it approaches the model only as
`a / (b n)` vanishes, and lean-bench's constant `t / (n · 4 ^ n)` falls toward
`b` along the ladder (2.40, 1.91, 1.69, 1.55 for the characteristic-3 family at
`n` = 6 … 12). Fitting `t / 4 ^ n = a + b n` to the medians at `n` = 6 … 12
leaves residuals within 2.2% in both runs (`runConvert`: `a` = 8.2, `b` = 0.97;
`runConvertChar3`: `a` = 9.8, `b` = 0.72, and 9.6, 0.74 in the rerun, in ns);
the fit describes the data and is not a model.

A profile of `runConvertChar3` at `n` = 8 and 12 (user cycles by symbol,
[`profile/`](bench-results/hex-reflect-64587c154/profile/profile.sh), one leased
CPU) attributes the time by phase:

| `n` | median | monomial walks | merge loop (`Poly.combineC`) | rest |
| --- | ---: | ---: | ---: | ---: |
| 8 | 1.061 ms | 54% | 13% | 33% |
| 12 | 331.8 ms | 74% | 14% | 13% |

"Monomial walks" is `Mon.degree`, `Mon.length`, `Mon.revlexFuel`, `Mon.grevlex`,
`Mon.revlex` and `Nat.blt`; "rest" is allocation, reference counting and, at
`n = 8`, a larger share of the harness's fixed cost. The walks' share grows
with `n`, as their `O(k)` cost per comparison predicts, while the merge loop,
the constant per comparison, keeps a constant share. The residue reduction of
the characteristic-3 family runs when two monomials are equal, on constants
(`addConstC`) and while forming each two-term partial product (`mulMonC`,
`mulConstC`), not at the comparisons of the merge, where unequal monomials
carry their coefficients through unchanged. The family is inconclusive in
the run and the rerun because the walks' fixed and constant-per-step costs are
still about half of `a + b n` at `n = 12`; `runConvert` passes. The fit
implies a lower-order share of about 45% at `n = 12`; the profile does not
separate fixed per-call work from length-dependent work inside the comparison
symbols, so that share is inferred from the fit, not measured. Both families
are consistent with `n · 4 ^ n` over `n` = 6 … 12, as the leading term of
`4 ^ n · (a + b n)`.

### Condition deduplication

`dedupConditions` performs one hash-set membership test and at most one insert
per condition, on a key whose derived hash mixes every identity field. The
fixture gives each proposition two conditions that share one record, so the
second is a duplicate and `n` conditions are kept. Median time per input
condition, in ns:

| `n` | 64 | 256 | 1024 | 4096 | 16384 | 65536 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| time per condition | 54 | 56 | 60 | 69 | 88 | 116 |

The verdict is consistent (β +0.133, within the 0.15 tolerance), so
deduplication is expected linear in the hashing model. The cost per condition
is flat to `n = 1024` and rises from `n = 4096`, where the live data (`2n`
references to `n` condition records, `n` `Name`s and `Expr`s, and `n` hash-set
nodes with their keys, about 250 bytes per proposition) passes the 1 MB
per-core L2 cache of the host; the rise beyond `n ≈ 4096` tracks cache size,
not the algorithm.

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

## Kernel replay of powers in normalization

Every proof checks `normalize char? e = p` by `Eq.refl`, so the kernel replays
normalization. Core's `Poly.pow p k` is `p.mul (Poly.pow p (k - 1))`; the kernel
evaluates it lazily and nests one product per unit of the exponent, so at the
default `maxRecDepth` of 512 it stops with `(kernel) deep recursion detected` at
`(x * y) ^ 400` and `(x + 1) ^ 400` over `Int` and `(1 + x) ^ 512` over
`ZMod64 2`. `powPoly` squares a base with one term and, for any other base,
runs core's products in runs of `powRun = 64`, evaluating the accumulator in
full between runs. Data and drivers:
[`hex-reflect-11942/`](bench-results/hex-reflect-11942/README.md).

Kernel time of the normalization step, core's `Expr.toPoly` (A) against
`normalize` (B), medians of six adjacent `AB`/`BA` blocks, in ms:

| power | A | B |
| --- | ---: | ---: |
| `(x + 1) ^ 16` | 29.8 | 28.8 |
| `(x + 1) ^ 64` | 697 | 709 |
| `(x + y + 1) ^ 16` | 602 | 560 |
| `(x + 1) ^ 256` | 13400 | 13310 |
| `(x + 1) ^ 350` | 34240 | 31960 |
| `(x * y) ^ 64` | 22.8 | 4.0 |
| `(x * y) ^ 256` | 113.7 | 4.9 |
| `(x + 1) ^ 400` | depth | 29750, 30730 |
| `(x * y) ^ 1000` | depth | 7.6, 6.8 |

The runs of a base with several terms differ from core's power by less than the
spread of the blocks. Two alternatives were measured and rejected. Squaring
every base costs 1.2 to 4 times as much as core's power on bases with several
terms (`(x + y + 1) ^ 16`: 750 against 3030 ms), and squaring them only from
exponent 256 costs 35 to 70% more on `(x + 1) ^ 256 … 350`, where core's power
still succeeds. Evaluating the accumulator after every product, rather than
after every run, costs 11 to 22% more. Neither linear form stops for depth up
to `(x * y) ^ 50000` (38.5 s in runs).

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

Run at the recorded revision (`64587c154` for the scientific run); at a later
revision `runSession` measures sparse normal-form reconstruction.

```
lake build hexreflect_bench
python3 scripts/bench/reflect_sweep.py --output <out>.jsonl --outer-trials 4
lake exe hexreflect_bench verify
```
