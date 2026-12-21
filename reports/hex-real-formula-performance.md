# Shared real-formula performance

The Mathlib-free core has 34 compiled registrations covering structural operations,
validated serialization, and exact rational evaluation. In the
[runs at `dfcb4880a0`](#runs-at-dfcb4880a0), all 34 are consistent with their
declared two-sided scaling models in at least one run, and 33 in both;
`evalTerms` is inconclusive in the first, for the reason under
[Concerns](#concerns). CI-built parameterized and alternation proof
examples exercise reification.

This is implementation evidence for the compiled track; the libraries' phases are
recorded in `libraries.yml`.

## Bench targets

Names below are in `Hex.RealFormula.Bench`. The model column copies each
`setup_benchmark` expression; medians and slopes come from the
first of the [runs at `dfcb4880a0`](#runs-at-dfcb4880a0). Scientific timing includes complete structural
result consumption through `Hashable`; operation-only profiles exclude that
consumption. Implication shares its input in memory, but consumption visits the
expanded result. `biconditional` times `nnf` of `p ↔ p`, which builds both
operands, and `nnf` runs on a ladder with a negated biconditional at each
step. The DAG ladder contains `n+1`
stored nodes and `2*n+1` expanded tree nodes; this is separate from potentially
exponential expansion of arbitrary DAGs.

| Target | Declared model | Parameter range | Median at largest parameter (µs) | Residual slope β |
| --- | --- | --- | ---: | ---: |
| `move` | `n` | 64–2048 | 1128.787 | 0.0239 |
| `swap` | `n` | 64–2048 | 89.208 | -0.0198 |
| `nnf` | `n` | 64–2048 | 571.204 | 0.0164 |
| `evaluateKernel` | `n` | 64–2048 | 7303.649 | -0.0050 |
| `view` | `n` | 64–2048 | 64.189 | -0.0048 |
| `evalBits` | `n` | 65536–2097152 | 331.500 | -0.0331 |
| `ofView` | `n` | 64–2048 | 51.375 | 0.0792 |
| `lift` | `n` | 64–2048 | 750.854 | 0.0272 |
| `renameTerms` | `n * Nat.log2 (n + 1)` | 32–1024 | 237.577 | -0.0420 |
| `validate` | `n` | 64–2048 | 33.039 | -0.0075 |
| `drop` | `n` | 64–2048 | 746.534 | 0.0119 |
| `rename` | `n` | 64–2048 | 1103.993 | 0.0138 |
| `renameArity` | `n` | 64–2048 | 37.775 | -0.0251 |
| `evaluate` | `n` | 64–2048 | 9034.893 | -0.0115 |
| `decodeTerms` | `n * Nat.log2 (n + 1)` | 256–8192 | 956.778 | -0.1147 |
| `decode` | `n` | 64–2048 | 1139.873 | -0.0003 |
| `evalExponent` | `Nat.log2 (n + 1)` | 256–281474976710656 | 15.030 | -0.0027 |
| `implication` | `n` | 64–2048 | 532.284 | 0.0100 |
| `encode` | `n` | 64–2048 | 387.464 | 0.0365 |
| `equality` | `n` | 64–2048 | 4.825 | -0.0261 |
| `prefixDecode` | `n` | 64–2048 | 58.582 | 0.0019 |
| `evalArity` | `n` | 64–2048 | 1502.445 | -0.0662 |
| `nodes` | `n` | 64–2048 | 22.284 | -0.0269 |
| `polys` | `n` | 64–2048 | 204.096 | 0.0135 |
| `evalTerms` | `n` | 32–1024 | 7371.410 | 0.2501 |
| `prefixEquality` | `n` | 64–2048 | 5.521 | 0.0374 |
| `biconditional` | `n` | 64–2048 | 537.200 | 0.0075 |
| `prefixNodes` | `n` | 64–2048 | 7.840 | 0.1308 |
| `prefixRename` | `n` | 64–2048 | 88.356 | -0.0233 |
| `prefixEncode` | `n` | 64–2048 | 56.835 | 0.0503 |
| `support` | `n` | 64–2048 | 53.954 | 0.0477 |
| `degree` | `n` | 64–2048 | 14.354 | 0.0273 |
| `dag` | `n` | 64–2048 | 48.307 | -0.0064 |
| `supportArity` | `n` | 64–2048 | 36.375 | -0.0109 |

Fixed-size atoms isolate syntax/prefix traversal. The monomial evaluation grid
has bounded exponents and uses valuation `(1,1)`; permutation renaming rebuilds
a balanced tree. Ascending raw terms exercise the single sort and combine of
`MvPoly.ofTerms` before tree reconstruction. Arity varies in a single monomial.
The coefficient-bit ladder multiplies an odd growing integer by `3/2`; the
exponent ladder uses valuation `1`, isolating binary powering without growing
rational numerators. These are independent families, not a claim of unit-cost
rational arithmetic on unrestricted inputs.

## Verdicts

In the earlier final run, all entries used mode 1 (two-sided parametric evidence):
`consistent_with_declared_complexity`, with no truncated budgets or failed rows.
The [complete export](data/hex-real-formula/compiled-final.jsonl) retains four
trial-major samples at each of six parameters, medians, ranges, result hashes,
RSS, and the harness verdicts. Each registration requests 100 ms inner batches;
the ordinary 20% leading-rung warmup removes one rung only from verdict fitting.
All completed samples remain available. No samples were removed for host load.

Run `python3 scripts/bench/real_formula_sweep.py compiled --output OUTPUT.jsonl`.
The runner leases an automatically selected CPU on the shared host. The recorded
run used CPU 2 on an earlier shared host, AMD EPYC 9455, x86-64 NixOS, Lean 4.34.0. Timings
are host-specific observations. Exact command, load context, source SHA-256s,
and repository base are in the [context](data/hex-real-formula/compiled-final.context.json).
The run was made in a dirty implementation checkout based on
`72a5c75ffecdec60d53375c458abcdc59823b571`; the [exact measured source snapshots](data/hex-real-formula/final-sources/)
match those hashes. The pinned lean-bench revision is in that snapshot's
`lake-manifest.json.txt`.

The [initial export](data/hex-real-formula/compiled.jsonl) and
[optimized export](data/hex-real-formula/compiled-optimized.jsonl) are retained,
including their unsuccessful verdicts and corresponding source snapshots.
Initial prefix renaming and swapping exposed repeated closure traversal and
source-by-target exponent scans; list-to-vector decoding repeatedly indexed a
linked list. Proved `csimp` implementations now use an index table, scatter
exponents, and materialize list entries once. All logical definitions retain
their proved meaning. Larger coefficient and raw-term ladders separate fixed
and lower-order overhead from the declared model. The final run moves checksum
work into harness consumption so attribution profiles can exclude it. These
runs are not paired AB/BA comparisons; no before/after speedup is inferred.

## Runs at `dfcb4880a0`

Two clean-checkout runs at `dfcb4880a0` cover the measured code: the
[first export](data/hex-real-formula/compiled-dfcb4880a0.jsonl) and, because it
was inconclusive, one [unchanged rerun](data/hex-real-formula/compiled-dfcb4880a0-rerun.jsonl).
The PR head differs from `dfcb4880a0` in `bench/HexRealFormula/Bench.lean` only by
the wording of the `evalTerms` comment. Each run leased one automatically selected CPU on the shared dev
desktop, an AMD EPYC 9R14 with 192 logical CPUs, with Lean v4.37.0: CPU 45 at a
one-minute load average of 102.2, then CPU 5 at 111.1. Commands, CPU, load and
source SHA-256s are in the [first context](data/hex-real-formula/compiled-dfcb4880a0.context.json)
and the [rerun context](data/hex-real-formula/compiled-dfcb4880a0-rerun.context.json).
Every row completed, with four trial-major samples at each of six parameters
(816 timed batches per run) and no truncated budgets. No samples were removed.

Each registration requests 2.5 s inner batches with a 12 s call deadline, and
the exports record an effective target of 2.5 s for every registration. The
spawn-floor filter is in force at its default, ten times the per-spawn floor.
The floor ranged from 33.1 to 42.6 ms in the first run and from 32.2 to
51.8 ms in the rerun. The harness sizes each batch from a short probe, so a
slow probe gives a short batch. In the first run the smallest batch is 31.0
times the floor (`renameArity` at 1024) and the filter excluded none. In the
rerun the smallest is 1.3 times the floor (`nodes` at 512), and the filter
excluded 5 of 816 batches, one trial each: `decodeTerms` at 4096, `nodes` at
128 and at 512, and `polys` at 1024 and at 2048. No rung lost more than one
of its four trials, so every fit keeps every rung after warmup.

- The first run gives 33 `consistent_with_declared_complexity` verdicts;
  `evalTerms` (β 0.250) is `inconclusive`.
- The rerun gives 34 consistent verdicts, `evalTerms` among them (β 0.023).

The largest per-rung relative spread is 1.25, for `evalArity` at 2048, in the
first run and 1.31, for `evalArity` at 1024, in the rerun; `evalArity` is
consistent in both. CI's verify-budget wrapper, run locally on the same build,
passes all 34 smoke registrations in 4 s
([output](data/hex-real-formula/verify-dfcb4880a0.txt)); `verify` calls each
function in process and uses neither the batch target nor the call deadline.

Earlier runs are retained as context, not as evidence:

- The [runs at `be975c2f41`](data/hex-real-formula/compiled-be975c2f41.jsonl)
  ([context](data/hex-real-formula/compiled-be975c2f41.context.json),
  [rerun](data/hex-real-formula/compiled-be975c2f41-rerun.jsonl),
  [rerun context](data/hex-real-formula/compiled-be975c2f41-rerun.context.json))
  used the same settings with the earlier `evalTerms` fixture, whose second
  exponent was `i / 32` and so grew with the number of terms. Both gave 32
  consistent verdicts, with `nodes` (β 0.173 and 0.154) and `evalTerms`
  (β 0.393 and 0.156) inconclusive.
- The [run at `b408efa844`](data/hex-real-formula/compiled-b408efa844.jsonl)
  ([context](data/hex-real-formula/compiled-b408efa844.context.json)) used
  100 ms batches with the spawn-floor filter disabled, which the benchmarking
  SPEC does not permit here; every batch in it was below ten times the floor.
- The [run at `8888ae1071`](data/hex-real-formula/compiled-8888ae1071.jsonl)
  ([context](data/hex-real-formula/compiled-8888ae1071.context.json)) requested
  3 s batches with a 4 s call deadline, which the harness capped at about
  1.016 s.

In every committed context the export path is given as its committed
location. These are complexity-evidence runs, not paired AB/BA comparisons, so
differences between them are observations on a shared host, not speedups.

## Runs at `2657d7e604`

The kernel measured there has five changes:

- bulk term decoding
- `powBySq` evaluation of monomials
- one-pass support
- in-order `lift`/`drop`
- lazy coordinate setup in prenex renaming and validated evaluation

Two runs at `2657d7e604a0cec6018eded04e8b9750bb2baf9d` cover it; their checkout flags are discussed under [Concerns](#concerns). Each run leased one automatically selected CPU on the shared dev desktop, with Lean v4.37.0-rc2.

- The [first export](data/hex-real-formula/compiled-p4.jsonl) gives 33 `consistent_with_declared_complexity` verdicts. The remaining one, `evalTerms`, is `inconclusive`, with a maximum per-rung spread of 0.84.
- The [unchanged rerun](data/hex-real-formula/compiled-p4-rerun.jsonl) gives 32 consistent verdicts. Its two inconclusive registrations are `nodes` and `prefixNodes`, with spreads 0.41 and 0.49. `evalTerms` is consistent in the rerun, and `nodes` and `prefixNodes` are consistent in the first run.

No registration fails in both runs. Both runs are retained, and no samples were removed. Commands, CPU, load and source SHA-256s are in the [first context](data/hex-real-formula/compiled-p4.context.json) and the [rerun context](data/hex-real-formula/compiled-p4-rerun.context.json). These are complexity-evidence runs, not paired AB/BA comparisons, so no before/after speedup is inferred.

## Phase 6 regression check

The [paired AB/BA run](bench-results/hex-real-formula-phase6-comparison/README.md) compares `b882deea08`, whose compiled code is the `dfcb4880a0` baseline's, with the Phase 6 code at `907610dbf9`, over all 34 registrations in four blocks on one CPU. Every result hash agrees, and every median ratio is at most 1.004 except `evalArity`. Its block ratios at 2048 are 1.608, 0.999, 1.378 and 0.440 (median over all parameters 1.141, spread 1.74). It is inconclusive within its spread and was not rerun; the swing is consistent with the layout-sensitive variation recorded for `evalTerms` under Concerns, though the records do not establish a shared cause.

## Comparator ratios

The formula SPEC names no external performance comparator. There are no
cross-system speed ratios or performance superiority claims. The independent
Python `Fraction` oracle checks 26 versioned fixture cases for correctness;
it is not used as a timing comparator.

## Profile

The profiles below were captured on the earlier final run, before bulk
decoding; the monomials attribution describes the insertion normalization that
`Body.decode` no longer uses.

Each family has one operation-only `cycles:u` profile at 999 Hz, captured by
`perf` and imported into samply. `normalize_perf.py` verifies every imported
sample timestamp against the raw perf sequence before applying the monotonic
clock anchor. The unchanged lean-bench-samply filter selects the bench thread
and `kernel` intervals; preparation, result consumption, and exit are excluded.
Raw samples stay at the local paths in the manifests. Commands, profiler version
and revision, binary hashes, diagnostics, and artifact hashes are retained in
[data/hex-real-formula/profiles](data/hex-real-formula/profiles/).

| Family | Case / parameter | Retained samples | Timed ms | Calibration residual ms | Classified % | Leaf own / GMP / allocation / runtime % |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| syntax | `decode` / 32768 | 1197 | 1198.82 | 0.974 | 92.73 | 13.37 / 0.00 / 36.34 / 43.02 |
| monomials | `decodeTerms` / 8192 | 325 | 518.02 | 0.512 | 100.00 | 78.77 / 0.00 / 0.92 / 20.31 |
| arity | `evalArity` / 2048 | 933 | 931.67 | 0.988 | 92.18 | 1.29 / 36.76 / 41.26 / 12.86 |
| coefficient-bits | `evalBits` / 2097152 | 672 | 672.47 | 0.419 | 100.00 | 0.00 / 96.58 / 3.27 / 0.15 |
| exponents | `evalExponent` / 281474976710656 | 909 | 904.76 | 0.247 | 92.96 | 2.31 / 40.04 / 35.20 / 15.40 |

All retained profiles pass calibration, sample-count, and sensitivity checks.

**syntax.** Inclusive ranking: `Hex.RealFormula.Kernel.Body.decode` 100.00%; `Hex.MvPoly.Kernel.denote` 59.82%; `Hex.Mono.lex` 11.86%; `Hex.MvPoly.Kernel.monoFast` 9.86%.

**monomials.** Inclusive ranking: `Hex.MvPoly.Kernel.insert` 98.15%; `Hex.MvPoly.Kernel.expCmp` 40.92%; `Hex.MvPoly.Kernel.normalize` 1.85%; `Hex.MvPoly.Kernel.denote` 1.85%.

**arity.** Inclusive ranking: `Hex.RealFormula.QF.evalRat` 100.00%; `Hex.Mono.powBySq` 63.02%.

**coefficient-bits.** Inclusive ranking: `Hex.RealFormula.QF.evalRat` 86.31%.

**exponents.** Inclusive ranking: `Hex.RealFormula.QF.evalRat` 99.56%; `Hex.Mono.powBySq` 94.61%.

Syntax decoding traverses every Boolean node, checks exponent-vector lengths,
normalizes each fixed-size atom and reconstructs its polynomial tree. Its
allocation and runtime costs implement those traversals. Raw-term decoding
is dominated by the declared insertion normalization. Arity evaluation visits
all exponent coordinates, with rational/runtime arithmetic at each coordinate.
Coefficient-bit evaluation spends its dominant cost on large integer limbs,
while the exponent case traverses the binary exponent with bounded rational
values. These costs belong to their named registrations; inclusive percentages
can overlap and must not be summed.

The first direct samply capture contained no samples. Earlier wrapper-checksum
captures and the short low-confidence captures remain documented in
[profile-runs.json](data/hex-real-formula/profile-runs.json),
[profiles-with-wrapper-hashes](data/hex-real-formula/profiles-with-wrapper-hashes/),
and the profile manifests. They do not establish the final attribution result.
The short prefix-renaming windows did not satisfy sensitivity even after a
longer capture: shifting them by 5 ms mixed operation samples with result
consumption. The syntax representative therefore uses 32,768 prepared tree
units, producing longer decode regions. The exponent capture was lengthened
to meet the sample requirement. These are input/duration protocol changes,
not selection for a quieter host.

## Concerns

Two registrations needed a disposition.

- `nodes` is consistent in both runs at `dfcb4880a0` (β -0.027 and 0.010). In
  the runs at `be975c2f41` its median cost per ladder step rose from 7.8–8.9 ns
  at 64 and 128 to 11.9–14.6 ns from 256 on, which took the fit just past the
  0.15 slope tolerance. A [separate measurement](data/hex-real-formula/diagnostics/nodes-rungs-dfcb4880a0.jsonl)
  ([context](data/hex-real-formula/diagnostics/nodes-rungs-dfcb4880a0.context.json))
  at `dfcb4880a0` adds rungs between 128 and 256, with the harness's own child,
  the 2.5 s target, four trial-major trials and one leased CPU
  (`scripts/bench/real_formula_rungs.py`). The median cost per ladder step is
  12.1, 12.3, 12.2, 11.2, 9.7, 9.6 and 10.3 ns at 64, 128, 160, 192, 224, 256
  and 512. That shows no rise between 128 and 256. `nodeCount` is the same
  code at both revisions and visits each of the `4n+1` nodes once; the
  earlier step did not recur, and its cause is not determined.
- `evalTerms` does linear work, and its inconclusive fit comes from a
  factor of two between processes that is sensitive to address layout; the
  arithmetic it runs is allocator- and GMP-heavy core `Rat`. What produces
  the two modes is not isolated. [`perf stat`](data/hex-real-formula/diagnostics/evalterms-diag-dfcb4880a0.jsonl)
  ([script](data/hex-real-formula/diagnostics/evalterms-diag.sh)) counts 64.8K
  to 67.5K user instructions per term at 32, 64, 256 and 1024 terms, three
  spawns each (whole-child counts divided by the timed repeats and terms, so
  they include the tuning probe and setup), while cycles per term are either about 14.5K or about 27K in a
  given spawn. In a further six spawns at 256 with
  address-space randomization, three ran in the fast mode; with it disabled (`setarch -R`), all six ran in the
  slow mode (25.5K to 37.5K cycles per term), at similar instruction counts
  (67.1K to 71.9K per term).
  The autotuner usually halves its repeat count in a slow spawn (one
  spawn with randomization disabled used a quarter), so single batches
  cluster near two values, about 3.65 and 7.2 µs per term (with outliers up
  to 10.3 µs in the exports), and a rung's median
  depends on how its four trials split; in the first run all four trials at
  1024 were slow. A [flat profile](data/hex-real-formula/diagnostics/evalterms-profile-dfcb4880a0.txt)
  at 256 puts about 55% of cycles in `malloc`, `free` and `realloc` and about
  28% in GMP. A [standalone probe](data/hex-real-formula/diagnostics/rat-probe.lean.txt)
  with no Hex code measures core `Rat` on one-word values at 225 ns per
  multiplication by 1 and 119 ns per addition of 1
  ([output](data/hex-real-formula/diagnostics/rat-probe-v4.37.0.txt)), and its
  [flat profile](data/hex-real-formula/diagnostics/rat-probe-profile-v4.37.0.txt)
  is likewise dominated by the allocator and GMP. Core `Rat` arithmetic is
  therefore a large contributor to the constant, though the probe does not
  measure its share of `evalTerms`; a Hex-side
  small-rational path is
  [#12269](https://github.com/kim-em/hex-dev/issues/12269). Each term has both
  exponents in `0..31` at every rung (`termExps`), so the source work per term
  is bounded.

Under PLAN/Phase4.md an inconclusive slope alone does not call for a larger
run, and both findings have a disposition from the source work and retained
measurements. Quantifier-free `nnf` keeps each biconditional, but the
measurements do not bound the expansion of a biconditional with a quantified
operand during prenex conversion, which the frontend's formula-node budget
limits, or the expansion of an arbitrary DAG, which remains output-sensitive. The earlier final run carries dirty-checkout
provenance with exact snapshots. The contexts of the runs at `2657d7e604`
record a clean checkout while their exports' `git_dirty` flag is true; their
recorded source hashes match that commit. The later runs are clean in both.
Proof examples build in CI. Neither evidence set substitutes
for the repository's independent review gates.
