# Shared real-formula performance

The Mathlib-free core has 34 compiled registrations covering structural operations,
validated serialization, and exact rational evaluation. In the
[runs at `2657d7e604`](#runs-at-2657d7e604), every registration then present is
consistent with its declared two-sided scaling model in at least one of the two
runs. The kernel has changed since that revision, and so have the `nnf` input
and the `biconditional` operation, so those runs do not cover the current code;
no run of the current code is reported yet. Reification, semantic proofs, and the RCF
adapter use CI-built parameterized and alternation proof examples.

This is implementation evidence for the compiled track; the libraries' phases are
recorded in `libraries.yml`.

## Bench targets

Names below are in `Hex.RealFormula.Bench`. The model column copies each
`setup_benchmark` expression; medians and slopes come from the first of the
[runs at `2657d7e604`](#runs-at-2657d7e604). Scientific timing includes complete structural
result consumption through `Hashable`; operation-only profiles exclude that
consumption. Implication shares its input in memory, but consumption visits the
expanded result. `biconditional` now times `nnf` of `p ↔ p`, which builds both
operands, and `nnf` now runs on a ladder with a negated biconditional at each
step. Their rows below come from the earlier benchmarks: `biconditional` built
`p.iff p`, which `QF.iff` then defined as `(p → p) ∧ (p → p)`, on the same
ladder without normalizing it, and `nnf` ran on the ladder without biconditionals. The DAG ladder contains `n+1`
stored nodes and `2*n+1` expanded tree nodes; this is separate from potentially
exponential expansion of arbitrary DAGs.

| Target | Declared model | Parameter range | Median at largest parameter (µs) | Residual slope β |
| --- | --- | --- | ---: | ---: |
| `move` | `n` | 64–2048 | 1264.393 | 0.0081 |
| `swap` | `n` | 64–2048 | 117.365 | -0.0151 |
| `nnf` (earlier benchmark) | `n` | 64–2048 | 279.362 | 0.0109 |
| `evaluateKernel` | `n` | 64–2048 | 7657.872 | -0.0131 |
| `view` | `n` | 64–2048 | 72.351 | 0.0124 |
| `evalBits` | `n` | 65536–2097152 | 330.940 | -0.0314 |
| `ofView` | `n` | 64–2048 | 53.866 | 0.0763 |
| `lift` | `n` | 64–2048 | 730.689 | 0.0158 |
| `renameTerms` | `n * Nat.log2 (n + 1)` | 32–1024 | 281.279 | -0.0858 |
| `validate` | `n` | 64–2048 | 96.023 | -0.0135 |
| `drop` | `n` | 64–2048 | 802.537 | 0.0052 |
| `rename` | `n` | 64–2048 | 1208.227 | 0.0120 |
| `renameArity` | `n` | 64–2048 | 32.440 | -0.0370 |
| `evaluate` | `n` | 64–2048 | 7843.585 | -0.0149 |
| `decodeTerms` | `n * Nat.log2 (n + 1)` | 256–8192 | 2222.112 | -0.0573 |
| `decode` | `n` | 64–2048 | 1267.446 | 0.0159 |
| `evalExponent` | `Nat.log2 (n + 1)` | 256–281474976710656 | 12.323 | -0.0166 |
| `implication` | `n` | 64–2048 | 467.424 | -0.0058 |
| `encode` | `n` | 64–2048 | 542.968 | 0.0136 |
| `equality` | `n` | 64–2048 | 5.289 | -0.0300 |
| `prefixDecode` | `n` | 64–2048 | 78.554 | 0.0126 |
| `evalArity` | `n` | 64–2048 | 2904.331 | 0.1150 |
| `nodes` | `n` | 64–2048 | 26.283 | 0.1462 |
| `polys` | `n` | 64–2048 | 208.733 | 0.0061 |
| `evalTerms` | `n` | 32–1024 | 6797.316 | 0.1905 |
| `prefixEquality` | `n` | 64–2048 | 5.470 | 0.0210 |
| `biconditional` (earlier benchmark) | `n` | 64–2048 | 952.789 | -0.0192 |
| `prefixNodes` | `n` | 64–2048 | 7.494 | 0.0493 |
| `prefixRename` | `n` | 64–2048 | 117.919 | -0.0112 |
| `prefixEncode` | `n` | 64–2048 | 59.313 | 0.0103 |
| `support` | `n` | 64–2048 | 224.845 | 0.0182 |
| `degree` | `n` | 64–2048 | 18.294 | 0.0184 |
| `dag` | `n` | 64–2048 | 51.453 | -0.0098 |
| `supportArity` | `n` | 64–2048 | 64.068 | -0.0207 |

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
run used CPU 2 on `chungus2`, AMD EPYC 9455, x86-64 NixOS, Lean 4.34.0. Timings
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

## Runs at `2657d7e604`

The kernel measured there has five changes:

- bulk term decoding
- `powBySq` evaluation of monomials
- one-pass support
- in-order `lift`/`drop`
- lazy coordinate setup in prenex renaming and validated evaluation

Two clean-checkout runs at `2657d7e604a0cec6018eded04e8b9750bb2baf9d` cover it. Each run leased one automatically selected CPU on the shared dev desktop, with Lean v4.37.0-rc2.

- The [first export](data/hex-real-formula/compiled-p4.jsonl) gives 33 `consistent_with_declared_complexity` verdicts. The remaining one, `evalTerms`, is `inconclusive`, with a maximum per-rung spread of 0.84.
- The [unchanged rerun](data/hex-real-formula/compiled-p4-rerun.jsonl) gives 32 consistent verdicts. Its two inconclusive registrations are `nodes` and `prefixNodes`, with spreads 0.41 and 0.49. `evalTerms` is consistent in the rerun, and `nodes` and `prefixNodes` are consistent in the first run.

No registration fails in both runs. Both runs are retained, and no samples were removed. Commands, CPU, load and source SHA-256s are in the [first context](data/hex-real-formula/compiled-p4.context.json) and the [rerun context](data/hex-real-formula/compiled-p4-rerun.context.json). These are complexity-evidence runs, not paired AB/BA comparisons, so no before/after speedup is inferred.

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

No registration is inconsistent with its declared model in either run at `2657d7e604`;
each inconclusive verdict in one run is consistent in the other. Those runs
predate the current kernel and the current `nnf` and `biconditional`
registrations. Quantifier-free `nnf` keeps each biconditional, but the
measurements do not bound the expansion of a biconditional with a quantified
operand during prenex conversion, which the frontend's formula-node budget
limits, or the expansion of an arbitrary DAG, which remains output-sensitive. The earlier final run carries dirty-checkout
provenance with exact snapshots; the runs at `2657d7e604` are from a clean checkout.
Proof examples build in CI. Neither evidence set substitutes
for the repository's independent review gates.
