# Kernel replay encodings for the univariate `rcf` certificate

Kernel time of the proof of `Certificate.check s c = true` that `rcf` hands to
the kernel, for the existing tactic examples and three scaled families, across
three builds of the library and several proof and literal encodings.

## Setup

- Harness: `scripts/bench/rcf_kernel_replay.py` with the Lean prelude
  `scripts/bench/RcfKernelReplay.lean`, tabulated by
  `scripts/bench/rcf_kernel_replay_table.py`. Each goal is reified and its
  certificate built by the compiled path once; each arm then quotes the
  certificate and runs one fresh `Lean.Kernel.check` of the closed proof term,
  so kernel time is separated from reification and certificate search. Every
  run also checks that the kernel rejects the `= false` statement.
- Corpus: the nine tactic examples of the conformance public contract, the
  root ladder `rootsN` (`∀ x, (x-1)⋯(x-N) = 0 → x ≥ 1`), the atom ladder
  `atomsM` (`x² < 1 ∨ x² ≥ 1 ∨ x² < 2 ∨ … ∨ x² < M`) and the power ladder
  `powD` (`∃ x, x^D = 2`).
- Trees: `base` is `origin/main` at `d765a1080` (HexRCF sources identical to
  `0f6d1a338`); `signs` is `bf1654662` (kernel-reduced signs and Sturm
  variations); `lists` adds coefficient-list identities and `reflBoolTrue`
  (`abe79871c`, and `e13a1a532` with the compiled-only `beqPoly` twin, whose
  kernel terms are the same).
- Host: the shared 192-core cloud desktop (AMD EPYC 9R14), Lean
  `v4.35.0-rc3`, one process pinned to the CPU chosen by
  `scripts/bench/idle_core.py` (CPU 1). Four process blocks with tree order
  alternating `AB`/`BA`; two in-process rounds per arm alternating `AB`/`BA`.
  Every completed sample is retained; ratios are medians of per-block paired
  ratios, with the block range.

```
python3 scripts/bench/rcf_kernel_replay.py --tree base=BASE --tree lists=. \
    --arms decide,refl --rounds 2 --blocks 4 --out ab2.jsonl
python3 scripts/bench/rcf_kernel_replay_table.py ab2.jsonl \
    --columns base:decide,lists:refl --pair base:decide=lists:refl \
    --pair base:decide=base:refl --pair lists:decide=lists:refl
python3 scripts/bench/rcf_kernel_replay.py --tree base=BASE --tree signs=SIGNS \
    --tree lists=. --arms decide,refl,dyadic --rounds 2 --blocks 4 --out abc2.jsonl
```

## Arms

- `decide`: `mkDecideProof` (`of_decide_eq_true` over the `Decidable` instance
  of `check … = true`), the previous production proof.
- `refl`: assign `Lean.reflBoolTrue` as the proof of `check … = true`.
- `mk`, `raw`: certificate polynomials quoted as `DensePoly.mk` array literals,
  or with raw `Int.ofNat`/`Int.negSucc` coefficient literals, instead of the
  default quotation.
- `dyadic`: certificate dyadics quoted as `Dyadic.ofOdd` literals.
- `part:X`: only one conjunct of the checker (carrier, Sturm chain, isolation,
  signs), for attribution.
- `tactic`: the production `Hex.RCF.proveGoal` of the original goal, recording
  its elaboration time as well.

## Encodings compared

1. **Signs and Sturm variations** (`HexRCF/SignAtCheck.lean`, `signs` tree).
   `signAt p x` computes the sign of `p(n/2^k)` by homogenized integer Horner
   on the stored coefficient list, and `varAt chain x` counts sign variations
   with a last-nonzero-sign accumulator. Both are `List.rec`/`Int.rec`/
   `Nat.rec`/`Prod.rec` folds over raw `Int` and `Nat` operations, with
   match-compiled twins for compiled code through `@[csimp]`. They replace
   `dyadicSign (evalDyadic …)` and `sturmVarAt`, which evaluate in `Dyadic`
   arithmetic. `signAt_eq` and `varAt_eq` (`HexRCF/SignAt.lean`) prove them
   equal to the previous functions.
2. **Polynomial identities on coefficient lists** (`HexRCF/CoeffListCheck.lean`,
   `lists` tree). Sturm steps `l·a = q·b − r·c`, the carrier product and
   derivative identities, common-root cofactor and Bézout identities and
   polynomial equalities are computed on raw ascending `List Int` coefficients
   with no trimming, and compared up to trailing zeros, instead of as
   `DensePoly` expressions compared by `DensePoly.beqCoeffs`. `denote_*` lemmas
   and `eq_sound` give soundness.
3. **Proof term**: `reflBoolTrue` against `mkDecideProof`.
4. **Literal forms**: `mk`, `raw` and `dyadic` against the default quotation.

## Results

Median kernel ms; ratios are paired, median (range) over the four blocks.

Before and after (`base` against `lists` at `e13a1a532`, two trees in
adjacent `AB`/`BA` blocks, arms `decide,refl`):

| goal | deg | base decide | lists refl | lists refl / base decide | refl / decide (base) | refl / decide (lists) |
| --- | ---: | ---: | ---: | --- | --- | --- |
| quadratic | 2 | 14.8 | 6.3 | 0.43 (0.42–0.47) | 0.99 (0.97–1.01) | 0.99 (0.90–1.00) |
| witness | 2 | 41.0 | 14.4 | 0.36 (0.32–0.41) | 0.95 (0.86–0.97) | 0.97 (0.95–1.04) |
| odd_nonneg | 3 | 59.6 | 18.3 | 0.31 (0.31–0.31) | 0.98 (0.96–0.98) | 0.98 (0.97–0.99) |
| amgm | 2 | 58.3 | 20.3 | 0.34 (0.34–0.36) | 0.99 (0.96–1.09) | 0.97 (0.97–0.98) |
| quartic | 3 | 107.4 | 29.4 | 0.27 (0.26–0.28) | 1.00 (0.91–1.03) | 0.96 (0.93–0.97) |
| cubic_root | 5 | 206.6 | 51.5 | 0.25 (0.24–0.26) | 0.98 (0.93–0.99) | 0.94 (0.87–0.95) |
| no_root | 2 | 15.2 | 6.3 | 0.41 (0.40–0.42) | 0.99 (0.97–1.35) | 1.00 (0.99–1.00) |
| ioc_root | 3 | 63.1 | 18.1 | 0.29 (0.28–0.29) | 0.96 (0.89–0.97) | 0.97 (0.96–0.98) |
| ioc_bound | 1 | 26.1 | 11.5 | 0.44 (0.43–0.47) | 0.97 (0.96–0.98) | 0.97 (0.95–1.02) |
| roots2 | 2 | 61.3 | 20.4 | 0.33 (0.29–0.34) | 0.95 (0.86–1.00) | 0.93 (0.90–0.98) |
| roots4 | 4 | 160.1 | 42.6 | 0.27 (0.26–0.27) | 1.01 (0.98–1.12) | 0.94 (0.93–1.00) |
| roots6 | 6 | 351.9 | 75.9 | 0.22 (0.21–0.23) | 0.97 (0.96–1.01) | 0.99 (0.98–1.01) |
| roots8 | 8 | 626.3 | 125.0 | 0.20 (0.18–0.20) | 1.00 (0.95–1.05) | 0.96 (0.94–0.99) |
| roots10 | 10 | 1154.9 | 205.3 | 0.18 (0.17–0.19) | 0.98 (0.97–1.00) | 0.97 (0.95–0.98) |
| atoms1 | 2 | 52.6 | 16.9 | 0.32 (0.29–0.37) | 0.98 (0.83–1.02) | 0.97 (0.92–0.99) |
| atoms2 | 4 | 156.2 | 44.2 | 0.28 (0.27–0.29) | 1.00 (0.92–1.05) | 0.97 (0.95–0.99) |
| atoms3 | 6 | 323.9 | 83.9 | 0.25 (0.24–0.30) | 1.00 (0.99–1.02) | 0.96 (0.94–0.99) |
| atoms4 | 8 | 620.5 | 153.1 | 0.25 (0.24–0.27) | 0.98 (0.96–1.03) | 0.98 (0.89–1.02) |
| atoms5 | 10 | 1039.6 | 259.1 | 0.25 (0.24–0.26) | 0.98 (0.98–1.00) | 1.02 (0.91–1.09) |
| pow2 | 2 | 43.7 | 15.6 | 0.35 (0.35–0.37) | 0.98 (0.97–1.13) | 0.96 (0.95–0.96) |
| pow4 | 4 | 63.3 | 17.0 | 0.27 (0.26–0.29) | 0.97 (0.95–1.04) | 0.95 (0.91–0.97) |
| pow8 | 8 | 118.3 | 19.9 | 0.17 (0.17–0.17) | 1.07 (0.96–1.12) | 0.94 (0.88–0.96) |
| pow16 | 16 | 324.7 | 26.7 | 0.08 (0.08–0.09) | 0.98 (0.93–0.99) | 0.92 (0.90–0.93) |
| pow32 | 32 | 1046.3 | 39.6 | 0.04 (0.04–0.04) | 0.95 (0.94–1.00) | 0.92 (0.88–0.98) |

Intermediate step (three trees `base`, `signs`, `lists` at `abe79871c`,
blocks ordered `base, signs, lists` and reversed, arms `decide,refl,dyadic`).
`signs / base` pairs are adjacent in every block; the `lists` columns are
descriptive:

| goal | deg | base decide | signs decide | lists refl | signs / base (decide) | dyadic / refl (lists) |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| quadratic | 2 | 14.6 | 13.6 | 6.3 | 0.93 (0.92–0.95) | 0.99 (0.98–1.00) |
| witness | 2 | 39.8 | 29.6 | 14.5 | 0.74 (0.74–0.78) | 0.96 (0.63–0.97) |
| odd_nonneg | 3 | 60.2 | 49.7 | 18.5 | 0.81 (0.77–0.92) | 0.98 (0.92–0.98) |
| amgm | 2 | 57.2 | 42.6 | 20.3 | 0.75 (0.74–0.75) | 0.99 (0.98–0.99) |
| quartic | 3 | 106.6 | 74.0 | 30.1 | 0.68 (0.63–0.71) | 0.98 (0.96–1.00) |
| cubic_root | 5 | 200.1 | 120.9 | 52.4 | 0.61 (0.60–0.62) | 0.96 (0.77–0.98) |
| no_root | 2 | 15.0 | 13.7 | 6.2 | 0.92 (0.89–0.93) | 1.01 (1.00–1.02) |
| ioc_root | 3 | 63.0 | 40.9 | 18.4 | 0.67 (0.62–0.70) | 0.97 (0.96–0.98) |
| ioc_bound | 1 | 26.6 | 19.1 | 11.6 | 0.73 (0.59–0.74) | 0.92 (0.92–0.94) |
| roots2 | 2 | 60.5 | 44.1 | 20.8 | 0.76 (0.68–0.81) | 0.94 (0.92–1.00) |
| roots4 | 4 | 160.7 | 93.9 | 42.2 | 0.57 (0.55–0.62) | 0.96 (0.94–0.97) |
| roots6 | 6 | 347.7 | 175.1 | 77.0 | 0.49 (0.47–0.52) | 0.98 (0.90–0.99) |
| roots8 | 8 | 638.0 | 287.1 | 127.5 | 0.46 (0.44–0.48) | 0.95 (0.94–1.00) |
| roots10 | 10 | 1102.7 | 460.9 | 201.4 | 0.42 (0.41–0.46) | 1.00 (0.96–1.02) |
| atoms1 | 2 | 49.5 | 36.5 | 17.2 | 0.75 (0.67–0.76) | 0.92 (0.87–1.10) |
| atoms2 | 4 | 151.8 | 102.0 | 45.1 | 0.69 (0.67–0.73) | 0.97 (0.96–1.01) |
| atoms3 | 6 | 325.0 | 195.0 | 86.5 | 0.60 (0.59–0.61) | 0.98 (0.95–1.00) |
| atoms4 | 8 | 625.9 | 332.6 | 149.6 | 0.54 (0.52–0.59) | 0.99 (0.97–1.02) |
| atoms5 | 10 | 1045.7 | 552.3 | 246.3 | 0.52 (0.51–0.52) | 0.98 (0.96–0.99) |
| pow2 | 2 | 42.7 | 31.0 | 15.2 | 0.73 (0.72–0.74) | 0.97 (0.95–0.98) |
| pow4 | 4 | 60.5 | 44.6 | 16.8 | 0.74 (0.71–0.76) | 0.96 (0.86–0.96) |
| pow8 | 8 | 122.5 | 90.4 | 19.8 | 0.71 (0.68–0.77) | 0.97 (0.96–1.05) |
| pow16 | 16 | 307.7 | 244.8 | 26.6 | 0.81 (0.76–0.83) | 0.97 (0.97–0.98) |
| pow32 | 32 | 1043.0 | 804.5 | 39.4 | 0.77 (0.74–0.82) | 0.98 (0.90–0.99) |

In a separate run (`base` against `signs`, arms `decide,refl,mk,raw`, same
schedule) the `mk` arm was 0.97–1.07 times `refl` and the `raw` arm 0.96–1.09
times `refl` (per-goal medians), and `refl` was 0.95–1.04 times `decide` on
`base`.

Attribution (`part:X` arms, two blocks, median kernel ms). The parts overlap
and do not sum to the whole: the carrier check includes the Sturm chain
replay, which is also timed alone.

| goal | tree | carrier | Sturm chain | isolation | signs | whole |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| cubic_root | base | 42.1 | 27.5 | 48.2 | 37.7 | 194.4 |
| cubic_root | lists | 13.4 | 9.0 | 17.5 | 11.2 | 52.6 |
| roots8 | base | 90.7 | 64.9 | 252.0 | 104.4 | 609.8 |
| roots8 | lists | 26.3 | 19.4 | 62.5 | 24.5 | 125.0 |
| atoms4 | base | 96.7 | 59.7 | 197.1 | 60.6 | 590.3 |
| atoms4 | lists | 26.9 | 16.3 | 56.0 | 18.2 | 145.4 |
| pow32 | base | 347.9 | 185.2 | 87.8 | 398.7 | 907.3 |
| pow32 | lists | 17.8 | 8.3 | 14.4 | 12.1 | 41.8 |

End to end (`tactic` arm, `base` against `lists`, two blocks, median ms):

| goal | base kernel | lists kernel | base `proveGoal` | lists `proveGoal` |
| --- | ---: | ---: | ---: | ---: |
| quadratic | 20 | 11 | 72 | 71 |
| witness | 52 | 21 | 50 | 50 |
| quartic | 115 | 41 | 135 | 136 |
| cubic_root | 212 | 64 | 181 | 185 |
| roots4 | 168 | 57 | 157 | 158 |
| roots8 | 638 | 154 | 255 | 254 |
| atoms4 | 597 | 161 | 273 | 271 |
| pow16 | 296 | 42 | 195 | 193 |
| pow32 | 972 | 76 | 417 | 423 |

## Findings

- The two checker encodings account for almost all of the change: kernel
  time falls to 0.25–0.44 times `base` on the nine tactic examples,
  0.18–0.25 at degree ten and 0.04 on `x^32 = 2`. Kernel-reduced signs and
  variations alone give 0.42–0.93 (adjacent pairs); in the same three-tree run
  the coefficient-list identities roughly halve the remaining time
  (descriptive, not adjacent). Every measured component shrinks.
- `reflBoolTrue` against `mkDecideProof`: per-goal medians 0.92–1.07, typically
  2–4% faster. Landed because it is also simpler.
- Literal forms (`mk`, `raw`, `dyadic`) change kernel time by at most a few
  percent, mostly in the noise; none landed.
- After the change `proveGoal` elaboration (reification and certificate
  construction, unchanged) exceeds kernel time on every measured goal;
  profiling `cubic_root` attributes most of it to the reification `simp` and
  `norm_num` calls.
- Prototype single-process measurements on `roots8` (not paired, not retained)
  were consistent with these choices: per endpoint, `List.rec` variations were
  about 5.7 times faster than `sturmVarAt` and about 1.5 times faster than the
  match-compiled twin; the Sturm step identities took 54 ms with
  `DensePoly.beqCoeffs`, 35 ms comparing `DensePoly` results as lists and
  18 ms on raw coefficient lists.
