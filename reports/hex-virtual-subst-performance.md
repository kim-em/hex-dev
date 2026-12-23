# HexVirtualSubst performance

Phase 4 evidence for the compiled track of HexVirtualSubst: one scientific run of every
`hexvirtualsubst_bench` registration (run 1), a changed run after correcting three models
(run 2), the arithmetic-axis ladders and a same-work control of `roots` (run 3), a changed run
after correcting two more models (run 4) and one more (run 5), a rerun of the `decide` ladders
and compare group after #12425 (run 6), `decideCertified` after its model correction (run 7), the two `compare` groups the SPEC names, a paired
AB/BA measurement of #12321, the SPEC's axis observations, a descriptive Redlog comparison, and
the attribution of the registrations that grew faster than their models. Observed state
on a shared host; normative claims stay in `HexVirtualSubst/SPEC/hex-virtual-subst.md` and the
comments beside each registration in `bench/HexVirtualSubst/Bench.lean`.

## Runs and commands

All runs used the shared development host. The host name is recorded as `dev-desktop`
(`LEAN_BENCH_HOST`), each measured process was pinned to one CPU chosen by
`scripts/bench/idle_core.py`, and each ran under a 32G memory scope. Runs 1 and 2 (including
the compare groups) had up to four pinned measurements running at once, on distinct CPUs. The
#12321 AB/BA pair and every later measurement ran one measured process at a time. Host load is context, not a filter: no completed sample
was discarded and nothing was rerun to obtain a cleaner reading.

| run | commit | registrations | 1-min load | files |
|---|---|---|---|---|
| 1 | `39b8206b72` | all 53 | 65.7–82.5 | `reports/data/hex-virtual-subst-bench/run1-*` |
| 2 | `1fc052c9dd` | `qeChain`, `qeBlocks`, `decideReflect` after their model correction | 77.7–90.9 | `run2-*` |
| 2 | `1fc052c9dd` | `compare` groups `decide` and `refute` | 98.7–100.2 | `run2-compare-*`, `run2-compare.txt` |
| 3 | `1679b63823` | `rootsHash`, the same-work control of `roots` | 36.2–37.6 | `run3-rootsHash.*` |
| 3 | `46d42ebae3` | `bitsNormalize`, `arityNormalize`, `denseNormalize`, `bitsReplay`, `arityReplay`, `denseReplay` | 31.6–38.0 | `run3-*` |
| 3 | `46d42ebae3`, `57a8ea2064` | `dense`, `denseReplay`, `denseAfterElim` at `k = 256`, alternating | 29.7–38.0 | `dense-replay/` |
| 4 | `b7439300d5` | `checkRefuteChain`, `proveForallChain` after their model correction | 38.8 | `run4-*` |
| 4 | `34d766acd8` | `denseAfterElim`, full schedule | 43.1 | `run4-denseAfterElim.*` |
| 5 | `fbc2ca7d91` | `refuteProduced` after its model correction; `residualRefusal` | 34.8–37.7 | `run5-*` |
| 6 | `47f821e039` | `decideCert`, `decideCertified` and the `decide` compare group, after #12425 | 28.0–29.9 | `run6-*`, `run6-compare.txt` |
| 7 | `460b2c5ea5` with the `decideCertified` model correction | `decideCertified` after its model correction | 37.5 | `run7-*` |
| A/B | arms below | `qeChain`, `qeInner`, `qeBlocks`, `decideReflect`, `decideCertified`, `produceRefuteChain` | 72–80 | `abba/` |
| A/B | `28b9234f89` against #12295 | `produceRefuteChain` | 101–104, 16–18 | `reports/data/hex-virtual-subst-refute-lazy/` |

Commands, from the repository root of a built tree:

```
lake build hexvirtualsubst_bench
.lake/build/bin/hexvirtualsubst_bench verify
reports/data/hex-virtual-subst-bench/run.sh run1 <all 53 names>
reports/data/hex-virtual-subst-bench/run.sh run2 qeChain qeBlocks decideReflect
reports/data/hex-virtual-subst-bench/run.sh run6 decideCert decideCertified
reports/data/hex-virtual-subst-bench/run.sh run7 decideCertified
LEAN_BENCH_HOST=dev-desktop taskset -c <cpu> .lake/build/bin/hexvirtualsubst_bench compare \
  Hex.VirtualSubst.Bench.decideReflect Hex.VirtualSubst.Bench.decideCertified --export-file <base>.jsonl
LEAN_BENCH_HOST=dev-desktop taskset -c <cpu> .lake/build/bin/hexvirtualsubst_bench compare \
  Hex.VirtualSubst.Bench.refuteProduced Hex.VirtualSubst.Bench.refutePsatz --export-file <base>.jsonl
```

Each `run.sh` record has a `.jsonl` export, the console `.log` and a `.context.json` with the
commit, CPU, load before and after, and SHA-256 of the bench, library sources, toolchain,
manifest and driver. `verify` passed all 53 registrations at both commits. The commit ids
name this branch's commits when each run was made; the branch has since been rebased, so they
identify the measured state only through those SHA-256 records. Run 6 was made after the
rebase onto #12425's commits.

## Run 1 verdicts and dispositions

`β` is lean-bench's log-log slope of the ratio to the model. Local exponents quoted below
are `log(t₂/t₁)/log(k₂/k₁)` between adjacent rungs of the retained medians, against the
model's own local exponent.

| registration | model | k | verdict | β | disposition |
|---|---|---|---|---|---|
| `alternating` | `k` | 256–4096 | consistent | -0.001 | Consistent. |
| `arity` | `k` | 16–4096 | consistent | -0.035 | Consistent. |
| `batch` | `k * k` | 32–512 | consistent | +0.096 | Consistent. |
| `bits` | `k * k` | 1024–65536 | inconclusive | -0.812 | Upper bound from the source: a bounded number of products `t.2 * u.2` (`HexMvPoly/Kernel.lean:202`, `mulTermImpl`) and comparisons of `O(k)`-bit integers, each at most schoolbook `O(k²)` bit operations; faster satisfies it. Local exponents 0.82 to 1.44. |
| `candidates` | `k * Nat.log2 (k + 1)` | 256–4096 | inconclusive | -0.159 | Faster than the model, which satisfies it as an upper bound. Work counts (probe `probes/disp.out.txt`, modules at `fc9e63503e`): `k + 1` atoms, one restricting equation read once, `k + 1` ranked candidates at every rung, so the `Θ(k)` passes the model counts are as stated; the sort's `k log k` is not separately counted. Local exponents 0.92 to 1.12 against the model's 1.13 to 1.17. |
| `checkRefuteChain` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.319 | Model error, corrected: the certificate (`prepRefuteCert`) is two nodes at every `k`, an exact `elim` with one test point and one leaf (probe `probes/disp.out.txt` and `probes/pts.out.txt`, modules at `fc9e63503e` and `b7439300d5`), not the chain of splits the run 1 comment derived `k log k` from. The work is the `Θ(k)` validity, `nnf` and `expand` passes and one substitution into the `4k + 3`-node input; the model is now `k` (`b7439300d5`), and run 4 is consistent with it (β −0.044). |
| `coefficients` | `k` | 256–4096 | consistent | +0.000 | Consistent. |
| `decideCert` | `k ^ 3` | 4–64 | inconclusive | -1.159 | Model error, diagnosed below: the producer's `simplify` reverses each chain, so every replay check above one polynomial runs a sign table of `3^d` rows, capped at `3^10`. Faster than the model beyond `k = 10` because that cost then stops growing.  Run 6, with #12425's order-keeping `simplify`: inconclusive, β −0.618, medians 52.0 µs to 24.3 ms (24.3 against 29.9 ms at `k = 64`), local exponents 1.73, 2.11, 2.40, 2.63, rising toward 3. Finite range, as for `qeInner`: the model's per-step terms, a constant, `Θ(b)` and `Θ(b²)` for a step with `b` coordinates, summed over the `k` steps and fitted with nonnegative coefficients on `k = 4, 16, 64`, predict the held-out rungs within 2% (175.8 and 3 915 µs against 172.9 and 3 943 µs at 8 and 32); under that fit the `b²` term is 42% of the time at `k = 16` and 76% at 64. |
| `decideCertified` | `k ^ 3` | 4–64 | inconclusive | -1.112 | As `decideCert`, whose checker it contains, and the producer runs the same sign tables when it checks its own simplified outputs.  Run 6: inconclusive, β −0.677, medians 157 µs to 68.9 ms (8.36 to 2.35 ms at `k = 16`), local exponents 1.79, 2.11, 2.27, 2.60. Model error, corrected: the producer's simplification deduplicates each node's `O(b)` children with `O(b log b)` comparisons of `O(b)` cost (`Formula.dedup`), which the `k³` derivation omitted; the model is now `k³ log k`, and run 7 measures it: inconclusive, β −0.991, medians 153 µs to 67.3 ms, local exponents 1.76, 2.10, 2.33, 2.60. Finite range: a constant, `Θ(b)` and `Θ(b² log₂(b + 1))` per step, summed and fitted with nonnegative coefficients on `k = 4, 16, 64`, predict the held-out rungs within 4% (537 and 11 011 µs against 515 and 11 114 µs at 8 and 32); the `b² log b` term is 21% of the fitted time at `k = 16` and 62% at 64; the fit's terms lump the replay's `Θ(b²)` with the deduplication, so these shares do not isolate the deduplication. |
| `decideReflect` | `k ^ 4` | 4–64 | inconclusive | -1.594 | As `qeChain`; corrected, see run 2. |
| `dense` | `k * k` | 4–256 | consistent | +0.130 | Consistent over `k = 4…256`; the `k = 1024` rung hit the 4 s cap in all three trials. Operand growth, see below: the excess at 64→256 (local exponent 2.71) and the cap. |
| `distinct` | `k * Nat.log2 (k + 1)` | 256–4096 | consistent | +0.013 | Consistent. |
| `doubleRoots` | `k * k` | 16–256 | consistent | -0.047 | Consistent. |
| `elim` | `k * k` | 8–128 | consistent | +0.017 | Consistent. |
| `elimOut` | `k * k` | 4–32 | consistent | +0.055 | Consistent. |
| `equations` | `k` | 256–4096 | consistent | -0.043 | Consistent. |
| `growing` | `k * Nat.log2 (k + 1)` | 256–4096 | consistent | -0.128 | Consistent. |
| `growingLeft` | `k * Nat.log2 (k + 1)` | 256–4096 | consistent | -0.116 | Consistent. |
| `guards` | `k` | 256–4096 | consistent | +0.103 | Consistent. |
| `iffs` | `k` | 256–4096 | consistent | +0.007 | Consistent. |
| `literals` | `k * Nat.log2 (k + 1)` | 256–4096 | consistent | -0.055 | Consistent. |
| `neProducts` | `k` | 1–4096 | inconclusive | -0.207 | Threshold in the source: below five products each product computes the square, above four it is computed once (adjacent comment), so `k = 16` costs less than `k = 4`. Elsewhere 0.91 to 1.02 against 1. |
| `others` | `k` | 256–4096 | consistent | +0.052 | Consistent. |
| `paramDegree` | `1` | 1–65536 | consistent | -0.005 | Consistent. |
| `pivots` | `k` | 256–4096 | consistent | -0.003 | Consistent. |
| `points` | `k` | 16–256 | consistent | +0.014 | Consistent. |
| `powers` | `k * k` | 1024–16384 | inconclusive | -0.747 | Upper bound from the source: `Gauss.capPowSq` (`HexVirtualSubst/Gauss.lean:858`) makes `O(log k)` steps of one division and at most two multiplications on `Nat`s of at most `k + 1` bits, each at most schoolbook `O(k²)`; faster satisfies it. Local exponents 0.34 to 1.46. |
| `prodZero` | `1` | 1–16384 | consistent | +0.005 | Consistent. |
| `produceChain` | `k * Nat.log2 (k + 1)` | 1–2048 | inconclusive | -0.173 | Consistent with the model as an upper bound. Work counts (probe `probes/disp.out.txt`, modules at `fc9e63503e`): the produced refutation has `2k + 1` nodes, `k` splits and `k + 1` leaves each naming one conjunct, so `Θ(k)` steps of at most `O(log k)` each. Local exponents 1.09 to 1.32 against 1.14 to 1.50; the last interval (1.13 against 1.14) meets the model. |
| `produceRefuteChain` | `k ^ 4` | 4–64 | inconclusive | -0.600 | Inconclusive against `k⁴`, explained: local exponents rise 2.42, 2.93, 3.47, 3.77 toward 4, the `Θ(k³)` work of the elimination and constant closing work dominating at small `k`. The `Θ(k⁴)` cost is the eager `feasible` filter that #12321 removed from `Kernel.qe`; #12295 tracks the same change here. Its size is predicted from source work in the section below. Since fixed (#12295): the model is `k³ log k`, and the paired measurement in that section is about 13× faster at `k = 64`. |
| `proveForallChain` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.321 | Model error, corrected as for `checkRefuteChain` (same two-node certificate): the model is now `k`, and run 4 is consistent with it (β −0.045). |
| `psatzChain` | `k * Nat.log2 (k + 1)` | 1–2048 | inconclusive | -0.174 | As `produceChain`: the Positivstellensatz producer's refutation has the same `2k + 1` nodes and `k + 1` one-conjunct leaves (probe `probes/disp.out.txt`, modules at `fc9e63503e`). Local exponents 1.10 to 1.30 against 1.14 to 1.50. |
| `psatzCount` | `1` | 1–65536 | consistent | -0.001 | Consistent. |
| `psatzMonomials` | `k * k` | 1–1024 | consistent | -0.061 | Consistent. |
| `psatzProducts` | `k * Nat.log2 (k + 1)` | 4–1024 | consistent | -0.145 | Consistent. |
| `psatzSolve` | `k * k` | 2–256 | inconclusive | -0.213 | Consistent with `k²` once like trials are compared: the trials are bimodal by about 2× from `k = 8` on (spreads 53% to 118%), and 128→256 grows 4.02× from the lowest trial to the lowest and 3.96× from the highest to the highest. The median ratio, 1.84×, pairs a high trial at 128 with a low one at 256. The bimodality itself is not explained. |
| `psatzSplit` | `1` | 1–4096 | consistent | -0.002 | Consistent. |
| `psatzSupport` | `k * k` | 4–256 | inconclusive | -0.249 | Consistent with `Θ(k²)` once the per-term work is counted. Work counts (probe `probes/disp.out.txt`, modules at `fc9e63503e`): `k` terms with `k²` exponent entries in all and a support of `k` coordinates, so the pass reads `k²` entries plus `k` per-term steps; the linear part explains the local exponents rising 1.25, 1.62, 1.88, 1.92 toward 2. |
| `publicElim` | `k * k` | 1–128 | inconclusive | +0.168 | As `roots`, on the same input. |
| `qeBlocks` | `k ^ 4` | 4–64 | inconclusive | -1.564 | As `qeChain`; corrected, see run 2. |
| `qeChain` | `k ^ 4` | 4–64 | inconclusive | -1.580 | Run 1 against the stale `k⁴` model, which modelled the eager filter removed by #12321. The model is corrected from the source (adjacent comment); see run 2. |
| `qeInner` | `k ^ 3` | 4–64 | inconclusive | -0.629 | Finite range: local exponents rise 1.75, 2.06, 2.34, 2.72 toward 3; per-step `Θ(b)` and constant work dominates at small `b`. |
| `refusal` | `1` | 1–65536 | consistent | -0.002 | Consistent. |
| `refuteChain` | `k * Nat.log2 (k + 1)` | 4–16384 | consistent | -0.044 | Consistent. |
| `refuteProduced` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.312 | Model error, corrected: the produced trace is two nodes at every `k`, an exact `elim` with one test point and one leaf (SPEC axes section; `probes/axes.out.txt`, `probes/pts.out.txt`), so producing and checking it is `Θ(k)`, not the `k log k` of a chain of splits. The model is now `k` (`fbc2ca7d91`), and run 5 is consistent with it (β −0.039). |
| `refutePsatz` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.210 | Consistent with the model's `k log k` as an upper bound. Work counts (SPEC axes section, probe at `ab6f248b19`): the Positivstellensatz trace has `2k + 1` nodes and `k + 1` leaves, each naming one conjunct, so the checker's `2k + 1` steps of `O(log k)` each give `Θ(k log k)`. Local exponents 1.00, then 1.10 to 1.12 against the model's 1.14 to 1.19. |
| `repeated` | `k` | 64–1024 | consistent | -0.079 | Consistent. |
| `replay` | `k` | 256–4096 | consistent | -0.002 | Consistent. |
| `roots` | `k * k` | 1–128 | inconclusive | +0.168 | Operation count verified; timing excess attributed to the output's working set (section below). |
| `rows` | `k * Nat.log2 (k + 1)` | 256–4096 | consistent | -0.085 | Consistent. |
| `substitute` | `k` | 256–4096 | consistent | +0.012 | Consistent. |
| `table` | `3 ^ k` | 5–9 | consistent | — | Consistent. |
| `words` | `1` | 256–4096 | consistent | +0.003 | Consistent. |

## Run 2: corrected models of ranked elimination

`qeChain`, `qeBlocks` and `decideReflect` were declared `k⁴` from the eager `feasible` filter
over every candidate of a step. #12321 made `Kernel.qe` test a candidate only when the loop
reaches it, so a step whose first ranked candidate succeeds pays one test. Rederived from the
source (adjacent comment), a step with `b` coordinates costs `Θ(b²)` for validity,
normalization, degrees, the one `feasible` test and the elimination, plus `O(b² log b)` for
`ListPoly.distinct`: `O(k³ log k)` in all. The run 1 verdicts against `k⁴` are kept above.

| registration | k = 4 | 8 | 16 | 32 | 64 | local exponents | verdict |
|---|---|---|---|---|---|---|---|
| `qeChain` | 0.065 ms | 0.223 ms | 0.949 ms | 5.00 ms | 33.2 ms | 1.77, 2.09, 2.40, 2.73 | inconclusive, β = −0.926 |
| `qeBlocks` | 0.063 ms | 0.219 ms | 0.936 ms | 4.77 ms | 33.4 ms | 1.80, 2.10, 2.35, 2.81 | inconclusive, β = −0.921 |
| `decideReflect` | 0.066 ms | 0.218 ms | 0.924 ms | 4.67 ms | 30.2 ms | 1.72, 2.08, 2.34, 2.69 | inconclusive, β = −0.965 |

Disposition: finite range. The local exponents rise toward the model's 3.2 to 3.4 as they do
for `qeInner` (1.75, 2.06, 2.34, 2.72 against 3), which runs the same eliminations without
ranking. `qeChain` stays 31% to 44% above run 1's `qeInner` at every rung (k = 4 to 64), a gap that
widens slowly, so ranking adds lower-order work here, and per-step `Θ(b)` and constant work
dominates at these block sizes.
No rerun was made.

Attribution of the shortfall (the last attribution round; `probes/`, `profiles/`). `qeChain`
grows 510× from `k = 4` to 64 against 12 288× for `k³ log k`. The model's own per-step terms, a
constant, `Θ(b)` and `Θ(b² log b)` for a step with `b` coordinates left, summed over the `k`
steps and fitted with nonnegative coefficients on `k = 4, 16, 64`, predict the held-out rungs
within 1% for `qeChain` (224.9 and 5 032 µs against 222.6 and 4 998 µs at 8 and 32) and 5% for
`qeBlocks` (219.8 and 5 019 µs against 218.9 and 4 771 µs). Under that fit the `b² log b`
term's share rises from 27% of the time at `k = 16` to 70% at 64, so the asymptotic term is not
yet dominant over the range. A user-space profile of `qeChain` (`profiles/qeChain-{16,64}.txt`,
the whole process, child spawns and start-up included) shows the direction but not that size:
the phases whose work per step grows as `b²` (slot assignment's hash lookups on exponent vectors
in `Kernel.slotted`, deduplication, list indexing and `ListPoly` comparison) grow from 8.3% to
23.4% of the samples, start-up is 13.1% and 11.2%, and allocation and reference counting 28.6%
and 24.6%. The largest quadratic phase at 64 is slot assignment, not the `ListPoly.distinct`
sort the model names as its leading term (2.4%). Open observation: the per-step terms account
for the shortfall by the fit, the profile confirms that the higher-order phases are still a
minority at `k = 64`, and the profile shares do not reproduce the fitted 70%.

## #12321: lazy feasibility in `Kernel.qe`, paired AB/BA

Arm A is `8594126ce1` with #12321 reverted (`b8072b9157`); arm B is `8594126ce1`, main
`8f24b89880` with these ladders. The arms differ only in `HexVirtualSubst/Elim.lean`. One CPU
(2) chosen by `idle_core.py`, round 1 in order A, B and round 2 in order B, A, three trials per
rung, `--param-schedule doubling --param-floor 16` with ceiling 128 (64 for
`produceRefuteChain`); 1-min load 72–80 while another build ran on the host. Every run exited
0 and is retained in `abba/` (`run_ab.sh`, `runs.txt` and the eight exports, whose host field
was replaced by `dev-desktop`). Medians in ms, rounds 1 and 2:

| registration | k | A | B | A/B |
|---|---|---|---|---|
| `qeChain` | 16 | 2.72, 2.72 | 0.867, 0.871 | 3.1 |
| | 32 | 29.8, 29.0 | 4.47, 4.49 | 6.5–6.7 |
| | 64 | 394, 394 | 30.4, 30.4 | 13.0 |
| | 128 | cap (4 s) | 222, 223 | — |
| `qeBlocks` | 16 / 32 / 64 | 2.73 / 29.3 / 392 | 0.85 / 4.49 / 30.7 | 3.2 / 6.5 / 12.8 |
| `decideReflect` | 16 / 32 / 64 | 2.70 / 29.0 / 393 | 0.87 / 4.49 / 30.4 | 3.1 / 6.4 / 12.9 |
| `qeInner` | 16 / 32 / 64 / 128 | 0.70 / 3.48 / 23.1 / 165 | 0.69 / 3.47 / 23.1 / 166 | 0.99–1.01 |
| `decideCertified` | 16 / 32 / 64 / 128 | 8.24 / 17.7 / 75–76 / 468 | 8.4–8.5 / 17.8 / 76–77 / 470–472 | 0.97–1.00 |
| `produceRefuteChain` | 16 / 32 / 64 | 2.62 / 28.9 / 389 | 2.61 / 28.9 / 393–394 | 0.99–1.01 |

Arm A grows about 13.5× per doubling at 32→64 (local exponent 3.75), arm B 7.3× at 64→128
(2.87). The registrations without ranking (`qeInner`, `decideCertified`) and
`produceRefuteChain`, whose `produceRefute` keeps the eager filter, do not move. Result hashes
agree between the arms on all 20 shared (registration, `k`) rows; the only unmatched rows are
the `k = 128` rungs arm A did not reach.

## `roots` and `publicElim`: operation count and working set

Both grew faster than their `k²` models in run 1: local exponents 2.47 and 2.21 (`roots`) and
2.46 and 2.18 (`publicElim`) over 32→64→128, after 1.58 (`roots`) and 2.17 (`publicElim`) at 1→2 and 2.0 to 2.1 from 2 to 32. Additional
lower-order work cannot raise an exponent, so the model was checked against counted work.

Counting the output of `Kernel.disjuncts` on `prepRoots k` (a scratch program against the run's
modules):

| k | test points | output nodes | nodes / k² | terms / k² |
|---|---|---|---|---|
| 8 | 49 | 9 687 | 151.4 | 334.8 |
| 16 | 97 | 40 687 | 158.9 | 354.3 |
| 32 | 193 | 166 623 | 162.7 | 364.2 |
| 64 | 385 | 674 239 | 164.6 | 369.1 |
| 128 | 769 | 2 712 447 | 165.6 | 371.5 |

The points are `6k + 1` and the output is `Θ(k²)`, so the model's operation count holds. The
time per output node is 169 ns at `k = 32`, 232 ns at 64 and 266 ns at 128 (run 1 medians
28.1, 156 and 723 ms). Peak RSS above the 72 MB baseline is 7 MB at `k = 32`, 33 MB at 64
and 145 MB at 128. A user-space CPU profile (`perf record -e cpu-clock:u`) at `k = 32` and
`k = 128` (single observations, not retained) puts the polynomial arithmetic of the signs at 19.6% and 25.1%, allocation and
freeing at 33.6% and 42.7%, and the result hash, a single pass over the output, at 9.8% and
16.4%; the remainder at `k = 32` is mostly process start-up. The ratio of memory management
to arithmetic is unchanged (1.71, 1.70), and the hash's share grows, while the work of both is
`Θ(k²)`. The per-unit cost of the phases grows with the output's size; no phase does more work than the
count. That the growth comes from cache capacity specifically is not shown.

Same-work control (run 3, `rootsHash`, commit `1679b63823`): the timed function is only the
result hash, over the `roots` output computed once as preparation and kept resident, so every
call does the same `Θ(k²)` visits with no sign computations and no allocation. It also grows faster than
`k²`: medians 3.37, 22.8 and 132 ms at `k = 32`, 64 and 128 (local exponents 2.76 and 2.53;
lean-bench `β = +0.403`; a single run, whose verdict is inconclusive), which is 20, 34 and 49 ns per output node. A walk whose
operation count is fixed by the counts above, and which allocates nothing, therefore shows the
same growth in per-node cost with the output's size, which supports the working-set explanation. At `k = 128` the hash is
18% of the `roots` median (132 of 723 ms), in line with the profile's 16.4%.

Disposition: the `k²` claim is an operation count, confirmed by the counts. The timing excess
is per-node memory cost on outputs of 30 MB and more, which the count does not price; it is
stated beside both registrations and here. `publicElim` runs the public `eliminate` on the same
input and folds the same disjunction, with the same counts and RSS (peak 222,972 KiB for `roots` and 223,220 KiB for `publicElim` at 128).

## Compare groups

Both groups the SPEC names report `agreement: all functions agree on common params`.

| group | k = 4 | 64 | 512 | 2048 |
|---|---|---|---|---|
| `refuteProduced` | 8.73 µs | 96.9 µs | 885 µs | 3.39 ms |
| `refutePsatz` | 7.44 µs | 117 µs | 1.17 ms | 5.53 ms |

| group | k = 4 | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|
| `decideReflect` | 65.8 µs | 210 µs | 977 µs | 5.01 ms | 33.9 ms |
| `decideCertified` | 178 µs | 1.30 ms | 8.82 ms | 18.9 ms | 81.2 ms |
| `decideReflect`, run 6 | 60.2 µs | 201 µs | 867 µs | 4.53 ms | 30.4 ms |
| `decideCertified`, run 6 | 155 µs | 520 µs | 2.28 ms | 11.4 ms | 68.8 ms |

Since #12321, reflection is faster than producing and checking a certificate on these chains;
before it, reflection was the slower route from `k = 32` (A/B table). In run 2 the margin was
2.4× at `k = 64` to 9.0× at 16, the mid-ladder gap being the sign tables diagnosed below. In run 6, after #12425, it is 2.3× to
2.6×.

## SPEC axes: points, sizes and traces

The SPEC's Phase 4 table asks for observations beside the timings. A scratch program against
the run's modules (`HexVirtualSubst.Bench` at `ab6f248b19`; counts only, no timing) records
them on the ladders' own inputs.

Atoms (generated test points of `Kernel.elimSet`, active ones whose substituted disjunct does
not fold to `false`, and the nodes of `Kernel.elim`'s output):

| ladder | k | generated | active | output nodes |
|---|---|---|---|---|
| `elim` (`prepAffine`) | 1 / 4 / 16 / 64 | 3 / 9 / 33 / 129 | 1 / 4 / 16 / 64 | 1 |
| quadratic (`prepQuadratic`) | 1 / 4 / 16 / 64 | 7 / 25 / 97 / 385 | 7 / 19 / 67 / 259 | 29 / 289 / 1 321 / 5 449 |
| `roots` (symbolic leading coefficients) | 1 / 4 / 16 / 64 | 7 / 25 / 97 / 385 | 4 / 19 / 73 / 289 | 39 / 2 135 / 36 399 / 581 823 |
| `repeated` (four distinct boundaries) | 4 / 16 / 64 / 256 | 9 | 4 / 0 / 0 / 0 | 1 |
| `doubleRoots` (repeated roots) | 1 / 4 / 16 / 64 | 3 / 9 / 33 / 129 | 2 / 5 / 17 / 65 | 1 |

Generated points are `2k + 1` for affine and double-root boundaries and `6k + 1` with
symbolic leading coefficients, the counts the models use; `repeated` stays at nine. The
`roots` output is `Θ(k²)` (142k² at `k = 64`), the affine and double-root outputs fold to a
constant, and `repeated` is unsatisfiable from `k = 16`, so no point stays active.

Variables (the reference producer's proposals for the `qeChain` and `qeBlocks` inputs, nodes
and terms, innermost elimination first; each step's input is the previous step's output):

| ladder | k | matrix | per-step outputs |
|---|---|---|---|
| chain | 4 | (11, 9) | (7, 7), (5, 5), (3, 3), (1, 0) |
| chain | 16 | (35, 33) | (31, 31), (29, 29), …, (3, 3), (1, 0): two nodes and two terms fewer per step |
| blocks | 4 | (9, 8) | (5, 6), (3, 4), (1, 2), (1, 0) |
| blocks | 16 | (33, 32) | (29, 30), (27, 28), …, (1, 2), (1, 0): two nodes and two terms fewer per step |

The ranked `Kernel.qe` runs, observed per step through `qeAuxM`'s `note`
(`probes/axes2.out.txt`), eliminate `x_{k-1}` first and leave the same sizes at every step as the
producer's proposals at `k = 4` and 16. Each elimination of the chain and block ladders shrinks the formula by a constant, so a step
with `b` coordinates left sees `Θ(b)` atoms, as the ranked-elimination models assume; `Kernel.qe`
returns a one-node output on both.

Degree growth. `paramDegree` times the successful elimination whose output is the condition
`y²ᵏ + yᵏ = 0`, and `residualRefusal` (run 5, `fbc2ca7d91`) times the later refusal on that
generated condition: `Kernel.elim 0` declines it with `degreeExceeded` at degree `2k`
(`probes/resid.out.txt`; at `k = 1` the residual is quadratic and is eliminated, so the ladder
starts at 2). It is consistent with its `Θ(1)` model (β 0.000, trials 303 to 311 ns, rung medians 307.8 to 310.4 ns, over `k = 2` to
65 536), as is the synthetic `refusal` on an input atom of degree `k + 3`.

Boolean structure. The Boolean ladders' inputs are trees without repeated subformulas apart
from the `⊤` and atom leaves (`growing` and `growingLeft`: 257 tree and 194 DAG nodes at
`k = 64`; `alternating`: 129 and 129), and their simplified outputs have equal tree and DAG
counts (129). Sharing matters in two places. The `↔`-free expansion of `iffs` has
`2^(k+3) − 7` tree nodes (2 041 at `k = 8`, 524 281 at 16) but `4k + 3` DAG nodes on the built
expansion (19, 35 and 51 at `k = 4`, 8 and 12; `probes/axes2.out.txt`),
which is why `Kernel.decideTree` decides `↔` without expanding it. The `roots` output, joined into
one disjunction, has about half as many DAG nodes as tree nodes (20 373 of 40 783 at `k = 16`,
82 733 of 166 815 at 32; `probes/axes2.out.txt`): each atom recurs under several test points. The kernel's `Formula` is a tree, so the work counts
and models above use tree nodes, as the SPEC requires for the expanded bound.

Arithmetic (run 3): normalization and polynomial replay, on the `bits`, `arity` and `dense`
ladders. `…Normalize` normalizes the polynomials of the input and of the substituted disjuncts,
each written twice in reverse order. On `bits` that is 2 polynomials and 10 terms with
coefficients of up to `k` bits; on `arity`, 3 polynomials and 14 terms over exponent vectors of
length `k + 1` or `k`; on `dense`, 37 polynomials with 644, 2 900, 11 924 and 48 020 terms at
`k = 4, 16, 64, 256`, whose largest coefficient has 16, 26, 36 and 46 bits, crossing Lean's
small-`Int` range between 16 and 64 (`probes/norm-sizes.out.txt`). `…Replay` checks the exact
output as a proposal (`Kernel.checkElim`). A probe (`probes/replay-path.out.txt`) finds the
proposal equal to the replayed elimination at every rung, so `checkElim` accepts on its
equality test and never builds a sign table. That path and `checkElim`'s code are the same
with and without #12425, which changes only the producer's simplification.

| registration | model | params | verdict | medians | disposition |
|---|---|---|---|---|---|
| `bitsNormalize` | `k` | 1024–65536 | inconclusive (β −0.599) | 1.92, 2.23, 4.01, 10.1 µs | A per-call constant dominates the lower rungs: `c₀ + c₁k` through the top two rungs (`c₀` ≈ 1.98 µs, `c₁` ≈ 1.24·10⁻⁴ µs per bit) predicts 2.11 and 2.49 µs at 1024 and 4096, where 1.92 and 2.23 µs were observed (within 12%). A profile at 1024 (`profiles/bitsNormalize-1024.txt`) puts the size-proportional GMP addition and copying at about 3% of the samples and the allocation and freeing of the results' GMP integers and list cells at about 25%, a cost per term independent of `k`. Not claimed consistent. |
| `arityNormalize` | `k` | 16–4096 | consistent (β −0.022) | 1.08 µs … 188 µs | Consistent. |
| `denseNormalize` | `k * Nat.log2 (k + 1)` | 4–256 | consistent (β −0.054) | 42.5 µs, 288 µs, 1.65 ms, 8.62 ms | Consistent, with the coefficient growth unpriced as stated. |
| `bitsReplay` | `k * k` | 1024–65536 | inconclusive (β −0.805) | 49.4 µs, 160 µs, 928 µs, 6.89 ms | Faster than the upper bound, which satisfies it; within 4% of run 1's `bits` at every rung, so the replay costs the elimination. |
| `arityReplay` | `k` | 16–4096 | consistent (β −0.041) | 17.9 µs … 2.69 ms | Consistent; within 1% to 6% of run 1's `arity`. |
| `denseAfterElim` | `k * k` | 4–256 | inconclusive (β +0.220) | 147 µs, 1.43 ms, 26.2 ms, 1.58 s (run 4) | The control below, on its full schedule: within 9% of `denseReplay` at every rung, so the same attribution applies. |
| `denseReplay` | `k * k` | 4–256 | inconclusive (β +0.212) | 161 µs, 1.50 ms, 26.3 ms, 1.70 s | Matches run 1's `dense` to `k = 64` (13%, 5% and 9% above), but is 1.7× it at 256; attributed below. |

`denseReplay` at `k = 256`. Replay does `dense`'s work plus an `admissible` check and an
equality test on a 69-node output (`Kernel.elimQuant .existsReal` is `Kernel.elim`), and a
user-space profile pair at 256 (single observations, not retained; `profiles/dense-256.txt` is a
later profile of `dense` alone) shows the same functions in both, with allocation rising from 20.5% to
25.4% and `List.lengthTR` from 14.3% to 20.3% of the samples. Its preparation differs:
it runs the elimination once before timing and keeps the output. The control `denseAfterElim`
times exactly `dense`'s elimination after that same preparation. In one alternating schedule
(`dense`, `denseAfterElim`, `denseReplay`, then reversed; CPU 1; `dense-replay/c*`), the medians
are 1.22 and 1.00 s for `dense`, 1.76 and 1.58 s for `denseAfterElim`, and 1.58 and 1.58 s for
`denseReplay`; an earlier pair (`dense-replay/r*`, CPU 3) gave 0.96 and 0.92 s against 1.71 and
1.59 s. The same work costs about the same after that preparation whether or not it is a replay
(within 11% in each round), which supports the hypothesis that the excess comes from the heap state the preparation leaves
(fragmentation), not from `checkElim`; the replay itself costs the elimination. The first
`dense` sample has a 28% spread, and no rerun was made.

Exact and weakened refutation traces, on `refuteProduced`'s and `refutePsatz`'s input
(`prepRefuteClaim k`, `k + 2` conjuncts after expansion, `4k + 3` input nodes):

| k | reference producer (exact) | Positivstellensatz producer (weakened) |
|---|---|---|
| 4 | 2 nodes: one `elim` (output 1 node), one leaf naming 1 conjunct | 9 nodes: 5 leaves, each naming 1 conjunct |
| 64 | 2 nodes, as above | 129 nodes, 65 leaves |
| 512 | 2 nodes, as above | 1 025 nodes, 513 leaves |
| 2048 | 2 nodes, as above | 4 097 nodes, 2 049 leaves |

Both traces check. The reference producer eliminates the coordinate exactly, a pass over the
`Θ(k)`-node input whose output folds to `false`; the Positivstellensatz producer never
eliminates and splits the disjunction chain into `k + 1` cases, each closed by a leaf that
names one conjunct (projection weakening, the only weakening implemented). Both routes do
`Θ(k)` work in different places: the exact trace is constant-size but its `elim` reads the
whole input, and the weakened trace has `2k + 1` nodes, each an `O(log k)` lookup. These are
the work counts behind the `refuteProduced` and `refutePsatz` rows.

## Interpreted and native execution

The SPEC's reason for `precompileModules` is that the tactic runs the eliminator and producers
during elaboration, where code that is not precompiled runs in the interpreter. A scratch
program (`probes/Interp.lean.txt`, output `probes/interp.out.txt`, modules at `4d5337b036`)
times the bench work under `lake env lean`, which loads no native code for imported modules, so
`#eval` interprets it: the median of 11 calls after one untimed call, the result hashed as the
bench does, pinned to one CPU from `scripts/bench/idle_core.py` (CPU 10, 1-min load 43.2).

| work | interpreted median | compiled median (bench) | ratio |
|---|---|---|---|
| `qeChain`, `k = 16` | 15.7 ms | 0.949 ms (run 2) | 16.5 |
| `qeChain`, `k = 32` | 86.4 ms | 5.00 ms (run 2) | 17.3 |
| `roots`, `k = 16` | 178 ms | 6.75 ms (run 1) | 26.4 |

The interpreted side is one process with 11 samples per row, not a lean-bench run, and the
compiled side comes from the scientific runs; the ratios are observations of the gap, not
claims of a fixed factor.

## External comparators

Redlog and the exported Isabelle decision procedure run as conformance oracles on their common
supported inputs, with pinned versions, outputs and unsupported outcomes retained in
`reports/hex-virtual-subst-oracles.md`; that report also records their wall time over the
fixtures. The SPEC sets no performance target against either. A timed Phase 4 comparison against the
Isabelle AFP export was considered and not adopted: when it was assessed, extracting the
executable code required a full Isabelle, HOL-Analysis and Polynomials session build (the
session's ROOT timeout alone is 1800 s); with the heaps cached, the retained setup rerun took
106 s (`reports/bench-results/hex-virtual-subst-oracles/setup-isabelle.time`). Redlog, an independent virtual-substitution implementation, is the external
elimination oracle and Z3 covers satisfiability; the Isabelle export runs as an additional
oracle where it is installed. The SPEC text is unchanged.

### Redlog on the bench ladders (descriptive)

Redlog's `rlqe` (REDUCE CSL revision 7327 of the 2026-03-08 snapshot, Redlog revision 7176, context
`ofsf`, default switches) ran once on the `qeChain`, `qeBlocks`, `elim` and `roots` inputs, written
as the same formulas (`reports/data/hex-virtual-subst-bench/redlog/run_redlog.py`). Each
instance is a fresh `redcsl -w` process under its own 32G scope without swap, pinned to one CPU
from `scripts/bench/idle_core.py`, one at a time, with a fixed timeout of 60 s; no instance
reached it. The time is the CPU time REDUCE reports around the `rlqe` call (`lisp time()`, whole
milliseconds), the size is `rlatnum` of the answer, and the answers are kept. Two passes ran;
the first's answers are byte-identical to the second's apart from the timing line (`run-a/`),
and its times are within 1 ms or 3% of the second's. The Lean column is this report's median for
the same `k` (`qeChain` and `qeBlocks` from run 2, `elim` and `publicElim`, the public
`eliminate` on the `roots` input, from run 1). The systems differ in representation,
simplification and what the timing includes, so the table describes both and gives no ratio
verdict.

| ladder | k | Redlog CPU (ms) | Redlog answer atoms | Lean median |
|---|---|---|---|---|
| `qeChain` | 4 / 16 / 64 | 1 / 3 / 111 | 0 (`true`) | 65.1 µs / 949 µs / 33.2 ms |
| `qeBlocks` | 4 / 16 / 64 | 1 / 5 / 216 | 0 (`true`) | 63.1 µs / 936 µs / 33.4 ms |
| `elim` | 8 / 32 / 128 | 1 / 1 / 4 | 0 (`true`) | 107 µs / 1.65 ms / 26.5 ms |
| `roots` | 4 / 16 / 64 / 128 | 11 / 173 / 2 950 / 12 198 | 218 / 3 617 / 54 289 / 214 140 | 376 µs / 6.36 ms / 148 ms / 674 ms (`publicElim`) |

Both systems decide the sentences `qeChain` and `qeBlocks` and reduce the `elim` input to `true`.
On `roots` both answers grow quadratically: Redlog's from 3 617 to 214 140 atoms over 16 to 128
(about 13k²), Lean's output from 36 399 to 581 823 nodes over 16 to 64 (SPEC axes section), and
Redlog's time grows by 4.1× per doubling at the top, Lean's by 4.5×.

## Proof track

HexVirtualSubst declares no proof probes. Reification, proof emission, `decide +kernel` replay,
RCF composition and the tactics belong to HexVirtualSubstTheory, whose probes live under its
`proof_probes` root.

## `dense`: coefficient growth and the cap

`dense` follows its `k²` term-product model to `k = 64` (local exponents 1.66 and 2.04), grows
at 2.71 from 64 to 256, and all three trials at `k = 1024` hit the 4 s cap. One probe of
`Kernel.elim 1 (prepDense k)` (a scratch program against the run's modules) counts the output:

| k | test points | atoms | terms | largest atom (terms) | largest coefficient (bits) |
|---|---|---|---|---|---|
| 16 | 9 | 35 | 1 400 | 91 | 22 |
| 64 | 9 | 35 | 5 768 | 379 | 32 |
| 256 | 9 | 35 | 23 240 | 1 531 | 42 |

The point and atom counts are fixed and the terms grow as `Θ(k)`, as the model's operand sizes
require. The coefficients do not have unit cost: the largest passes 31 bits between `k = 64` and
`k = 256`, and Lean's small `Int` ends at `INT_MAX` on 64-bit (`LEAN_MAX_SMALL_INT`,
`include/lean/lean.h:1923` in the pinned v4.37.0 toolchain), beyond which each product and sum
is a GMP operation on a heap object. That operand growth, which the term count does not price,
contributes to the excess at 64→256: by the operand shares and profiles in the open findings it
accounts for about 1.5× of the 2.7× rise in cost per term product, and the rest is open. At `k = 1024` the term count alone predicts about
`1.04 s × 16 ≈ 17 s` a call, beyond `maxSecondsPerCall`, so the cap is expected under the model;
the rung records it. Disposition: model error by unpriced operand growth, stated beside the
registration, for part of the excess; the remainder is an open observation. No larger collection
was made.

## `decideCert` and `decideCertified`: sign tables after a reversed simplification

Single-rung probes of `decideCert` before #12425 (milliseconds; single observations, not
retained) locate a jump and a plateau: 6: 0.147,
8: 0.537, 9: 1.39, 10: 3.50, 11: 3.54, 12: 3.57, 13: 3.72, 14: 3.69, 16: 3.83, 20: 4.23,
24: 5.00, 28: 5.81, 32: 6.81, 34: 7.68. The result is the same at every `k`.

The reference producer simplifies each elimination output with `simplify`
(`HexVirtualSubst/Certificate.lean`, `simplifyGo`), which rebuilds each chain from
`(Formula.dedup (rs.take n).reverse).reverse`: the children in reverse order. The checker
(`Kernel.checkElim`) accepts a proposal that equals the replayed output (`Formula.eqv`), or
otherwise one that `signEquiv` accepts by enumerating `3^d` sign rows over the `d` distinct
polynomials, when `3^d ≤ maxRows = 100000`. A probe replaying the producer's steps on
`prepChainVars k` for `k = 8, …, 12` shows, at every step with `d ≥ 2`: `eqv` false, the same
simplification with the children kept in order `eqv` true, and acceptance exactly when
`d ≤ 10` (`3^10 = 59049`, `3^11 = 177147`). Steps with `d ≥ 11` are rejected, so the producer
keeps the exact output there and the checker's `eqv` succeeds.

So each certificate check on these chains runs sign tables of `Σ 3^d` rows for the steps with
`2 ≤ d ≤ min(k, 10)`: growing about threefold per added coordinate up to `k = 10`, and a fixed
`3² + … + 3^10 = 88569` rows from then on. That predicts the jump between 8 and 10 and the
plateau, after which the `k³` elimination work resumes. The registrations' models omit this
cost. The reversal makes the producer's output unequal to its input even when nothing is
removed; an order-keeping `simplify` would make these checks equality tests. Disposition:
diagnosed model error with an implementation change, recorded here; the change is #12425,
separate from this branch. Run 6 reran both ladders with it: the jump and the plateau are gone (`decideCert` at `k = 16` 0.745 ms against 3.89 ms) and
the local exponents rise towards the model's 3 (table above).

## `produceRefuteChain`: the eager feasibility filter

`produceRefuteLoop` filters every ranked candidate with `feasible` (`Kernel.candidates`) before
trying the first, while `Kernel.qe` since #12321 tests a candidate only when its search reaches
it (`elimFirstWhere`). A probe (`probes/Feas.lean.txt`, `probes/feas.out.txt`; counts only, with
a copy of `elimFirstWhere`'s order and no library change) follows the producer's elimination
steps on `prepUnsatChain k`. The eager filter tests all `b` ranked coordinates of every step, the
lazy order one, since the first candidate always succeeds: `k(k+1)/2` tests against `k`. Each
test exchanges coordinates in the distinct atom polynomials, about `2b²` exponent-vector
entries of length `b`. The extra work, eager minus lazy, is 140, 2 184, 34 000, 534 688 and
8 473 920 exchanged entries at `k = 4, 8, 16, 32, 64`.

The cost per entry comes from an independent measurement, the #12321 A/B, which removed the
same eager filter from `Kernel.qe` on the same chain: arm A minus arm B at `k = 64`, divided by
that rung's extra work, is 42.9 ns per entry. Predicted excess, against the observed excess of
`produceRefuteChain` over run 1's `qeChain` (the lazy ranked elimination of the same chain, the
final atom aside), both run 1 medians:

| k | 4 | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|
| predicted | 6.0 µs | 93.6 µs | 1.46 ms | 22.9 ms | 363 ms |
| observed | 4.8 µs | 150 µs | 1.77 ms | 24.6 ms | 367 ms |
| error | +25% | −38% | −17% | −7% | −1% |
| excess share of `produceRefuteChain` | 7% | 44% | 68% | 85% | 92% |

Explained: the eager feasibility filter (#12295) performs `b − 1` extra tests per step,
`k(k−1)/2` in all. The prediction holds within 7% at `k ≥ 32`, where the filter takes 85% to
92% of the time, and within 17% at `k = 16`. At `k ≤ 8` the excess (7% and 44% of the time) is
measured as the difference of two benchmarks on slightly different inputs, and is not resolved
there. Cross-check: `produceRefuteChain`'s excess, 1.77, 24.6 and 367 ms at `k = 16, 32, 64`,
matches the #12321 A/B difference on `qeChain` (arm A minus arm B, mean of the two rounds), 1.85, 24.9 and 363 ms.

Fixed (#12295), before the library's Phase 6 to 7 transition: `produceRefuteLoop` tests a ranked
candidate's feasibility only when its search reaches it, making the same elimination attempts in
the same order (the conformance differential guard against the eager reference matches results
and ticks; the regenerated fixtures are byte-identical). The model is now `k³ log k`, as
`qeChain`'s. A paired measurement (`reports/data/hex-virtual-subst-refute-lazy/`; arm A main
`28b9234f89`, arm B the fix; A, B, B, A, one CPU, 1-minute load 101 to 104, then A, B2, B2, A), medians:

| k | 4 | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|
| A (r1, r4) | 70.4, 64.6 µs | 372, 340 µs | 2.83, 2.61 ms | 32.3, 29.0 ms | 428, 389 ms |
| B (r2, r3) | 54.0, 49.5 µs | 206, 190 µs | 0.897, 0.838 ms | 4.91, 4.55 ms | 33.4, 30.7 ms |
| A (r5, r8) | 62.9, 62.5 µs | 324, 331 µs | 2.58, 2.57 ms | 28.4, 28.4 ms | 385, 389 ms |
| B2 (r6, r7) | 47.9, 48.4 µs | 177, 180 µs | 0.820, 0.830 ms | 4.55, 4.57 ms | 30.7, 30.7 ms |

B is the first version of the fix; B2 is the final code, which keeps the eager loop's binds and
whose generated C differs, so it was measured in a second pair (r5 to r8, 1-minute load 16 to 18).
At `k = 64` the adjacent pairs give 12.7× and 12.8× for B (11.6× to 13.9× across all four
combinations) and 12.5× and 12.7× for B2, as the counts predict (about 13×); the result hashes
agree on every rung across all eight runs. Against `k³ log k`, B2 is inconclusive and faster than
the model (β −0.853 and −0.863), with local exponents 1.90, 2.20, 2.46 and 2.75 (r7) rising toward
3: the finite-range shape of `qeChain`, whose disposition above applies.

## Open findings

- `psatzSolve`: its trials are bimodal by about 2× from `k = 8` on. Like trials grow as `k²`.
  Four single-trial profiles at `k = 256` (`profiles/psatzSolve-{slow,fast}.txt`; one 26.1 ms,
  three 14.9 to 15.1 ms) put the slow mode's extra time in glibc `realloc` (11.1% of samples
  against 1.6%, with `_int_realloc` at 2.7%) and GMP integer initialisation (`__gmpz_init_set_ui`,
  4.1%). The fixture is the identity system with a unit right-hand side, so every pivot divides
  by one, no other row is updated and no coefficient grows; the profiles locate the slow mode's
  extra samples but not what causes them. Open observation, tracked in #12430: what makes a
  process take one mode or the other, and how much of the 2× those functions explain, is not
  established.
- `dense` past `k = 64`: the share of the substituted disjuncts' coefficients outside the small
  `Int` range is 0 of 2 900 at `k = 16`, 2 140 of 11 924 (18%) at 64 and 15 996 of 48 020 (33%)
  at 256 (`probes/dense-ints.out.txt`), and a profile of `dense` (`profiles/dense-{64,256}.txt`)
  puts GMP at 1.1% and 10.0% of the samples and allocation at 22.3% and 37.4%. If the rest of
  the work kept its cost per term product, that growth would account for about 1.5× of the 2.7×
  rise in cost per term product from 64 to 256. Open observation, tracked in #12429: the
  remaining factor of about 1.8 is not attributed. `denseReplay` and `denseAfterElim` carry the same excess (about
  65× and 60× from 64 to 256 against 16× in term products); the control attributes their extra
  cost over `dense` at 256 to the preparation, not their growth.

## Limitations

Absolute times describe this host under the recorded load. Single-rung probes and profiles are
explanatory and are not part of a scientific run. The console logs and exports carry the
placeholder host name; the A/B console copies were not retained because they name the host,
and their exports carry the same samples.
