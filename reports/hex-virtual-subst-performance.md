# HexVirtualSubst performance

Phase 4 evidence for the compiled track of HexVirtualSubst: one scientific run of every
`hexvirtualsubst_bench` registration (run 1), a changed run after correcting three models
(run 2), the two `compare` groups the SPEC names, a paired AB/BA measurement of #12321, and
the attribution of the two registrations that grew faster than their models. Observed state
on a shared host; normative claims stay in `HexVirtualSubst/SPEC/hex-virtual-subst.md` and the
comments beside each registration in `bench/HexVirtualSubst/Bench.lean`.

## Runs and commands

All runs used the shared development host. The host name is recorded as `dev-desktop`
(`LEAN_BENCH_HOST`), each measured process was pinned to one CPU chosen by
`scripts/bench/idle_core.py`, at most four registrations ran at once on distinct CPUs, and
each ran under a 32G memory scope. Host load is context, not a filter: no completed sample
was discarded and nothing was rerun to obtain a cleaner reading.

| run | commit | registrations | 1-min load | files |
|---|---|---|---|---|
| 1 | `39b8206b72` | all 53 | 65.7–82.5 | `reports/data/hex-virtual-subst-bench/run1-*` |
| 2 | `1fc052c9dd` | `qeChain`, `qeBlocks`, `decideReflect` after their model correction | 77.7–87.1 | `run2-*` |
| 2 | `1fc052c9dd` | `compare` groups `decide` and `refute` | 98.7–100.2 | `run2-compare-*`, `run2-compare.txt` |
| A/B | arms below | `qeChain`, `qeInner`, `qeBlocks`, `decideReflect`, `decideCertified`, `produceRefuteChain` | 72–80 | `abba/` |

Commands, from the repository root of a built tree:

```
lake build hexvirtualsubst_bench
.lake/build/bin/hexvirtualsubst_bench verify
reports/data/hex-virtual-subst-bench/run.sh run1 <all 53 names>
reports/data/hex-virtual-subst-bench/run.sh run2 qeChain qeBlocks decideReflect
LEAN_BENCH_HOST=dev-desktop taskset -c <cpu> .lake/build/bin/hexvirtualsubst_bench compare \
  Hex.VirtualSubst.Bench.decideReflect Hex.VirtualSubst.Bench.decideCertified --export-file <base>.jsonl
LEAN_BENCH_HOST=dev-desktop taskset -c <cpu> .lake/build/bin/hexvirtualsubst_bench compare \
  Hex.VirtualSubst.Bench.refuteProduced Hex.VirtualSubst.Bench.refutePsatz --export-file <base>.jsonl
```

Each `run.sh` record has a `.jsonl` export, the console `.log` and a `.context.json` with the
commit, CPU, load before and after, and SHA-256 of the bench, library sources, toolchain,
manifest and driver. `verify` passed all 53 registrations at both commits.

## Run 1 verdicts and dispositions

`β` is lean-bench's log-log slope of the ratio to the model. Local exponents quoted below
are `log(t₂/t₁)/log(k₂/k₁)` between adjacent rungs of the retained medians, against the
model's own local exponent.

| registration | model | k | verdict | β | disposition |
|---|---|---|---|---|---|
| `alternating` | `k` | 256–4096 | consistent | -0.001 | Consistent. |
| `arity` | `k` | 16–4096 | consistent | -0.035 | Consistent. |
| `batch` | `k * k` | 32–512 | consistent | +0.096 | Consistent. |
| `bits` | `k * k` | 1024–65536 | inconclusive | -0.812 | Cited upper bound (schoolbook `Θ(k²)` bit operations); faster satisfies it. Local exponents rise from 0.82 to 1.44, below 2, as GMP's subquadratic multiplication predicts. |
| `candidates` | `k * Nat.log2 (k + 1)` | 256–4096 | inconclusive | -0.159 | Finite range: the `Θ(k)` reading of the equations dominates the `Θ(k log k)` sort; local exponents 0.92 to 1.12 against the model's 1.13 to 1.17. |
| `checkRefuteChain` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.319 | Finite range: below 32 refutation nodes (`k < 16`) the sequence is unbalanced, and constant work per node dominates the first interval (4→64 at 0.85); from 64 on, local exponents 1.01 to 1.05 against 1.14 to 1.19, the `Θ(k)` validity, `nnf` and `expand` passes dominating the `log k` factor. |
| `coefficients` | `k` | 256–4096 | consistent | +0.000 | Consistent. |
| `decideCert` | `k ^ 3` | 4–64 | inconclusive | -1.159 | **Open.** A jump between `k = 8` and `k = 10` (0.54 ms to 3.50 ms) is followed by a near plateau to `k = 16` (3.83 ms) and growth near `k²` beyond (32→64 at 2.01). Probes at every `k` from 6 to 34 locate the jump; all results agree. Its source is not identified. |
| `decideCertified` | `k ^ 3` | 4–64 | inconclusive | -1.112 | **Open.** The same shape as `decideCert`, whose checker it contains (16→32 at 1.08, 32→64 at 2.07). |
| `decideReflect` | `k ^ 4` | 4–64 | inconclusive | -1.594 | As `qeChain`; corrected, see run 2. |
| `dense` | `k * k` | 4–256 | consistent | +0.130 | Consistent. |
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
| `powers` | `k * k` | 1024–16384 | inconclusive | -0.747 | Cited upper bound (`Θ(k²)` word operations); faster satisfies it. Local exponents 0.34 to 1.46. |
| `prodZero` | `1` | 1–16384 | consistent | +0.005 | Consistent. |
| `produceChain` | `k * Nat.log2 (k + 1)` | 1–2048 | inconclusive | -0.173 | Finite range: local exponents 1.09 to 1.32 against 1.14 to 1.50; the last interval (1.13 against 1.14) meets the model, the smaller rungs carry constant per-node work. |
| `produceRefuteChain` | `k ^ 4` | 4–64 | inconclusive | -0.600 | Finite range: local exponents rise 2.42, 2.93, 3.47, 3.77 toward the model's 4, the `Θ(k³)` work of the elimination and constant closing work dominating at small `k`. The `Θ(k⁴)` cost is the eager `feasible` filter that #12321 removed from `Kernel.qe`; #12295 tracks the same change here (A/B below). |
| `proveForallChain` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.321 | As `checkRefuteChain` (same refutation, same passes): 0.85, then 1.01 to 1.04. |
| `psatzChain` | `k * Nat.log2 (k + 1)` | 1–2048 | inconclusive | -0.174 | As `produceChain`: 1.10 to 1.30 against 1.14 to 1.50. |
| `psatzCount` | `1` | 1–65536 | consistent | -0.001 | Consistent. |
| `psatzMonomials` | `k * k` | 1–1024 | consistent | -0.061 | Consistent. |
| `psatzProducts` | `k * Nat.log2 (k + 1)` | 4–1024 | consistent | -0.145 | Consistent. |
| `psatzSolve` | `k * k` | 2–256 | inconclusive | -0.213 | **Open.** 2 to 128 follow the model (2.13, 1.91, 1.98); 128→256 grows at 0.88. Not explained. |
| `psatzSplit` | `1` | 1–4096 | consistent | -0.002 | Consistent. |
| `psatzSupport` | `k * k` | 4–256 | inconclusive | -0.249 | Finite range: local exponents rise 1.25, 1.62, 1.88, 1.92 toward 2; a per-term constant dominates at small `k`. |
| `publicElim` | `k * k` | 1–128 | inconclusive | +0.168 | As `roots`, on the same input. |
| `qeBlocks` | `k ^ 4` | 4–64 | inconclusive | -1.564 | As `qeChain`; corrected, see run 2. |
| `qeChain` | `k ^ 4` | 4–64 | inconclusive | -1.580 | Run 1 against the stale `k⁴` model, which modelled the eager filter removed by #12321. The model is corrected from the source (adjacent comment); see run 2. |
| `qeInner` | `k ^ 3` | 4–64 | inconclusive | -0.629 | Finite range: local exponents rise 1.75, 2.06, 2.34, 2.72 toward 3; per-step `Θ(b)` and constant work dominates at small `b`. |
| `refusal` | `1` | 1–65536 | consistent | -0.002 | Consistent. |
| `refuteChain` | `k * Nat.log2 (k + 1)` | 4–16384 | consistent | -0.044 | Consistent. |
| `refuteProduced` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.312 | As `checkRefuteChain`, with the producer's `Θ(k)` tag reading: 0.87, then 0.99 to 1.05. |
| `refutePsatz` | `k * Nat.log2 (k + 1)` | 4–2048 | inconclusive | -0.210 | As `refuteProduced`: 1.00, then 1.10 to 1.12 against 1.14 to 1.19. |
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
2.46 and 2.18 (`publicElim`) over 32→64→128, after 2.0 to 2.1 up to `k = 32`. Additional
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
`k = 128` puts the polynomial arithmetic of the signs at 19.6% and 25.1%, allocation and
freeing at 33.6% and 42.7%, and the result hash, a single pass over the output, at 9.8% and
16.4%; the remainder at `k = 32` is mostly process start-up. The ratio of memory management
to arithmetic is unchanged (1.71, 1.70), and the hash's share grows, while the work of both is
`Θ(k²)`. The per-unit cost of every phase grows with the working set as the output stops
fitting in the caches; no phase does more work than the count.

Disposition: the `k²` claim is an operation count, confirmed by the counts. The timing excess
is per-node memory cost on outputs of 30 MB and more, which the count does not price; it is
stated beside both registrations and here. `publicElim` runs the public `eliminate` on the same
input and folds the same disjunction, with the same counts and RSS (217 MB peak at 128).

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

Since #12321, reflection is 2.4× to 9× faster than producing and checking a certificate on these
chains; before it, reflection was the slower route from `k = 32` (A/B table).

## External comparators

Redlog and the exported Isabelle decision procedure run as conformance oracles on their common
supported inputs, with pinned versions, outputs and unsupported outcomes retained in
`reports/hex-virtual-subst-oracles.md`; that report also records their wall time over the
fixtures. The SPEC sets no performance target against either. A timed Phase 4 comparison against the
Isabelle AFP export was considered and not adopted: when it was assessed, extracting the
executable code required a full Isabelle, HOL-Analysis and Polynomials session build of hours
per refresh. Redlog, an independent virtual-substitution implementation, is the external
elimination oracle and Z3 covers satisfiability; the Isabelle export runs as an additional
oracle where it is installed. The SPEC text is unchanged.

## Proof track

HexVirtualSubst declares no proof probes. Reification, proof emission, `decide +kernel` replay,
RCF composition and the tactics belong to HexVirtualSubstTheory, whose probes live under its
`proof_probes` root.

## Open findings

- `decideCert` and `decideCertified`: the jump between `k = 8` and `k = 10` and the plateau to
  `k = 16`. Single-rung probes of `decideCert` (milliseconds): 6: 0.147, 8: 0.537, 9: 1.39,
  10: 3.50, 11: 3.54, 12: 3.57, 13: 3.72, 14: 3.69, 16: 3.83, 20: 4.23, 24: 5.00, 28: 5.81,
  32: 6.81, 34: 7.68. The result is the same at every `k`. The source of the jump is not
  identified; it is faster than the model beyond `k = 10`.
- `psatzSolve`: 128→256 at local exponent 0.88 after three intervals near 2. Not explained.
- `produceRefuteChain` meets its `k⁴` model, which is the eager `feasible` filter; #12295 tracks
  making it lazy as #12321 did for `Kernel.qe`.

## Limitations

Absolute times describe this host under the recorded load. Single-rung probes and profiles are
explanatory and are not part of a scientific run. The console logs and exports carry the
placeholder host name; the A/B console copies were not retained because they name the host,
and their exports carry the same samples.
