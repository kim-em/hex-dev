# `rcf` front-end scoreboard

The `rcf` front-end against each of its methods alone on the 53 instances of
`hex-real-tactic-sweep-instances.txt` (52 SMT-LIB QF_NRA files and the `sphere-product` goal of the
coverings corpus), at main 3f4dd0bef
(#11284 merged). Produced by `scripts/bench/real_tactic_sweep.py run`, 900 s timeout per arm,
12 concurrent jobs. Each instance runs its five arms back to back on one CPU pinned with
`taskset` (assigned round-robin, never two jobs on one CPU), in arm order on even-numbered
instances and in reverse on odd ones. Every completed arm is kept, with its CPU and load
average, in `hex-real-tactic-scoreboard.jsonl`. "yes" means decided: every case proved (unsat)
or a checked false verdict (sat). Arms: `rcf` is the front-end, `rcf_univariate` is
`rcf (method := .rcf)`, the others are the tactics themselves with their defaults.

The seven `hycomp` instances are declined by every method at the real-formula reifier's
source-node budget (100,000).

| instance | status | rcf | rcf_univariate | virtual_subst | nra | cad |
|---|---|---|---|---|---|---|
| hycomp/simple_ballistics_reach.01.seq_lazy_global_1.smt2 | unsat | timeout 900s | no 6s | no 18s | no 32s | timeout 901s |
| hycomp/simple_ballistics_reach.01.seq_lazy_global_2.smt2 | unsat | no 15s | no 7s | no 10s | no 13s | no 26s |
| hycomp/simple_ballistics_reach.01.seq_lazy_lemmas_global_0.smt2 | unsat | no 9s | no 8s | no 8s | no 8s | no 8s |
| hycomp/simple_ballistics_reach.01.seq_lazy_linear_enc_global_1.smt2 | unsat | timeout 900s | no 7s | no 18s | timeout 901s | timeout 900s |
| hycomp/simple_ballistics_reach.01.seq_lazy_linear_enc_global_2.smt2 | unsat | no 11s | no 6s | no 8s | no 8s | no 8s |
| hycomp/simple_ballistics_reach.01.seq_lazy_linear_enc_lemmas_global_0.smt2 | unsat | no 12s | no 7s | no 9s | no 9s | no 9s |
| hycomp/simple_ballistics_reach.01.seq_lazy_linear_enc_lemmas_global_1.smt2 | unsat | no 9s | no 8s | no 8s | no 8s | no 9s |
| kissing/kissing_2_2.smt2 | sat | yes 6s | no 6s | no 6s | yes 5s | no 7s |
| kissing/kissing_2_3.smt2 | sat | yes 6s | no 5s | no 6s | yes 6s | timeout 900s |
| kissing/kissing_2_4.smt2 | sat | yes 9s | no 5s | no 7s | yes 8s | timeout 900s |
| kissing/kissing_2_5.smt2 | sat | timeout 900s | no 10s | no 16s | timeout 900s | timeout 900s |
| kissing/kissing_2_6.smt2 | sat | timeout 900s | no 5s | no 12s | timeout 900s | timeout 900s |
| kissing/kissing_3_2.smt2 | sat | yes 6s | no 5s | no 6s | yes 6s | timeout 900s |
| kissing/kissing_3_3.smt2 | sat | yes 117s | no 5s | no 10s | yes 107s | timeout 901s |
| kissing/kissing_3_4.smt2 | sat | yes 833s | no 5s | no 26s | yes 874s | timeout 901s |
| kissing/kissing_3_5.smt2 | sat | timeout 901s | no 5s | no 13s | timeout 901s | timeout 901s |
| kissing/kissing_4_2.smt2 | sat | yes 6s | no 5s | no 6s | yes 6s | timeout 901s |
| kissing/kissing_4_3.smt2 | sat | yes 265s | no 5s | no 20s | yes 244s | timeout 901s |
| kissing/kissing_4_4.smt2 | sat | timeout 901s | no 6s | no 25s | timeout 901s | timeout 901s |
| sphere-product | unsat | yes 112s | no 5s | no 5s | yes 32s | yes 101s |
| zankl/matrix-1-all-01.smt2 | sat | no 92s | no 5s | no 31s | no 11s | no 57s |
| zankl/matrix-1-all-11.smt2 | sat | timeout 901s | no 5s | no 28s | no 14s | timeout 901s |
| zankl/matrix-1-all-14.smt2 | sat | yes 18s | no 5s | no 15s | yes 7s | no 9s |
| zankl/matrix-1-all-15.smt2 | sat | yes 17s | no 5s | no 12s | yes 10s | timeout 901s |
| zankl/matrix-1-all-18.smt2 | sat | yes 7s | no 5s | no 6s | yes 6s | yes 6s |
| zankl/matrix-1-all-2.smt2 | sat | yes 12s | no 5s | no 10s | yes 7s | timeout 900s |
| zankl/matrix-1-all-20.smt2 | sat | yes 30s | no 5s | no 27s | yes 8s | no 539s |
| zankl/matrix-1-all-21.smt2 | sat | timeout 901s | no 5s | no 12s | timeout 901s | timeout 901s |
| zankl/matrix-1-all-22.smt2 | sat | yes 36s | no 5s | no 32s | yes 10s | timeout 900s |
| zankl/matrix-1-all-24.smt2 | sat | yes 10s | no 14s | no 38s | yes 18s | yes 201s |
| zankl/matrix-1-all-29.smt2 | sat | timeout 901s | no 6s | no 27s | no 27s | timeout 900s |
| zankl/matrix-1-all-3.smt2 | sat | yes 161s | no 8s | no 36s | yes 56s | timeout 901s |
| zankl/matrix-1-all-33.smt2 | sat | timeout 900s | no 5s | no 15s | no 58s | timeout 900s |
| zankl/matrix-1-all-34.smt2 | sat | timeout 901s | no 6s | no 23s | no 13s | timeout 901s |
| zankl/matrix-1-all-36.smt2 | sat | yes 42s | no 5s | no 38s | yes 9s | yes 36s |
| zankl/matrix-1-all-39.smt2 | sat | yes 62s | no 5s | no 61s | yes 11s | timeout 901s |
| zankl/matrix-1-all-4.smt2 | sat | yes 21s | no 5s | no 19s | yes 8s | timeout 900s |
| zankl/matrix-1-all-43.smt2 | unsat | yes 65s | no 5s | no 31s | yes 47s | no 162s |
| zankl/matrix-1-all-47.smt2 | unsat | no 95s | no 5s | no 16s | no 40s | no 60s |
| zankl/matrix-1-all-48.smt2 | unsat | yes 22s | no 6s | no 16s | yes 13s | no 125s |
| zankl/matrix-1-all-50.smt2 | unsat | yes 39s | no 5s | no 6s | yes 39s | no 6s |
| zankl/matrix-1-all-52.smt2 | unsat | yes 22s | no 5s | no 18s | yes 10s | no 93s |
| zankl/matrix-1-all-54.smt2 | unsat | yes 12s | no 5s | no 7s | yes 55s | timeout 903s |
| zankl/matrix-1-all-56.smt2 | unsat | yes 21s | no 5s | no 14s | yes 60s | timeout 900s |
| zankl/matrix-1-all-7.smt2 | sat | yes 60s | no 5s | no 59s | yes 10s | timeout 900s |
| zankl/matrix-1-all-9.smt2 | sat | timeout 900s | no 5s | no 83s | timeout 900s | timeout 900s |
| zankl/matrix-2-all-10.smt2 | sat | timeout 900s | no 5s | no 44s | timeout 900s | timeout 901s |
| zankl/matrix-2-all-12.smt2 | sat | timeout 901s | no 6s | no 81s | timeout 901s | timeout 901s |
| zankl/matrix-2-all-23.smt2 | unsat | timeout 902s | no 8s | no 74s | no 20s | timeout 901s |
| zankl/matrix-2-all-25.smt2 | unsat | timeout 901s | no 5s | no 77s | no 13s | timeout 900s |
| zankl/matrix-2-all-6.smt2 | sat | timeout 900s | no 5s | no 14s | timeout 900s | timeout 901s |
| zankl/matrix-2-all-8.smt2 | sat | timeout 901s | no 6s | no 74s | timeout 901s | timeout 901s |
| zankl/matrix-2-all-9.smt2 | sat | timeout 900s | no 5s | no 36s | timeout 900s | timeout 900s |
| **decided** | | 27 | 0 | 0 | 27 | 4 |

any single method: 27; rcf: 27
rcf loses on: none
