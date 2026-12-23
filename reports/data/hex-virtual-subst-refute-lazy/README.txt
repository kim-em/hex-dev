Paired measurement of #12295 (lazy feasibility test in produceRefute) on produceRefuteChain.

Arm A: main 28b9234f89 (eager feasible filter). Arm B: this branch at 15f88c3829 (lazy test).
Each arm's hexvirtualsubst_bench was built and copied aside; the runs alternate A, B, B, A
(r1 to r4), one at a time, each pinned to one CPU chosen by scripts/bench/idle_core.py, under a
32G memory scope with swap off:

  LEAN_BENCH_HOST=dev-desktop taskset -c <cpu> <arm exe> run Hex.VirtualSubst.Bench.produceRefuteChain --export-file r<i>-<arm>.jsonl

runs.txt records each run's exit, CPU, 1-minute load before and after (about 101 to 104; the
host was busy) and start time. Every completed run is kept; none was rerun. The arms' result
hashes agree on every rung. Arm A's export declares the old k^4 model, arm B's k^3 log k.
All four exports record main's commit (28b9234f89): lean-bench reads `git rev-parse HEAD` in the
directory the runs were started from, a checkout of main; arm B's executable was built at 15f88c3829.

Arm B against its k^3 log k model: inconclusive, faster than the model (beta -0.884 and -0.887),
local exponents 1.94, 2.14, 2.44, 2.76 (r3), rising toward 3; the same finite-range shape as
qeChain's, whose disposition in reports/hex-virtual-subst-performance.md applies. Not a model match.
