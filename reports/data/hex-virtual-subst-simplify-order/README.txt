Paired AB/BA timing of the order-keeping simplify in the reference certificate producer.

Arm A: main plus the HexVirtualSubst bench ladders (source revision fc3f3f914e). Arm B: arm A
plus this change (source revision 41723eec7d; its source diff from arm A is exactly the
simplification patch). The exports' build metadata does not identify the arm, since both
executables were built with the same lean-bench metadata. decideCert times the replay of a
certificate each arm prepared; decideCertified times production and replay. Each invocation
measures a single rung, so the exports' complexity verdicts are inconclusive by construction.
run_ab.sh records each invocation's exit code in runs.txt without failing itself.
run_ab.sh drove both rounds (round 1 in order A, B; round 2 in order B, A), one rung per
invocation on one CPU chosen by scripts/bench/idle_core.py; runs.txt records the CPU, the
order, the 1-min load and each exit code. r<round>-<arm>-<registration>-<k>.{jsonl,log}
are the exports and console logs; the host is recorded as dev-desktop, and the scratch
directory of the exports appears as <scratch>.
