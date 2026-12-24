#!/usr/bin/env bash
# Unchanged rerun of the inconclusive registration. AB/BA Phase-6 comparison of hexrealclosure_bench: A = dab03cf584, B = 1486aa01c1.
# Arg: output dir (fresh).
set -u
out="$1"; S=/var/tmp/w22v-rc6perf-scratch/ab
cd /var/tmp/w22v-rc6perf || exit 2
for try in 1 2 3 4 5 6 7 8; do
  cpu=$(python3 scripts/bench/idle_core.py) || exit 3
  exec {lk}>"/tmp/hex-bench-cpu-$cpu.lock"
  if flock -n "$lk"; then break; fi
  exec {lk}>&-; cpu=""
done
[ -n "$cpu" ] || { echo "no unleased cpu"; exit 4; }
echo "cpu $cpu" > "$S/$(basename "$out").cpu"
HEXR_CPUS=$cpu python3 scripts/bench/phase6_compare.py collect --blocks 2 --cpu "$cpu" \
  --baseline "$S/A-hexrealclosure_bench" --candidate "$S/B-hexrealclosure_bench" \
  --baseline-cwd /var/tmp/w22v-rc6perf --candidate-cwd /var/tmp/w22v-rc6perf \
  --out "$out" --names-file "$S/rerun-names.txt"
rc=$?
echo "collect rc=$rc"
python3 scripts/bench/phase6_compare.py analyze --out "$out" > "$out.analysis.txt" 2>&1
echo "analyze rc=$?"
exit $rc
