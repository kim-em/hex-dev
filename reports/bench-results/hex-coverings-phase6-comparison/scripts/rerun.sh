#!/usr/bin/env bash
# AB/BA Phase-6 comparison of hexcoverings_bench: A = a46356eb02, B = beb453991b.
# Arg: output dir (fresh).
set -u
out="$1"; S=/var/tmp/w22a-cov6-scratch/ab
cd /var/tmp/w22a-cov6 || exit 2
for try in 1 2 3 4 5 6 7 8; do
  cpu=$(python3 scripts/bench/idle_core.py) || exit 3
  exec {lk}>"/tmp/hex-bench-cpu-$cpu.lock"
  if flock -n "$lk"; then break; fi
  exec {lk}>&-; cpu=""
done
[ -n "$cpu" ] || { echo "no unleased cpu"; exit 4; }
echo "cpu $cpu" > "$S/$(basename "$out").cpu"
HEXR_CPUS=$cpu python3 scripts/bench/phase6_compare.py collect --blocks 2 --cpu "$cpu" \
  --baseline "$S/A-hexcoverings_bench" --candidate "$S/B-hexcoverings_bench" \
  --baseline-cwd /var/tmp/w22a-covA --candidate-cwd /var/tmp/w22a-cov6 \
  --out "$out" --names-file "$S/names-rerun.txt"
rc=$?
echo "collect rc=$rc"
python3 scripts/bench/phase6_compare.py analyze --out "$out" > "$out.analysis.txt" 2>&1
echo "analyze rc=$?"
exit $rc
