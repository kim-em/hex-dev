#!/bin/bash
# Flat leaf profiles of runMainDegree at d₁ = 5 and 80, one leased CPU.
set -u
B=.lake/build/bin/hexmvhensel_bench
for d in 5 80; do
  taskset -c $HEXR_CPUS perf record -F 999 -o main$d.data -- $B run Hex.MvHenselBench.runMainDegree \
    --param-schedule doubling --param-floor $d --param-ceiling $d > main$d.txt 2>&1
  perf report -i main$d.data --no-children --sort symbol --stdio --percent-limit 0.3 > profile-main$d.txt
done
python3 categorize.py profile-main5.txt profile-main80.txt
