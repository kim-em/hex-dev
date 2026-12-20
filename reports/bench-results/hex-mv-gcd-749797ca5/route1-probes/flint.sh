#!/bin/bash
# The FLINT route-1 arms, which run.sh issued without a FLINT interpreter.
# The arm is the same in both binaries; run once from B.
B=$1; OUT=$2; FLINT_PY=$3
export LEAN_BENCH_HOST=dev-desktop HEX_FLINT_BENCH_PYTHON=$FLINT_PY
CPU=$(python3 scripts/bench/idle_core.py); echo "flint cpu $CPU" >> $OUT/host.txt; uptime >> $OUT/host.txt
C=Hex.MvGcdBench.ComparatorCases
taskset -c $CPU $B run $C.runFlintCoprimeRouteDense8 $C.runFlintCoprimeRouteSparse8 \
  --export-file $OUT/flint.json > $OUT/flint.txt 2>&1
echo "flint rc $?" >> $OUT/host.txt
