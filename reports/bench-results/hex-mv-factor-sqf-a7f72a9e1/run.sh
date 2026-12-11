#!/bin/bash
# AB/BA adjacent before/after on the dense-EEZ rungs; then Hex-vs-FLINT compare on B.
cd /local/home/kmorrsn/hex-dev/.claude/worktrees/agent-ac2f0bd35a6ae8f19
export HEX_FLINT_BENCH_PYTHON=/tmp/hexvenv/bin/python
OUT=/tmp/sqf-ab/out; mkdir -p $OUT
CPU=$(python3 scripts/bench/idle_core.py)
echo "cpu $CPU" > $OUT/host.txt; uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
B=Hex.MvFactorBench
for r in 2r2e2 2r2e4 2r2e6 2r3e4 3r2e2 3r2e3 3r2e4 4r2e2 4r2e3; do
  for blk in 1 2; do
    if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
    for arm in $order; do
      taskset -c $CPU /tmp/sqf-ab/${arm}_bench run $B.runDense$r --repeats 5 --max-seconds-per-call 60 \
        --export-file $OUT/ab-$r-blk$blk-$arm.json > $OUT/ab-$r-blk$blk-$arm.txt 2>&1
      echo "$r blk$blk $arm done $(grep median $OUT/ab-$r-blk$blk-$arm.txt)"
    done
  done
done
uptime >> $OUT/host.txt
for r in 2r2e2 2r2e4 2r2e6 2r3e4 3r2e2 3r2e3 3r2e4 4r2e2 4r2e3; do
  taskset -c $CPU /tmp/sqf-ab/B_bench compare $B.runDense$r $B.runFlintDense$r \
    --export-file $OUT/compare-dense$r.json > $OUT/compare-dense$r.txt 2>&1
  echo "compare $r done"
done
taskset -c $CPU /tmp/sqf-ab/B_bench run $B.runDenseSqf3r2e2 $B.runDenseSplit3r2e2 $B.runDenseSplit4r2e2 --export-file $OUT/phases.json > $OUT/phases.txt 2>&1
uptime >> $OUT/host.txt
echo ALLDONE
