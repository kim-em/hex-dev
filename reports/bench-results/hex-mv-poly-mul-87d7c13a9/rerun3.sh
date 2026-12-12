#!/bin/bash
# One unchanged A B B A rerun of the rows inconclusive in round 2 (blk1 B perturbed).
A=/tmp/mvp-A; B=/tmp/mvp-B2
OUT=$1; CPU=$2
echo "rerun3 cpu $CPU" >> $OUT/host.txt; uptime >> $OUT/host.txt
OTHERS=$($B/hexmvfactor_bench list | grep -o 'Hex.MvFactorBench.run[A-Za-z0-9]*' | grep -v -E 'Flint|runDense' | sort)
for blk in 1 2; do
  if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
  for arm in $order; do
    if [ $arm = A ]; then d=$A; else d=$B; fi
    taskset -c $CPU $d/hexmvfactor_bench run $OTHERS --export-file $OUT/rerun-mvfactor-others-blk$blk-$arm.json > $OUT/rerun-mvfactor-others-blk$blk-$arm.txt 2>&1
    echo "mvfactor blk$blk $arm rc=$?"
    taskset -c $CPU $d/hexmvgcd_bench run Hex.MvGcdBench.ComparatorCases.runLeanCofactor64 --export-file $OUT/rerun-mvgcd-blk$blk-$arm.json > $OUT/rerun-mvgcd-blk$blk-$arm.txt 2>&1
    echo "mvgcd blk$blk $arm rc=$?"
  done
done
uptime >> $OUT/host.txt
echo ALLDONE
