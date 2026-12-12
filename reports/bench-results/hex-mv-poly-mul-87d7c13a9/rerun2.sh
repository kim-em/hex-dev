#!/bin/bash
# A B B A on runSubstCollisions with B2 = the inlined small-product test.
A=/tmp/mvp-A; B=/tmp/mvp-B2
OUT=$1; CPU=$2
echo "rerun2 cpu $CPU" >> $OUT/host.txt; uptime >> $OUT/host.txt
for blk in 1 2; do
  if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
  for arm in $order; do
    if [ $arm = A ]; then d=$A; else d=$B; fi
    taskset -c $CPU $d/hexmvpoly_bench run Hex.MvPolyBench.runSubstCollisions Hex.MvPolyBench.runRenameCollisions --export-file $OUT/inline-mvpoly-structural-blk$blk-$arm.json > $OUT/inline-mvpoly-structural-blk$blk-$arm.txt 2>&1
    echo "blk$blk $arm rc=$?"
  done
done
echo ALLDONE
