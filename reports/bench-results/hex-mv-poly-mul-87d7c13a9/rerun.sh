#!/bin/bash
# One unchanged A B B A rerun of the four rows that were inconclusive in run.sh.
A=/tmp/mvp-A; B=/tmp/mvp-B
OUT=$1; CPU=$2
echo "rerun cpu $CPU" >> $OUT/host.txt; uptime >> $OUT/host.txt
arm_dir() { if [ $1 = A ]; then echo $A; else echo $B; fi; }
run_abba() {
  local name=$1 exe=$2; shift 2
  for blk in 1 2; do
    if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
    for arm in $order; do
      taskset -c $CPU $(arm_dir $arm)/$exe run "$@" --export-file $OUT/$name-blk$blk-$arm.json > $OUT/$name-blk$blk-$arm.txt 2>&1
      echo "$name blk$blk $arm rc=$?"
    done
  done
}
run_abba rerun-mvgcd hexmvgcd_bench Hex.MvGcdBench.runRationalFixed Hex.MvGcdBench.runDenseFixed Hex.MvGcdBench.ComparatorCases.runLeanSparse5d16
run_abba rerun-mvpoly-runSubstCollisions hexmvpoly_bench Hex.MvPolyBench.runSubstCollisions
uptime >> $OUT/host.txt
echo ALLDONE
