#!/bin/bash
# Paired A/B of the Zippel prime supply: A = main 89cb5920c, B = the same
# tree with the supply taken from `wordPrimes`. Adjacent arms, AB then BA,
# one automatically selected CPU.
A=$1; B=$2; OUT=$3; mkdir -p $OUT
export LEAN_BENCH_HOST=dev-desktop
CPU=$(python3 scripts/bench/idle_core.py); echo "cpu $CPU" > $OUT/host.txt; uptime >> $OUT/host.txt
N="Hex.MvGcdBench.ComparatorCases.runLeanSparse5d4 Hex.MvGcdBench.ComparatorCases.runLeanSparse5d16 Hex.MvGcdBench.Matrix.runSparseStress5d16 Hex.MvGcdBench.runSparseFixed"
for order in AB BA; do
  for arm in $(echo $order | fold -w1); do
    BIN=$A; [ $arm = B ] && BIN=$B
    taskset -c $CPU $BIN run $N --export-file $OUT/$order-$arm.json > $OUT/$order-$arm.txt 2>&1
  done
done
uptime >> $OUT/host.txt
