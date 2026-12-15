#!/bin/bash
# Paired A/B of route 1: A = 749797ca5 (content-fold split certificate),
# B = the same tree with the per-variable image probe certificate, before the
# review changes to the omitted-probe check and the small-field fallback.
# Both binaries carry this change's bench sources as they stood before the
# 100 ms / 1 s / 2 s ceilings and the 8d16 / 12d16 expected hashes were set
# from this run: 2 s and 4 s ceilings, no 8d16 / 12d16 hash. Adjacent arms, AB then BA, one automatically selected CPU.
# Built with `lake build hexmvgcd_bench`; A by checking out HexMvGcd/ and
# HexMvFactorTheory/ from 749797ca5. The FLINT arms need
# HEX_FLINT_BENCH_PYTHON, which this run did not set; see flint.sh.
A=$1; B=$2; OUT=$3; mkdir -p $OUT
export LEAN_BENCH_HOST=dev-desktop
CPU=$(python3 scripts/bench/idle_core.py); echo "cpu $CPU" > $OUT/host.txt; uptime >> $OUT/host.txt
M=Hex.MvGcdBench.Matrix; C=Hex.MvGcdBench.ComparatorCases
N="$M.runDenseCoprime8 $M.runSparseCoprime8 $M.runDenseCoprime8Proposal $M.runSparseCoprime8Proposal $M.runDenseCoprime8Check $M.runSparseCoprime8Check $M.runDenseCoprime8Eval $M.runSparseCoprime8Eval $C.runLeanCoprimeRouteDense8 $C.runLeanCoprimeRouteSparse8 $C.runFlintCoprimeRouteDense8 $C.runFlintCoprimeRouteSparse8 $C.runLeanCoprimeSparse8 $C.runLeanCoprimeDense2 $M.runSparseStress5d16 $M.runSparseStress8d16 $M.runSparseStress12d16 $M.runSquarefree3m1to5 Hex.MvGcdBench.runCoprimeFamilyFixed Hex.MvGcdBench.runIsCoprimeFixed Hex.MvGcdBench.runDenseFixed Hex.MvGcdBench.runSparseFixed"
for order in AB BA; do
  for arm in $(echo $order | fold -w1); do
    BIN=$A; [ $arm = B ] && BIN=$B
    taskset -c $CPU $BIN run $N --export-file $OUT/$order-$arm.json > $OUT/$order-$arm.txt 2>&1
    echo "$order-$arm rc $?" >> $OUT/host.txt
  done
done
uptime >> $OUT/host.txt
echo done >> $OUT/host.txt
