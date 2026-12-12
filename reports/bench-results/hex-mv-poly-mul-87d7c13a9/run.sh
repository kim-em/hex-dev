#!/bin/bash
# A B B A adjacent before/after for the MvPoly multiplication change.
# A = main at 54b75978a (plus the new runDenseMultiplication registration).
# round1/: B = 93a678a89 (built before rebase as 6a7c5e57e), BDIR=/tmp/mvp-B.
# round2/: B = 87d7c13a9 (built before rebase as a2a550e8f), BDIR=/tmp/mvp-B2.
# rerun.sh (round1), rerun2.sh and rerun3.sh (round2) are the one unchanged
# reruns of inconclusive rows. Usage: python3 lease_run.py scripts/bench OUT [script].
# Every run is kept.
export HEX_FLINT_BENCH_PYTHON=/tmp/hexvenv/bin/python
A=/tmp/mvp-A; B=${BDIR:-/tmp/mvp-B}
OUT=$1; CPU=$2; mkdir -p $OUT
echo "host dev-desktop, cpu $CPU" > $OUT/host.txt; uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
arm_dir() { if [ $1 = A ]; then echo $A; else echo $B; fi; }
run_abba() { # name exe targets...
  local name=$1 exe=$2; shift 2
  for blk in 1 2; do
    if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
    for arm in $order; do
      taskset -c $CPU $(arm_dir $arm)/$exe run "$@" --export-file $OUT/$name-blk$blk-$arm.json > $OUT/$name-blk$blk-$arm.txt 2>&1
      echo "$name blk$blk $arm rc=$?"
    done
  done
}
F=Hex.MvFactorBench
for r in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 DenseSqf3r2e2 DenseSplit3r2e2 DenseSplit4r2e2; do
  run_abba ab-$r hexmvfactor_bench $F.run$r --repeats 5 --max-seconds-per-call 60
done
uptime >> $OUT/host.txt
for r in 2r2e2 2r2e4 2r2e6 2r3e4 3r2e2 3r2e3 3r2e4 4r2e2 4r2e3; do
  taskset -c $CPU $B/hexmvfactor_bench compare $F.runDense$r $F.runFlintDense$r \
    --export-file $OUT/compare-dense$r.json > $OUT/compare-dense$r.txt 2>&1
  echo "compare $r rc=$?"
done
OTHERS=$($B/hexmvfactor_bench list | grep -o 'Hex.MvFactorBench.run[A-Za-z0-9]*' | grep -v -E 'Flint|runDense' | sort)
run_abba mvfactor-others hexmvfactor_bench $OTHERS
HENSEL=$($B/hexmvhensel_bench list | grep '\[fixed\]' | grep -o 'Hex.MvHenselBench.run[A-Za-z0-9]*' | sort)
run_abba mvhensel hexmvhensel_bench $HENSEL
GCD=$($B/hexmvgcd_bench list | grep '\[fixed\]' | grep -v -E 'Flint|Singular' | grep -o 'Hex.MvGcdBench[A-Za-z0-9.]*' | sort)
run_abba mvgcd hexmvgcd_bench $GCD
uptime >> $OUT/host.txt
for t in runDenseMultiplication runSparseMultiplicationLow runSparseMultiplicationHigh runCancellationInt runCancellationRat runSumOfSquaresArithmetic runSparseAdditionLex runSparseAdditionGrlex runSparseAdditionGrevlex runSubstCollisions runRenameCollisions runPartialEvalCollisions; do
  run_abba mvpoly-$t hexmvpoly_bench Hex.MvPolyBench.$t
done
uptime >> $OUT/host.txt
echo ALLDONE
