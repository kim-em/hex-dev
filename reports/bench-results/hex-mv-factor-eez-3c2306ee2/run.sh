#!/bin/bash
# AB/BA adjacent before/after on the dense-EEZ rungs and the phase rungs,
# then Hex-vs-FLINT compare on B, then every other registered rung on both arms.
# A = 787d6c027 (main); B = 3c2306ee2 plus #11126 (content computed once).
export HEX_FLINT_BENCH_PYTHON=/tmp/hexvenv/bin/python
BIN=/tmp/eezprof
OUT=$1; mkdir -p $OUT
CPU=$(python3 scripts/bench/idle_core.py)
echo "host dev-desktop, cpu $CPU" > $OUT/host.txt; uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
B=Hex.MvFactorBench
for r in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 DenseSqf3r2e2 DenseSplit3r2e2 DenseSplit4r2e2; do
  for blk in 1 2; do
    if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
    for arm in $order; do
      taskset -c $CPU $BIN/${arm}_bench run $B.run$r --repeats 5 --max-seconds-per-call 60 \
        --export-file $OUT/ab-$r-blk$blk-$arm.json > $OUT/ab-$r-blk$blk-$arm.txt 2>&1
      echo "$r blk$blk $arm $(grep -m1 median $OUT/ab-$r-blk$blk-$arm.txt)"
    done
  done
done
uptime >> $OUT/host.txt
for r in 2r2e2 2r2e4 2r2e6 2r3e4 3r2e2 3r2e3 3r2e4 4r2e2 4r2e3; do
  taskset -c $CPU $BIN/B_bench compare $B.runDense$r $B.runFlintDense$r \
    --export-file $OUT/compare-dense$r.json > $OUT/compare-dense$r.txt 2>&1
  echo "compare $r done"
done
uptime >> $OUT/host.txt
OTHERS=$($BIN/B_bench list | grep -o 'Hex.MvFactorBench.run[A-Za-z0-9]*' | grep -v -E 'Flint|runDense' | sort)
for arm in A B B A; do
  n=$(ls $OUT/others-$arm-*.txt 2>/dev/null | wc -l); n=$((n+1))
  taskset -c $CPU $BIN/${arm}_bench run $OTHERS --export-file $OUT/others-$arm-$n.json > $OUT/others-$arm-$n.txt 2>&1
  echo "others $arm $n done"
done
uptime >> $OUT/host.txt
echo ALLDONE
