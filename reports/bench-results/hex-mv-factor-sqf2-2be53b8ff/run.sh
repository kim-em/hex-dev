#!/bin/bash
# AB/BA adjacent before/after on the dense-EEZ rungs and the phase rungs,
# then Hex-vs-FLINT compare on B, then every other registered hex-mv-factor
# and hex-mv-hensel rung on both arms in the order A B B A.
# A = 8f8c89de4 (main); B = this branch (integer squarefree decomposition,
# two-factor stage product).
# Run from the repository root; BIN holds A_factor, B_factor, A_hensel, B_hensel.
export HEX_FLINT_BENCH_PYTHON=${HEX_FLINT_BENCH_PYTHON:-/tmp/hexvenv/bin/python}
BIN=${BIN:-/tmp/sqf2-ab}
OUT=$1; mkdir -p $OUT
CPU=$(python3 scripts/bench/idle_core.py)
echo "host $(python3 -c 'import sys; sys.path.insert(0, "scripts/bench"); import neutral; print(neutral.host())'), cpu $CPU" > $OUT/host.txt
uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
B=Hex.MvFactorBench
for r in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 DenseSqf3r2e2 DenseSplit3r2e2 DenseSplit4r2e2; do
  for blk in 1 2; do
    if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
    for arm in $order; do
      taskset -c $CPU $BIN/${arm}_factor run $B.run$r --repeats 5 --max-seconds-per-call 60 \
        --export-file $OUT/ab-$r-blk$blk-$arm.json > $OUT/ab-$r-blk$blk-$arm.txt 2>&1
      echo "$r blk$blk $arm $(grep -m1 median $OUT/ab-$r-blk$blk-$arm.txt)"
    done
  done
done
uptime >> $OUT/host.txt
for r in 2r2e2 2r2e4 2r2e6 2r3e4 3r2e2 3r2e3 3r2e4 4r2e2 4r2e3; do
  taskset -c $CPU $BIN/B_factor compare $B.runDense$r $B.runFlintDense$r \
    --export-file $OUT/compare-dense$r.json > $OUT/compare-dense$r.txt 2>&1
  echo "compare $r done"
done
uptime >> $OUT/host.txt
OTHERS=$($BIN/B_factor list | grep -o 'Hex.MvFactorBench.run[A-Za-z0-9]*' | grep -v -E 'Flint|runDense' | sort -u)
HENSEL=$($BIN/B_hensel list | grep -o 'Hex.MvHenselBench.run[A-Za-z0-9]*' | sort -u)
for arm in A B B A; do
  n=$(ls $OUT/others-$arm-*.txt 2>/dev/null | wc -l); n=$((n+1))
  taskset -c $CPU $BIN/${arm}_factor run $OTHERS --export-file $OUT/others-$arm-$n.json > $OUT/others-$arm-$n.txt 2>&1
  taskset -c $CPU $BIN/${arm}_hensel run $HENSEL --export-file $OUT/hensel-$arm-$n.json > $OUT/hensel-$arm-$n.txt 2>&1
  echo "others $arm $n done"
done
uptime >> $OUT/host.txt
python3 -c 'import sys, pathlib; sys.path.insert(0, "scripts/bench"); import neutral
for p in pathlib.Path(sys.argv[1]).iterdir(): neutral.neutral_file(p)' $OUT
echo ALLDONE
