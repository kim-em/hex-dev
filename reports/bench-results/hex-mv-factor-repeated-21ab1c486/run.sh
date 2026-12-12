#!/bin/bash
# AB/BA adjacent before/after on the repeated-factor rungs (hex-mv-factor
# factor? and the intSqfDecomp phase rung; hex-mv-gcd intGcd(p, ∂₀p)), then
# Hex-vs-FLINT compare on B, then the dense-EEZ rungs and every other
# registered hex-mv-factor and hex-mv-hensel rung on both arms in the order
# A B B A.
# A = ad6eabff9 (the rungs, without the fix); B = 21ab1c486 (non-coprime
# integer gcd certified by image certificates).
# Run from the repository root; BIN holds {A,B}_{factor,gcd,hensel}.
export HEX_FLINT_BENCH_PYTHON=${HEX_FLINT_BENCH_PYTHON:-/tmp/hexvenv/bin/python}
BIN=${BIN:-/tmp/mvr-ab}
OUT=$1; mkdir -p $OUT
CPU=$(python3 scripts/bench/idle_core.py)
echo "host $(python3 -c 'import sys; sys.path.insert(0, "scripts/bench"); import neutral; print(neutral.host())'), cpu $CPU" > $OUT/host.txt
uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
ab() {  # ab <bench> <namespace> <rung>
  local bench=$1 ns=$2 r=$3
  for blk in 1 2; do
    if [ $blk = 1 ]; then order="A B"; else order="B A"; fi
    for arm in $order; do
      taskset -c $CPU $BIN/${arm}_$bench run $ns.run$r --repeats 5 --max-seconds-per-call 60 \
        --export-file $OUT/ab-$r-blk$blk-$arm.json > $OUT/ab-$r-blk$blk-$arm.txt 2>&1
      echo "$r blk$blk $arm $(grep -m1 median $OUT/ab-$r-blk$blk-$arm.txt)"
    done
  done
}
F=Hex.MvFactorBench; G=Hex.MvGcdBench
for r in 2e2m21 2e4m21 3e2m21 3e2m3 3e1m123 3e3m21 4e1m21 4e1m123 4e2m21; do ab factor $F Repeated$r; done
ab factor $F RepeatedSqf3e2m21
for r in 2e2m21 3e2m21 3e2m3 3e1m123 4e1m21 4e2m21; do ab gcd $G RepeatedGcd$r; done
uptime >> $OUT/host.txt
for r in 2e2m21 2e4m21 3e2m21 3e2m3 3e1m123 3e3m21 4e1m21 4e1m123 4e2m21; do
  taskset -c $CPU $BIN/B_factor compare $F.runRepeated$r $F.runFlintRepeated$r \
    --export-file $OUT/compare-repeated$r.json > $OUT/compare-repeated$r.txt 2>&1
  echo "compare factor $r done"
done
for r in 2e2m21 3e2m21 3e2m3 3e1m123 4e1m21 4e2m21; do
  taskset -c $CPU $BIN/B_gcd compare $G.runRepeatedGcd$r $G.runFlintRepeatedGcd$r \
    --export-file $OUT/compare-gcd$r.json > $OUT/compare-gcd$r.txt 2>&1
  echo "compare gcd $r done"
done
uptime >> $OUT/host.txt
for r in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 DenseSqf3r2e2 DenseSplit3r2e2 DenseSplit4r2e2; do
  ab factor $F $r
done
uptime >> $OUT/host.txt
OTHERS=$($BIN/B_factor list | grep -o 'Hex.MvFactorBench.run[A-Za-z0-9]*' | grep -v -E 'Flint|runDense|runRepeated' | sort -u)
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
