#!/bin/bash
# Hex-vs-FLINT compare on every dense-EEZ and repeated-factor rung, with the
# FLINT arm timing only fmpz_mpoly_factor on a prepared polynomial. One binary
# (hexmvfactor_bench at 6a9d8c92f, whose Hex arm is main's), pinned to one
# automatically selected CPU, 5 repeats per arm, 60 s cap per call. The
# framing overhead of one driver request is measured before and after.
# Run from the repository root; BIN holds the binary.
export HEX_FLINT_BENCH_PYTHON=${HEX_FLINT_BENCH_PYTHON:-python3}
export LEAN_BENCH_HOST=${LEAN_BENCH_HOST:-dev-desktop}
BIN=${BIN:?}
OUT=$1; mkdir -p $OUT
CPU=$(python3 scripts/bench/idle_core.py)
echo "host $(python3 -c 'import sys; sys.path.insert(0, "scripts/bench"); import neutral; print(neutral.host())'), cpu $CPU" > $OUT/host.txt
uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
B=Hex.MvFactorBench
taskset -c $CPU $BIN run $B.runFlintOverhead --repeats 5 > $OUT/overhead-1.txt 2>&1
for r in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 \
    Repeated2e2m21 Repeated2e4m21 Repeated3e2m21 Repeated3e2m3 Repeated3e1m123 Repeated3e3m21 \
    Repeated4e1m21 Repeated4e1m123 Repeated4e2m21; do
  taskset -c $CPU $BIN compare $B.run$r $B.runFlint$r --repeats 5 --max-seconds-per-call 60 \
    --export-file $OUT/compare-$r.json > $OUT/compare-$r.txt 2>&1
  echo "$r $(grep -A2 'relative median' $OUT/compare-$r.txt | tail -2 | tr '\n' ' ')"
done
taskset -c $CPU $BIN run $B.runFlintOverhead --repeats 5 > $OUT/overhead-2.txt 2>&1
uptime >> $OUT/host.txt
python3 -c 'import sys, pathlib; sys.path.insert(0, "scripts/bench"); import neutral
for p in pathlib.Path(sys.argv[1]).iterdir(): neutral.neutral_file(p)' $OUT
echo ALLDONE
