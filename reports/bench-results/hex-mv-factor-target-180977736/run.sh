#!/bin/bash
# Hex-vs-FLINT compare on every dense-EEZ and repeated-factor rung, the two
# families that carry the SPEC's 25x target. One binary (main), pinned to one
# automatically selected CPU, 5 repeats per arm, 60 s cap per call.
# Run from the repository root; BIN holds main_factor (hexmvfactor_bench at 180977736).
export HEX_FLINT_BENCH_PYTHON=${HEX_FLINT_BENCH_PYTHON:-/tmp/hexvenv/bin/python}
BIN=${BIN:-/tmp/mvfp}
OUT=$1; mkdir -p $OUT
CPU=$(python3 scripts/bench/idle_core.py)
echo "host $(python3 -c 'import sys; sys.path.insert(0, "scripts/bench"); import neutral; print(neutral.host())'), cpu $CPU" > $OUT/host.txt
uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
B=Hex.MvFactorBench
for r in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 \
    Repeated2e2m21 Repeated2e4m21 Repeated3e2m21 Repeated3e2m3 Repeated3e1m123 Repeated3e3m21 \
    Repeated4e1m21 Repeated4e1m123 Repeated4e2m21; do
  taskset -c $CPU $BIN/main_factor compare $B.run$r $B.runFlint$r --repeats 5 --max-seconds-per-call 60 \
    --export-file $OUT/compare-$r.json > $OUT/compare-$r.txt 2>&1
  echo "$r $(grep -A2 'relative median' $OUT/compare-$r.txt | tail -2 | tr '\n' ' ')"
done
uptime >> $OUT/host.txt
python3 -c 'import sys, pathlib; sys.path.insert(0, "scripts/bench"); import neutral
for p in pathlib.Path(sys.argv[1]).iterdir(): neutral.neutral_file(p)' $OUT
echo ALLDONE
