#!/bin/bash
# Records for the carried error and remainder in the lift.
#
# abba/: adjacent A B B A arms on every hexmvfactor_bench fixed target, pinned
# to one automatically selected CPU, 5 repeats per arm, 60 s cap per call.
# A is hexmvfactor_bench at 37116b868 (exe name dedup); B is the same
# binary at 98c716b0b (exe name stage3). The records' git_commit field is
# the checkout the runs started from, not the binary; exe_name identifies the
# arm.
#
# flint/: Hex-vs-FLINT compare on every dense-EEZ and repeated-factor rung
# with B, preceded by the FLINT framing overhead.
#
# Run from the repository root: A=<bin> B=<bin> run.sh abba; BIN=<bin> run.sh flint
export HEX_FLINT_BENCH_PYTHON=${HEX_FLINT_BENCH_PYTHON:-python3}
export LEAN_BENCH_HOST=${LEAN_BENCH_HOST:-dev-desktop}
OUT=${OUT:-.}/$1; mkdir -p $OUT
CPU=$(python3 scripts/bench/idle_core.py)
echo "host $(python3 -c 'import sys; sys.path.insert(0, "scripts/bench"); import neutral; print(neutral.host())'), cpu $CPU" > $OUT/host.txt
uptime >> $OUT/host.txt; lscpu | grep "Model name" >> $OUT/host.txt
P=Hex.MvFactorBench
if [ "$1" = abba ]; then
  for r in runChoiceLarger runChoiceRule runChoiceSmaller runCoeff16 runCoeff256 \
      runCoeff64 runCount2 runCount4 runCount6 runCount8 runDense2r2e2 \
      runDense2r2e4 runDense2r2e6 runDense2r3e4 runDense3r2e2 runDense3r2e3 \
      runDense3r2e4 runDense4r2e2 runDense4r2e3 runDenseSplit3r2e2 \
      runDenseSplit4r2e2 runDenseSqf3r2e2 runIrredImageOff runIrredImageOn \
      runIrredKronOff runIrredKronOn runLeading2 runLeading3 runPoints runRecomb1 \
      runRecomb2 runRecomb3 runRecomb3Default runRepeated2e2m21 runRepeated2e4m21 \
      runRepeated3e1m123 runRepeated3e2m21 runRepeated3e2m3 runRepeated3e3m21 \
      runRepeated4e1m123 runRepeated4e1m21 runRepeated4e2m21 runRepeatedSqf3e2m21 \
      runSparse4 runSparse8; do
    line="$r"; k=0
    for arm in A B B A; do
      k=$((k+1)); bin=${!arm:?}
      taskset -c $CPU $bin run $P.$r --repeats 5 --max-seconds-per-call 60 \
        --export-file $OUT/$r-$k$arm.json > $OUT/$r-$k$arm.txt 2>&1
      line="$line | $(grep -m1 'median' $OUT/$r-$k$arm.txt | awk '{print $2, $3}')"
    done
    echo "$line" | tee -a $OUT/summary.txt
  done
else
  taskset -c $CPU ${BIN:?} run $P.Flint.runFlintOverhead --repeats 5 \
    --export-file $OUT/overhead.json > $OUT/overhead.txt 2>&1
  for r in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 \
      Repeated2e2m21 Repeated2e4m21 Repeated3e2m21 Repeated3e2m3 Repeated3e1m123 Repeated3e3m21 \
      Repeated4e1m21 Repeated4e1m123 Repeated4e2m21; do
    taskset -c $CPU $BIN compare $P.run$r $P.runFlint$r --repeats 5 --max-seconds-per-call 60 \
      --export-file $OUT/compare-$r.json > $OUT/compare-$r.txt 2>&1
  done
fi
uptime >> $OUT/host.txt
python3 -c 'import sys, pathlib; sys.path.insert(0, "scripts/bench"); import neutral
for p in pathlib.Path(sys.argv[1]).iterdir(): neutral.neutral_file(p)' $OUT
# abba-rerun/ is one unchanged rerun of the inconclusive abba rows (the
# recombination, repeated-factor and sparse targets), with the same loop over
# those targets. flint/rerun-compare-Repeated2e4m21.* is one unchanged rerun
# of that compare.
