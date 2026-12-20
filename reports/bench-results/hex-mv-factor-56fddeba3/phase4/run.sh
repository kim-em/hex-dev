#!/bin/bash
# Phase-4 scientific run for hex-mv-factor on one leased CPU.
# Usage: run.sh OUT_DIR, from a tree with hexmvfactor_bench built; HEXR_CPUS names the leased CPU;
# HEX_FLINT_BENCH_PYTHON names an interpreter with python-flint 0.9.0.
set -u
out=$(realpath -m "$1"); mkdir -p $out/bin
cp .lake/build/bin/hexmvfactor_bench $out/bin/
F=$out/bin/hexmvfactor_bench
T="systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 taskset -c $HEXR_CPUS"
log() { echo "$1 exit $2 $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt; }
echo "head=$(git rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg) flint=$($HEX_FLINT_BENCH_PYTHON -I -c 'import flint;print(flint.__version__)' 2>&1)" > $out/meta.txt
p=Hex.MvFactorBench
# Every registration, Hex and FLINT arms, in registration order.
$T $F run --filter $p --export-file $out/factor-all.json > $out/factor-all.txt 2>&1; log factor-all $?
# The SPEC's comparator groups (performance target), each in both orders.
for e in Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 \
         Repeated2e2m21 Repeated2e4m21 Repeated3e2m21 Repeated3e2m3 Repeated3e1m123 Repeated3e3m21 \
         Repeated4e1m21 Repeated4e1m123 Repeated4e2m21; do
  $T $F compare $p.run$e $p.runFlint$e --export-file $out/compare-$e.json > $out/compare-$e.txt 2>&1; log compare-$e $?
  $T $F compare $p.runFlint$e $p.run$e --export-file $out/compare-$e-rev.json > $out/compare-$e-rev.txt 2>&1; log compare-$e-rev $?
done
# Orientation groups: agreement with FLINT on the other families, and the paired-route rungs.
for pr in "runLeading3 runFlintLeading3" "runCount8 runFlintCount8" "runRecomb3 runFlintRecomb3" \
          "runPoints runFlintPoints" "runChoiceRule runFlintChoice" "runSparse8 runFlintSparse8" \
          "runChoiceLarger runChoiceSmaller" "runIrredImageOff runIrredImageOn" "runRecomb3 runRecomb3Default"; do
  set -- $pr
  $T $F compare $p.$1 $p.$2 --export-file $out/orient-$1-$2.json > $out/orient-$1-$2.txt 2>&1; log orient-$1-$2 $?
done
$T $F run $p.Flint.runFlintOverhead --export-file $out/flint-overhead.json > $out/flint-overhead.txt 2>&1; log flint-overhead $?
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
rm -rf $out/bin
