#!/bin/bash
# Degree and pattern endpoints of hex-mv-gcd on one leased CPU.
set -u
# Usage: run.sh OUT_DIR from a tree with hexmvgcd_bench built; HEXR_CPUS names the leased CPU.
out=$(realpath -m "$1"); mkdir -p $out/bin
cp .lake/build/bin/hexmvgcd_bench $out/bin/
G=$out/bin/hexmvgcd_bench; p=Hex.MvGcdBench.Matrix
echo "head=$(git rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
taskset -c $HEXR_CPUS $G run $p.runDenseGcd3d10 $p.runDenseGcd3d20 $p.runRationalGcd3d10 $p.runRationalGcd3d20 $p.runSquarefree5m2357 \
  Hex.MvGcdBench.ComparatorCases.runLeanDense3d5 Hex.MvGcdBench.ComparatorCases.runLeanRational3d5 \
  --export-file $out/endpoints.json > $out/endpoints.txt 2>&1
echo "endpoints exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
rm -rf $out/bin
