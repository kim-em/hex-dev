#!/bin/bash
# Phase 4 follow-up records for hex-mv-factor on one leased CPU, from a clean tree.
# Usage: run2.sh OUT_DIR from the tree root with hexmvfactor_bench built; HEXR_CPUS names
# the leased CPU; HEX_FLINT_BENCH_PYTHON names an interpreter with python-flint 0.9.0.
#   phases/: the recombination-stress phase rungs and both end-to-end rungs.
#   flint-abba/: the 18 target rungs, each arm alone, four alternating A B B A rounds.
set -u
out=$(realpath -m "$1"); mkdir -p $out/bin $out/phases $out/flint-abba
cp .lake/build/bin/hexmvfactor_bench $out/bin/
F=$out/bin/hexmvfactor_bench; cpu=$HEXR_CPUS
T="systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 taskset -c $cpu"
log() { echo "$1 exit $2 $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt; }
echo "head=$(git rev-parse HEAD) dirty=$(git status --porcelain | wc -l) cpus=$cpu start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg) flint=$($HEX_FLINT_BENCH_PYTHON -I -c 'import flint;print(flint.__version__)' 2>&1)" > $out/meta.txt
p=Hex.MvFactorBench
$T $F run $p.runRecomb3 $p.runRecombSplit3 $p.runRecombScout3 $p.runRecombLift3 $p.runRecombGroup3 \
  $p.runRecomb3Default $p.runRecombScout3Default $p.runRecombLift3Default \
  --export-file $out/phases/phases.json > $out/phases/phases.txt 2>&1; log phases $?
RUNGS="Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 Repeated2e2m21 Repeated2e4m21 Repeated3e2m21 Repeated3e2m3 Repeated3e1m123 Repeated3e3m21 Repeated4e1m21 Repeated4e1m123 Repeated4e2m21"
D=$out/flint-abba
one() { # name file
  $T $F run $1 --export-file $D/$2.json > $D/$2.txt 2>&1; log flint-abba/$2 $?
}
for r in 1 2 3 4; do
  one $p.Flint.runFlintOverhead r$r-overhead
  for g in $RUNGS; do
    if (( r % 2 )); then one $p.run$g r$r-hex-$g; one $p.runFlint$g r$r-flint-$g
    else one $p.runFlint$g r$r-flint-$g; one $p.run$g r$r-hex-$g; fi
  done
done
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
rm -rf $out/bin
# Records cite paths relative to OUT_DIR.
grep -rl "$out/" $out | xargs -r sed -i "s|$out/||g"
