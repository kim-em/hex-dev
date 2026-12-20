#!/bin/bash
# Factor count at a fixed target for hex-mv-hensel, on one leased CPU.
set -u
# Usage: run.sh OUT_DIR from a tree with hexmvhensel_bench built; HEXR_CPUS names the leased CPU.
out=$(realpath -m "$1"); mkdir -p $out/bin
cp .lake/build/bin/hexmvhensel_bench $out/bin/
H=$out/bin/hexmvhensel_bench; p=Hex.MvHenselBench
echo "head=$(git rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
taskset -c $HEXR_CPUS $H run $p.runGrouped2 $p.runGrouped4 $p.runGrouped6 $p.runGrouped8 \
  --export-file $out/grouped.json > $out/grouped.txt 2>&1
echo "grouped exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
rm -rf $out/bin
