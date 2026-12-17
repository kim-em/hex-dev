#!/bin/bash
# The one unchanged rerun of the abba3 rungs slower in both B arms, A B B A.
# Usage: rerun3.sh A_TREE B_TREE OUT_DIR; HEXR_CPUS names the leased CPU.
set -u
A=$(realpath "$1"); B=$(realpath "$2"); out=$(realpath -m "$3"); mkdir -p $out/binA $out/binB
for e in hexcoverings_bench hexvirtualsubst_bench; do cp $A/.lake/build/bin/$e $out/binA/; cp $B/.lake/build/bin/$e $out/binB/; done
echo "A=$(git -C $A rev-parse HEAD) B=$(git -C $B rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
i=0
for arm in A B B A; do
  i=$((i+1)); [ $arm = A ] && t=$A || t=$B
  ( cd $t && taskset -c $HEXR_CPUS $out/bin$arm/hexcoverings_bench run Hex.Coverings.Bench.checkRepeatedRoots Hex.Coverings.Bench.searchDegreeDrop Hex.Coverings.Bench.checkInterleaved --outer-trials 1 \
      --export-file $out/hexcoverings_bench-$i-$arm.json > $out/hexcoverings_bench-$i-$arm.txt 2>&1 )
  echo "hexcoverings_bench $i $arm exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
  ( cd $t && taskset -c $HEXR_CPUS $out/bin$arm/hexvirtualsubst_bench run --filter table --outer-trials 1 \
      --export-file $out/hexvirtualsubst_bench-$i-$arm.json > $out/hexvirtualsubst_bench-$i-$arm.txt 2>&1 )
  echo "hexvirtualsubst_bench $i $arm exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
done
rm -rf $out/binA $out/binB
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
