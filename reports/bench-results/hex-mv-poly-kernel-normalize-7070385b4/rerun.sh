#!/bin/bash
# The one unchanged rerun of the two coverings registrations whose abba/ run
# had a single-sample outlier, A B B A. Usage as run.sh.
set -u
A=$(realpath "$1"); B=$(realpath "$2"); out=$(realpath -m "$3"); mkdir -p $out/binA $out/binB
e=hexcoverings_bench
cp $A/.lake/build/bin/$e $out/binA/; cp $B/.lake/build/bin/$e $out/binB/
echo "A=$(git -C $A rev-parse HEAD) B=$(git -C $B rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
i=0
for arm in A B B A; do
  i=$((i+1)); [ $arm = A ] && t=$A || t=$B
  ( cd $t && taskset -c $HEXR_CPUS $out/bin$arm/$e run Hex.Coverings.Bench.projectRepeated Hex.Coverings.Bench.searchDegreeDrop --outer-trials 1 \
      --export-file $out/$e-$i-$arm.json > $out/$e-$i-$arm.txt 2>&1 )
  echo "$e $i $arm exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
done
rm -rf $out/binA $out/binB
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
