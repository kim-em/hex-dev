#!/bin/bash
# Phase-6 paired regression: A = recorded baseline revision 420e084ba (A), B = branch head (B).
# Every registration of hexmvgcd_bench and hexmvhensel_bench, adjacent arms, A B B A, one leased CPU.
set -u
out=reports/bench-results/hex-mv-gcd-hensel-regression-420e084ba; rm -rf $out; mkdir -p $out/binA $out/binB
exes="hexmvgcd_bench hexmvhensel_bench"
for e in $exes; do cp A/.lake/build/bin/$e $out/binA/; cp B/.lake/build/bin/$e $out/binB/; done
echo "A=$(git -C A rev-parse HEAD) B=$(git -C B rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
for e in $exes; do
  i=0
  for arm in A B B A; do
    i=$((i+1))
    ( cd tree-$( [ $arm = A ] && echo heap || echo main ) && \
      taskset -c $HEXR_CPUS $out/bin$arm/$e run --filter Hex --outer-trials 1 \
        --export-file $out/$e-$i-$arm.json > $out/$e-$i-$arm.txt 2>&1 )
    echo "$e $i $arm exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
  done
done
rm -rf $out/binA $out/binB
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
