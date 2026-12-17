#!/bin/bash
set -u
out=/work/w22g-bench/prof; mkdir -p $out
for reg in Hex.RankBench.Comparison.Int.DeficientMinusOne.native96 Hex.RankBench.runRowReduceLowRank2At64; do
  for arm in y1 y2 y1 y2; do
    tag=$arm-${reg##*.}
    [ -f $out/$tag.txt ] && tag=$tag-b
    cd /work/w22g-rk-$arm
    perf record -q -F 1999 -o $out/$tag.data -- taskset -c $HEXR_CPUS /work/w22g-frozen/rank-$arm run $reg > $out/$tag.run 2>&1
    perf report -q -i $out/$tag.data --stdio --no-children --sort symbol 2>/dev/null | grep -v '^$' | head -45 > $out/$tag.txt
    perf report -q -i $out/$tag.data --stdio --no-children --sort dso 2>/dev/null | grep -v '^$' | head -8 >> $out/$tag.txt
    rm -f $out/$tag.data
  done
done
echo done
