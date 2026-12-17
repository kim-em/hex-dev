#!/bin/bash
set -u
out=/work/w22g-bench/prof/stat.tsv; : > $out
reg=Hex.RankBench.Comparison.Int.DeficientMinusOne.native96
for i in $(seq 0 15); do
  for arm in $([ $((i % 2)) = 0 ] && echo "y1 y2" || echo "y2 y1"); do
    cd /work/w22g-rk-$arm
    perf stat -x, -e task-clock,page-faults,context-switches,cpu-migrations,instructions:u,cycles:u -o /work/w22g-bench/prof/s.tmp -- taskset -c $HEXR_CPUS /work/w22g-frozen/rank-$arm run $reg --repeats 1 > /work/w22g-bench/prof/r.tmp 2>&1
    ms=$(grep -E 'repeat 0' /work/w22g-bench/prof/r.tmp | awk '{print $3}')
    st=$(grep -v '^#' /work/w22g-bench/prof/s.tmp | grep -v '^$' | awk -F, '{printf "%s=%s ", $3, $1}')
    echo -e "$i\t$arm\t$ms\t$st" >> $out
  done
done
rm -f /work/w22g-bench/prof/s.tmp /work/w22g-bench/prof/r.tmp
echo done
