#!/bin/bash
reg=Hex.RankBench.Comparison.Int.DeficientMinusOne.native96
for mode in aslr noaslr; do
  for i in $(seq 0 9); do
    for arm in y1 y2; do
      cd /work/w22g-rk-$arm
      pre=""; [ $mode = noaslr ] && pre="setarch -R"
      ms=$($pre taskset -c $HEXR_CPUS /work/w22g-frozen/rank-$arm run $reg --repeats 3 2>&1 | grep median | awk '{print $2}')
      echo "$mode $i $arm $ms"
    done
  done
done
