#!/bin/bash
reg=Hex.RankBench.Comparison.Int.DeficientMinusOne.native96
for arm in base:/work/w22g-rbase x2:/work/w22g-rk-x2 y1:/work/w22g-rk-y1 y2:/work/w22g-rk-y2 y4:/work/w22g-rk-y4 cand:/work/w22g-rcand; do
  n=${arm%%:*}; d=${arm#*:}; cd $d
  r=""; for i in 1 2 3; do r="$r $(setarch -R taskset -c $HEXR_CPUS /work/w22g-frozen/rank-$n run $reg --repeats 3 2>&1 | grep median | awk '{print $2}')"; done
  a=""; for i in 1 2 3 4 5 6; do a="$a $(taskset -c $HEXR_CPUS /work/w22g-frozen/rank-$n run $reg --repeats 3 2>&1 | grep median | awk '{print $2}')"; done
  echo "$n noaslr:$r | aslr:$a"
done
