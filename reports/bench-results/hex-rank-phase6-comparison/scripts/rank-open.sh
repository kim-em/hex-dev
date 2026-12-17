#!/bin/bash
# 4-block AB/BA for the two open Rank names over base->cand (their rerun) and every adjacent arm pair.
set -u
F=/work/w22g-frozen; P=/work/w22g-rabench/scripts/bench/phase6_compare.py; out=out-rank-open
IFS=',' read -ra parts <<< "$HEXR_CPUS"; cpus=()
for p in "${parts[@]}"; do
  if [[ $p == *-* ]]; then for ((c=${p%-*}; c<=${p#*-}; c++)); do cpus+=($c); done; else cpus+=($p); fi
done
echo "cpus (${#cpus[@]}): ${cpus[*]}"
declare -A cwd=([base]=/work/w22g-rbase [x1]=/work/w22g-rk-x1 [x2]=/work/w22g-rk-x2 [y1]=/work/w22g-rk-y1 [y2]=/work/w22g-rk-y2 [y3]=/work/w22g-rk-y3 [y4]=/work/w22g-rk-y4 [cand]=/work/w22g-rcand)
pairs=("base cand" "base x1" "x1 x2" "x2 y1" "y1 y2" "y3 y4" "y4 cand")
names=(Hex.RankBench.Quotient.prepareDeficient Hex.RankBench.Quotient.produceDeficient)
mkdir -p $out/names
i=0
for pr in "${pairs[@]}"; do
  read a b <<< "$pr"
  for n in "${names[@]}"; do
    s=${n##*.}; echo $n > $out/names/$a-$b-$s.txt
    c=${cpus[$i]}; i=$((i+1))
    python3 $P collect --blocks 4 --cpu $c --baseline $F/rank-$a --candidate $F/rank-$b \
      --baseline-cwd ${cwd[$a]} --candidate-cwd ${cwd[$b]} --out $out/$a-$b-$s \
      --names-file $out/names/$a-$b-$s.txt --extra --signal-floor-multiplier 1.0 > $out/$a-$b-$s.log 2>&1 &
  done
done
wait
for d in $out/*/; do [ -f $d/runs.json ] && python3 $P analyze --out $d > /dev/null; done
echo done
