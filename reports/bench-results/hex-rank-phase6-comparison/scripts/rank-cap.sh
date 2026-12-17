#!/bin/bash
# Raised-cap AB/BA (2 blocks, 1 repeat, 1800 s per call) for the two Rat native256 comparisons, base vs cand.
set -u
F=/work/w22g-frozen; P=/work/w22g-rabench/scripts/bench/phase6_compare.py; out=out-rank-cap
IFS=',' read -ra cpus <<< "$(echo $HEXR_CPUS | tr -s ',' ',')"
echo "cpus: ${cpus[*]}"; mkdir -p $out/names; i=0
for n in Hex.RankBench.Comparison.Rat.Dense.native256 Hex.RankBench.Comparison.Rat.DeficientMinusOne.native256; do
  s=$(echo $n | cut -d. -f5); echo $n > $out/names/$s.txt
  python3 $P collect --blocks 2 --cpu ${cpus[$i]} --baseline $F/rank-base --candidate $F/rank-cand \
    --baseline-cwd /work/w22g-rbase --candidate-cwd /work/w22g-rcand --out $out/$s --names-file $out/names/$s.txt \
    --extra --max-seconds-per-call 1800 --repeats 1 > $out/$s.log 2>&1 &
  i=$((i+1))
done
wait
for d in $out/*/; do [ -f $d/runs.json ] && python3 $P analyze --out $d > /dev/null; done
echo done
