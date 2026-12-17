#!/bin/bash
# Usage: bisect.sh LIST OUT PAIRS... where PAIR = name:baseBin:baseCwd:candBin:candCwd.
# One CPU per registration; each CPU runs every pair for its registration in order.
set -u
list=$1; out=$2; shift 2
pairs=("$@")
IFS=',' read -ra parts <<< "$HEXR_CPUS"
cpus=()
for p in "${parts[@]}"; do
  if [[ $p == *-* ]]; then for ((c=${p%-*}; c<=${p#*-}; c++)); do cpus+=($c); done; else cpus+=($p); fi
done
echo "cpus: ${cpus[*]}"
mkdir -p $out/names
i=0
while read -r n; do
  [ -z "$n" ] && continue
  echo "$n" > $out/names/r-$i.txt
  ( for pr in "${pairs[@]}"; do
      IFS=':' read -r pn bb bc cb cc <<< "$pr"
      python3 scripts/bench/phase6_compare.py collect --blocks ${BLOCKS:-2} --cpu ${cpus[$i]} \
        --baseline $bb --candidate $cb --baseline-cwd $bc --candidate-cwd $cc \
        --out $out/$pn/r-$i --names-file $out/names/r-$i.txt > $out/$pn-r-$i.log 2>&1
    done ) &
  i=$((i+1))
done < $list
wait
for pr in "${pairs[@]}"; do
  pn=${pr%%:*}
  for ((s=0; s<i; s++)); do python3 scripts/bench/phase6_compare.py analyze --out $out/$pn/r-$s > /dev/null; done
  cat $out/names/r-*.txt > $out/names.txt
  echo "== $pn"; python3 scripts/bench/phase6_compare.py merge --names-file $out/names.txt --output $out/$pn-merged.json $out/$pn/r-*/
done
echo done
