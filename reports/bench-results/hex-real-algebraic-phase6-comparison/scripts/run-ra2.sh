#!/bin/bash
# Usage: run-ra2.sh TAG -- real-algebraic two-block campaign. The three registrations with
# long fixture setup get one shard each; the rest are split round-robin over the other CPUs.
set -u
tag=$1
IFS=',' read -ra parts <<< "$HEXR_CPUS"
cpus=()
for p in "${parts[@]}"; do
  if [[ $p == *-* ]]; then for ((c=${p%-*}; c<=${p#*-}; c++)); do cpus+=($c); done; else cpus+=($p); fi
done
k=${#cpus[@]}
echo "cpus ($k): ${cpus[*]}"
mkdir -p names-ra-$tag
heavy="Hex.RealAlgebraicBench.runRationalCeil Hex.RealAlgebraicBench.runRationalQuotient Hex.RealAlgebraicBench.runRationalRecognition"
i=0
for h in $heavy; do echo "$h" > names-ra-$tag/shard-$i.txt; i=$((i+1)); done
rest=$((k-i))
grep -vxF -e Hex.RealAlgebraicBench.runRationalCeil -e Hex.RealAlgebraicBench.runRationalQuotient \
  -e Hex.RealAlgebraicBench.runRationalRecognition ra-names.txt \
  | awk -v r=$rest -v o=$i '{ print > ("names-ra-'$tag'/shard-" (o + (NR-1)%r) ".txt") }'
for ((s=0; s<k; s++)); do
  python3 scripts/bench/phase6_compare.py collect --blocks 2 --cpu ${cpus[$s]} \
    --baseline /work/w22g-frozen/ra-base --candidate /work/w22g-frozen/ra-cand2 \
    --baseline-cwd /work/w22g-rabase --candidate-cwd /work/w22g-racand2 \
    --out out-ra-$tag/ra-$s --names-file names-ra-$tag/shard-$s.txt > out-ra-$tag-$s.log 2>&1 &
done
wait
for ((s=0; s<k; s++)); do python3 scripts/bench/phase6_compare.py analyze --out out-ra-$tag/ra-$s; done
python3 scripts/bench/phase6_compare.py merge --names-file ra-names.txt --output out-ra-$tag/ra-merged.json out-ra-$tag/ra-*/
echo done
