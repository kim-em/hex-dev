#!/bin/bash
# Usage: rerun.sh LIST OUTDIR BASE CAND BASECWD CANDCWD -- one unchanged two-block rerun per registration, one CPU each.
set -u
list=$1; out=$2; base=$3; cand=$4; bcwd=$5; ccwd=$6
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
  python3 scripts/bench/phase6_compare.py collect --blocks 2 --cpu ${cpus[$i]} \
    --baseline $base --candidate $cand --baseline-cwd $bcwd --candidate-cwd $ccwd \
    --out $out/r-$i --names-file $out/names/r-$i.txt > $out/r-$i.log 2>&1 &
  i=$((i+1))
done < $list
wait
for ((s=0; s<i; s++)); do python3 scripts/bench/phase6_compare.py analyze --out $out/r-$s; done
cat $out/names/r-*.txt > $out/names.txt
python3 scripts/bench/phase6_compare.py merge --names-file $out/names.txt --output $out/merged.json $out/r-*/
echo done
