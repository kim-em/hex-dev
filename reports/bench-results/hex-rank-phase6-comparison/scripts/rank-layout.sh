#!/bin/bash
# Layout evidence (ASLR off) for the Rank non-pass names, and the fixed-floor rerun of unmeasured names.
# Usage: rank-layout.sh   (run from a directory holding rank-nonpass.txt and rank-unmeasured.txt)
set -u
F=/work/w22g-frozen; P=/work/w22g-rabench/scripts/bench/phase6_compare.py; out=out-rank-layout
IFS=',' read -ra parts <<< "$HEXR_CPUS"; cpus=()
for p in "${parts[@]}"; do
  if [[ $p == *-* ]]; then for ((c=${p%-*}; c<=${p#*-}; c++)); do cpus+=($c); done; else cpus+=($p); fi
done
k=${#cpus[@]}; echo "cpus ($k): ${cpus[*]}"
mkdir -p $out/names $F/nx
for a in base y1 y2; do printf '#!/bin/sh\nexec setarch -R %s/rank-%s "$@"\n' $F $a > $F/nx/rank-$a; chmod +x $F/nx/rank-$a; done
rm -f $out/names/*.txt
awk -v k=$k -v o=$out '{ print > (o "/names/nx-" (NR-1)%k ".txt") }' rank-nonpass.txt
awk -v k=$k -v o=$out '{ print > (o "/names/ff-" (NR-1)%k ".txt") }' rank-unmeasured.txt
X="--extra --signal-floor-multiplier 1.0"
for ((s=0; s<k; s++)); do
  ( c=${cpus[$s]}
    if [ -f $out/names/nx-$s.txt ]; then
      python3 $P collect --blocks 2 --cpu $c --baseline $F/nx/rank-base --candidate $F/nx/rank-y1 --baseline-cwd /work/w22g-rbase --candidate-cwd /work/w22g-rk-y1 --out $out/L1-base-y1/r-$s --names-file $out/names/nx-$s.txt $X > $out/L1-$s.log 2>&1
      python3 $P collect --blocks 2 --cpu $c --baseline $F/nx/rank-y1 --candidate $F/nx/rank-y2 --baseline-cwd /work/w22g-rk-y1 --candidate-cwd /work/w22g-rk-y2 --out $out/L2-y1-y2/r-$s --names-file $out/names/nx-$s.txt $X > $out/L2-$s.log 2>&1
    fi
    if [ -f $out/names/ff-$s.txt ]; then
      python3 $P collect --blocks 2 --cpu $c --baseline $F/rank-base --candidate $F/rank-cand --baseline-cwd /work/w22g-rbase --candidate-cwd /work/w22g-rcand --out $out/FF-base-cand/r-$s --names-file $out/names/ff-$s.txt $X > $out/FF-$s.log 2>&1
    fi ) &
done
wait
for pn in L1-base-y1 L2-y1-y2 FF-base-cand; do
  for d in $out/$pn/r-*; do python3 $P analyze --out $d > /dev/null; done
  nf=rank-nonpass.txt; [ $pn = FF-base-cand ] && nf=rank-unmeasured.txt
  echo "== $pn"; python3 $P merge --names-file $nf --output $out/$pn-merged.json $out/$pn/r-*/
done
rm -rf $F/nx
echo done
