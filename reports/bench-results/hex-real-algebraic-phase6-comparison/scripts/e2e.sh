#!/bin/bash
# End-to-end AB/BA across #11353: A = 211f42abb6 (/work/w22g-ra-a1), B = 55f8e919a1 (/work/w22g-ra-a2).
# Part 1 (lean-bench) and part 3 (RealTactic elaboration) share the first leased CPUs; part 2 uses the rest.
set -u
A=/work/w22g-ra-a1; B=/work/w22g-ra-a2; F=/work/w22g-frozen; out=out-e2e
IFS=',' read -ra parts <<< "$HEXR_CPUS"; cpus=()
for p in "${parts[@]}"; do
  if [[ $p == *-* ]]; then for ((c=${p%-*}; c<=${p#*-}; c++)); do cpus+=($c); done; else cpus+=($p); fi
done
echo "cpus: ${cpus[*]}"; mkdir -p $out
for t in A B; do
  d=$([ $t = A ] && echo $A || echo $B)
  cp $d/.lake/build/bin/hexcad_bench $F/e2e-cad-$t; cp $d/.lake/build/bin/hexrealclosure_bench $F/e2e-rc-$t
done
sha256sum $F/e2e-* > $out/binaries.txt
(cd $A && $F/e2e-cad-A list) > $out/cad-list.txt 2>&1
(cd $A && $F/e2e-rc-A list) > $out/rc-list.txt 2>&1
grep -E 'QE' $out/cad-list.txt | awk '{print $1}' > $out/cad-names.txt
awk '{print $1}' $out/rc-list.txt | grep -E '^Hex' > $out/rc-names.txt
wc -l $out/cad-names.txt $out/rc-names.txt
# Part 1: lean-bench, 4 blocks, on cpus[0] (CAD) and cpus[1] (RealClosure).
python3 scripts/bench/phase6_compare.py collect --blocks 4 --cpu ${cpus[0]} --baseline $F/e2e-cad-A --candidate $F/e2e-cad-B \
  --baseline-cwd $A --candidate-cwd $B --out $out/cad --names-file $out/cad-names.txt > $out/cad.log 2>&1 &
python3 scripts/bench/phase6_compare.py collect --blocks 4 --cpu ${cpus[1]} --baseline $F/e2e-rc-A --candidate $F/e2e-rc-B \
  --baseline-cwd $A --candidate-cwd $B --out $out/rc --names-file $out/rc-names.txt > $out/rc.log 2>&1 &
# Part 3: RealTactic test-corpus elaboration under lake lean, 4 trials AB/BA/AB/BA on cpus[2].
( for trial in 0 1 2 3; do
    order=$([ $((trial % 2)) = 0 ] && echo "A B" || echo "B A")
    for arm in $order; do
      d=$([ $arm = A ] && echo $A || echo $B)
      tmp=$(mktemp -d /var/tmp/w22g-e2e.XXXXXX)
      t0=$(date +%s%N)
      (cd $d && TMPDIR=$tmp taskset -c ${cpus[2]} lake lean HexRealTactic/Tests.lean > /dev/null 2> $tmp/err); rc=$?
      t1=$(date +%s%N)
      echo "{\"trial\": $trial, \"order\": \"${order// /}\", \"arm\": \"$arm\", \"rc\": $rc, \"wall_ns\": $((t1 - t0))}" >> $out/tactic.jsonl
      rm -rf "$tmp"
    done
  done ) &
# Part 2: nra sweep pairs over the 103-instance selection, on the remaining CPUs.
rest=$(IFS=,; echo "${cpus[*]:3}")
HEXR_CPUS=$rest python3 sweep_pairs.py $B pairs --smtlib smtlib-copy --work $out/sweep-work --out $out/sweep.jsonl \
  --base $A --cand $B --names sweep-names.txt --trials 2 --timeout 300 --mem-gb 0 > $out/sweep.log 2>&1 &
wait
python3 scripts/bench/phase6_compare.py analyze --out $out/cad > /dev/null
python3 scripts/bench/phase6_compare.py analyze --out $out/rc > /dev/null
echo done
