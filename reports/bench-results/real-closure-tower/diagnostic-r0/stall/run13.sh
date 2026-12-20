#!/bin/bash
# DIAGNOSTIC ONLY, NOT D-D-faithful: reruns of the stall captures with the size describer's gcd check off (DESCGCD=0).
# Three chains on three leased CPUs: sizes (as run8), lever (c) (as run10), capture + micro modes (as run11, run12).
set -u
IFS=, read -ra cpus <<< "$(echo $HEXR_CPUS | tr ' ' ,)"
echo "cpus ${cpus[*]}"
exe=.lake/build/bin/hexrealclosure_tower
test -x $exe || exit 1
export DESCGCD=0
o=prof/out13; mkdir -p $o
( c=${cpus[0]}; echo "== sizes start $(date -u +%T) cpu $c"
  timeout -s INT 600 taskset -c $c $exe functional clean 5 > $o/sizes.stdout 2> $o/sizes.stderr
  echo "== sizes exit $? end $(date -u +%T)" ) &
( c=${cpus[1]}; echo "== leverc start $(date -u +%T) cpu $c"
  CLEARMUL=1 timeout -s INT 900 taskset -c $c $exe functional clean 5 > $o/leverc.stdout 2> $o/leverc.stderr
  echo "== leverc exit $? end $(date -u +%T)" ) &
( c=${cpus[2]}; echo "== capture start $(date -u +%T) cpu $c"
  CLEARMUL=1 CAPTURE=$o/operands.txt timeout -s INT 600 taskset -c $c $exe functional clean 5 > $o/capture.stdout 2> $o/capture.stderr
  echo "== capture exit $? end $(date -u +%T)"
  if test -s $o/operands.txt; then
    for arm in new old; do
      echo "== micro $arm start $(date -u +%T)"
      timeout -s INT 1200 taskset -c $c $exe micro $o/operands.txt $arm >> $o/micro-full.stdout 2>> $o/micro-full.stderr
      echo "== micro $arm exit $? end $(date -u +%T)"
    done
    for arm in prod gcd0; do
      echo "== micro $arm start $(date -u +%T)"
      timeout -s INT 600 taskset -c $c $exe micro $o/operands.txt $arm >> $o/micro-parts.stdout 2>> $o/micro-parts.stderr
      echo "== micro $arm exit $? end $(date -u +%T)"
    done
  fi ) &
wait
echo "== done"
