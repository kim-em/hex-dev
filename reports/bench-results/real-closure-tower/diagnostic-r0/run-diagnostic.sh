#!/bin/bash
# Modified r0 diagnostic outside the Phase-4 tower and decision D-D: both arms once, 1800 s cap each.
set -u
cpu=${HEXR_CPUS%%[,-]*}
echo "cpu $cpu"
exe=.lake/build/bin/hexrealclosure_tower
test -x $exe || exit 1
mkdir -p prof/out6
for arm in clean eager; do
  echo "== $arm start $(date -u +%T)"
  timeout -s INT 1800 taskset -c $cpu $exe functional $arm 5 > prof/out6/$arm.stdout 2> prof/out6/$arm.stderr
  echo "== $arm exit $? end $(date -u +%T)"
done
echo "== done"
