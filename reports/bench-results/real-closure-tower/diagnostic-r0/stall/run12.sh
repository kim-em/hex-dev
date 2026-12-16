#!/bin/bash
# DIAGNOSTIC ONLY, NOT D-D-faithful: attribution of lever (c) on the captured 11x11 r0 product: cleared products and sums, then one normalization.
set -u
cpu=${HEXR_CPUS%%[,-]*}
echo "cpu $cpu"
exe=.lake/build/bin/hexrealclosure_tower
test -x $exe || exit 1
mkdir -p prof/out12
for arm in prod gcd0; do
  echo "== micro $arm start $(date -u +%T)"
  timeout -s INT 600 taskset -c $cpu $exe micro prof/out11/operands.txt $arm >> prof/out12/micro.stdout 2>> prof/out12/micro.stderr
  echo "== micro $arm exit $? end $(date -u +%T)"
done
echo "== done"
