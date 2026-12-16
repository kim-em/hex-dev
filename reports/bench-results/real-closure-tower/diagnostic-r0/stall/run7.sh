#!/bin/bash
# DIAGNOSTIC ONLY, NOT D-D-faithful: modified r0, clean arm once, 900 s cap, open-timer stack every 30 s.
set -u
cpu=${HEXR_CPUS%%[,-]*}
echo "cpu $cpu"
exe=.lake/build/bin/hexrealclosure_tower
test -x $exe || exit 1
mkdir -p prof/out7
for arm in clean; do
  echo "== $arm start $(date -u +%T)"
  timeout -s INT 900 taskset -c $cpu $exe functional $arm 5 > prof/out7/$arm.stdout 2> prof/out7/$arm.stderr
  echo "== $arm exit $? end $(date -u +%T)"
done
echo "== done"
