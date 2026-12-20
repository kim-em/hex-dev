#!/bin/bash
# Instrumented (scratch) tower: per-stage phase counters; one arm at a time.
set -u
cpu=${HEXR_CPUS%%[,-]*}
echo "cpu $cpu"
exe=.lake/build/bin/hexrealclosure_tower
test -x $exe || exit 1
mkdir -p prof/out4
for st in 2 3; do for arm in eager; do
  tag=$arm-$st
  echo "== $tag start $(date -u +%T)"
  timeout -s INT 300 taskset -c $cpu $exe functional $arm $st > prof/out4/$tag.stdout 2> prof/out4/$tag.stderr
  echo "== $tag exit $? end $(date -u +%T)"
done; done
echo "== done"
