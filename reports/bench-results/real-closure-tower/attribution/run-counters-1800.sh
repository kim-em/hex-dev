#!/bin/bash
# Instrumented (scratch) tower: per-stage phase counters; one arm at a time.
set -u
cpu=${HEXR_CPUS%%[,-]*}
echo "cpu $cpu"
exe=.lake/build/bin/hexrealclosure_tower
test -x $exe || exit 1
mkdir -p prof/out5
for arm in eager; do
  tag=$arm
  echo "== $tag start $(date -u +%T)"
  timeout -s INT 1800 taskset -c $cpu $exe functional $arm 3 > prof/out5/$tag.stdout 2> prof/out5/$tag.stderr
  echo "== $tag exit $? end $(date -u +%T)"
done
echo "== done"
