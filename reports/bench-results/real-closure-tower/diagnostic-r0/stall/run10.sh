#!/bin/bash
# DIAGNOSTIC ONLY, NOT D-D-faithful: modified r0, lever (c) clear-denominator r0 products, clean arm once, 900 s cap; then micro-bench of the captured 11x11 product.
set -u
cpu=${HEXR_CPUS%%[,-]*}
echo "cpu $cpu"
exe=.lake/build/bin/hexrealclosure_tower
test -x $exe || exit 1
mkdir -p prof/out10
echo "== clean start $(date -u +%T)"
CLEARMUL=1 CAPTURE=prof/out10/operands.txt timeout -s INT 900 taskset -c $cpu $exe functional clean 5 > prof/out10/clean.stdout 2> prof/out10/clean.stderr
echo "== clean exit $? end $(date -u +%T)"
if test -s prof/out10/operands.txt; then
  for arm in new old; do
    echo "== micro $arm start $(date -u +%T)"
    timeout -s INT 1200 taskset -c $cpu $exe micro prof/out10/operands.txt $arm >> prof/out10/micro.stdout 2>> prof/out10/micro.stderr
    echo "== micro $arm exit $? end $(date -u +%T)"
  done
  if grep -q "MICRO old ms" prof/out10/micro.stdout; then
    for arm in old new; do
      echo "== micro $arm start $(date -u +%T)"
      timeout -s INT 1200 taskset -c $cpu $exe micro prof/out10/operands.txt $arm >> prof/out10/micro.stdout 2>> prof/out10/micro.stderr
      echo "== micro $arm exit $? end $(date -u +%T)"
    done
  fi
fi
echo "== done"
