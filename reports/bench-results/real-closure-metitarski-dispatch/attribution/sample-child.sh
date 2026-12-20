#!/bin/bash
# usage: sample-child.sh OUTPREFIX INTERVAL -- cmd...   (samples every descendant whose cmdline has _child)
out=$1; iv=$2; shift 3
cpu=$(shuf -i 96-191 -n1)
echo "cpu=$cpu load=$(cut -d' ' -f1-3 /proc/loadavg) start=$(date -u +%FT%TZ) cmd=$*" > $out.meta
taskset -c $cpu "$@" > $out.stdout 2> $out.stderr &
pid=$!; n=0
while kill -0 $pid 2>/dev/null; do
  sleep $iv
  for c in $(pgrep -P $pid); do
    grep -q _child /proc/$c/cmdline 2>/dev/null || continue
    { echo "=== sample $n child $c"; eu-stack -p $c 2>&1; } >> $out.stacks; n=$((n+1))
  done
done
wait $pid; echo "rc=$? end=$(date -u +%FT%TZ) samples=$n" >> $out.meta
