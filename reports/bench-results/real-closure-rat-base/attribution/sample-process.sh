#!/bin/bash
# usage: sample-process.sh OUTPREFIX INTERVAL CAP -- cmd...   (samples the command's own process)
out=$1; iv=$2; cap=$3; shift 4
cpu=$(shuf -i 96-191 -n1)
echo "cpu=$cpu load=$(cut -d' ' -f1-3 /proc/loadavg) start=$(date -u +%FT%TZ) cap=$cap cmd=$*" > $out.meta
taskset -c $cpu timeout -s KILL $cap "$@" > $out.stdout 2> $out.stderr &
tpid=$!; n=0
sleep 1
pid=$(pgrep -P $tpid | head -1)
while kill -0 $tpid 2>/dev/null; do
  sleep $iv
  [ -n "$pid" ] && kill -0 $pid 2>/dev/null || continue
  { echo "=== sample $n pid $pid t=$(date -u +%T)"; eu-stack -p $pid 2>&1; } >> $out.stacks; n=$((n+1))
done
wait $tpid; echo "rc=$? end=$(date -u +%FT%TZ) samples=$n" >> $out.meta
