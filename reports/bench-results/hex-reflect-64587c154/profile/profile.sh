#!/bin/bash
# Profiles runConvertChar3 at n = 8 and n = 12 on one leased CPU, from the repository root,
# after `lake build hexreflect_bench`. Writes the lean-bench output and the self-time
# report by symbol (user cycles) to this directory.
d=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d "$PWD/.prof-tmp.XXXXXX")
{ echo "commit $(git rev-parse HEAD)"; echo "cpus ${HEXR_CPUS:-unpinned}"; grep -m1 "model name" /proc/cpuinfo
  perf --version; cat /proc/loadavg; date -u +%FT%TZ; } > "$d/context.txt"
for n in 8 12; do
  LEAN_BENCH_HOST=shared-build-host perf record -q -F 4000 -e cycles:u -o "$t/p$n.data" -- \
    .lake/build/bin/hexreflect_bench run Hex.ReflectBench.runConvertChar3 \
    --param-floor $n --param-ceiling $n --param-schedule auto --outer-trials 4 > "$d/run-$n.txt" 2>&1
  perf report -i "$t/p$n.data" --stdio --no-children --sort symbol 2>/dev/null \
    | grep -v '^#' | grep -v '^$' | sed -n 1,40p > "$d/symbols-$n.txt"
done
rm -rf "$t"
for f in "$d"/run-*.txt "$d"/symbols-*.txt; do
  HEX_BENCH_HOST=shared-build-host python3 -c 'import sys; from pathlib import Path; from scripts.bench import neutral; neutral.neutral_file(Path(sys.argv[1]))' "$f"
done
date -u +%FT%TZ >> "$d/context.txt"
