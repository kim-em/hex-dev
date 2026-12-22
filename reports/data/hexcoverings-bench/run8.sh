#!/usr/bin/env bash
# Run 8: one lean-bench `compare` of the HexCoverings registrations named, pinned to the CPU
# that scripts/bench/idle_core.py picks (held by flock on /var/tmp/hex-cpu-locks/<cpu>.lock so
# concurrent runs do not share a CPU), under a 32G memory scope. Records the load average and
# uptime before and after. Writes run8<tag>-compare.jsonl, .log and .context.json next to this
# script. Usage, from the repository root of a built tree:
#   reports/data/hexcoverings-bench/run8.sh <tag> <name>...
# with <tag> empty ("") for the first run and "-rerun" for the single unchanged rerun.
set -u
tag=$1; shift
dir=reports/data/hexcoverings-bench
exe=.lake/build/bin/hexcoverings_bench
mkdir -p /var/tmp/hex-cpu-locks
one() {
  local name=compare cpu= c
  local tries=0
  while [ -z "$cpu" ] && [ "$tries" -lt 60 ]; do
    c=$(python3 -I scripts/bench/idle_core.py)
    exec {fd}>"/var/tmp/hex-cpu-locks/$c.lock"
    if flock -n "$fd"; then cpu=$c; else exec {fd}>&-; sleep 2; fi
    tries=$((tries + 1))
  done
  [ -n "$cpu" ] || { echo "no free CPU for $name" >&2; return 1; }
  local base=$dir/run8$tag-$name
  local names=""; for x in "$@"; do names="$names Hex.Coverings.Bench.$x"; done
  local before after start end rc
  before=$(cut -d' ' -f1-3 /proc/loadavg); upb=$(cut -d' ' -f1 /proc/uptime); start=$(date -u +%FT%TZ)
  LEAN_BENCH_HOST=shared-host systemd-run --user --scope --quiet -p MemoryMax=32G -p MemorySwapMax=0 \
    taskset -c "$cpu" "$exe" compare $names --export-file "$base.jsonl" \
    > "$base.log" 2>&1
  rc=$?
  after=$(cut -d' ' -f1-3 /proc/loadavg); upa=$(cut -d' ' -f1 /proc/uptime); end=$(date -u +%FT%TZ)
  exec {fd}>&-
  python3 -I - "$base.context.json" "$*" "$cpu" "$rc" "$before" "$after" "$start" "$end" "$upb" "$upa" <<'PYEOF'
import hashlib, json, pathlib, platform, subprocess, sys
out, name, cpu, rc, before, after, start, end, upb, upa = sys.argv[1:]
paths = [pathlib.Path("bench/HexCoverings/Bench.lean"), pathlib.Path("HexCoverings.lean"),
         *sorted(pathlib.Path("HexCoverings").glob("*.lean")), pathlib.Path("lean-toolchain"),
         pathlib.Path("lake-manifest.json"), pathlib.Path("reports/data/hexcoverings-bench/run8.sh")]
ctx = {
    "registrations": [f"Hex.Coverings.Bench.{x}" for x in name.split()],
    "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    "dirty_tracked": bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"])),
    "host": "shared-host", "cpu": int(cpu), "exit": int(rc),
    "platform": platform.machine(), "toolchain": pathlib.Path("lean-toolchain").read_text().strip(),
    "load_before": before, "load_after": after,
    "uptime_before_s": float(upb), "uptime_after_s": float(upa), "start": start, "end": end,
    "command": f"LEAN_BENCH_HOST=shared-host taskset -c <idle_core cpu> .lake/build/bin/hexcoverings_bench compare " + " ".join(f"Hex.Coverings.Bench.{x}" for x in name.split()) + " --export-file <base>.jsonl",
    "source_sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
}
pathlib.Path(out).write_text(json.dumps(ctx, indent=2) + "\n")
PYEOF
  echo "$name cpu $cpu rc $rc $start $end"
}
one "$@"
