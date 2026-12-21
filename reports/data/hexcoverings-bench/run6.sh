#!/usr/bin/env bash
# Run 6: one lean-bench run of each named HexCoverings registration, each on its own leased
# CPU (flock on /var/tmp/hex-cpu-locks/<cpu>.lock, least busy of CPUs 96-191, measured process
# pinned with taskset), under a 32G memory scope. Writes run6<tag>-<name>.jsonl, .log and
# .context.json next to this script. Usage, from the repository root of a built tree:
#   reports/data/hexcoverings-bench/run6.sh <tag> <name>...
# with <tag> empty ("") for the first run and "-rerun" for the single unchanged rerun.
set -u
tag=$1; shift
dir=reports/data/hexcoverings-bench
exe=.lake/build/bin/hexcoverings_bench
mkdir -p /var/tmp/hex-cpu-locks
one() {
  local name=$1 cpu= c
  local cpus
  cpus=$(python3 -I - <<'PYEOF'
import time
def snap():
    d = {}
    for l in open("/proc/stat"):
        f = l.split()
        if f[0].startswith("cpu") and f[0] != "cpu":
            v = list(map(int, f[1:])); d[int(f[0][3:])] = (sum(v), v[3] + v[4])
    return d
a = snap(); time.sleep(1); b = snap()
busy = {c: 1 - (b[c][1] - a[c][1]) / max(1, b[c][0] - a[c][0]) for c in range(96, 192) if c in a}
print(" ".join(str(c) for c in sorted(busy, key=busy.get)))
PYEOF
)
  exec {fd}>/dev/null
  for c in $cpus; do
    exec {fd}>"/var/tmp/hex-cpu-locks/$c.lock"
    if flock -n "$fd"; then cpu=$c; break; fi
    exec {fd}>&-
  done
  [ -n "$cpu" ] || { echo "no free CPU for $name" >&2; return 1; }
  local base=$dir/run6$tag-$name
  local before after start end rc
  before=$(cut -d' ' -f1-3 /proc/loadavg); start=$(date -u +%FT%TZ)
  LEAN_BENCH_HOST=dev-desktop systemd-run --user --scope --quiet -p MemoryMax=32G -p MemorySwapMax=0 \
    taskset -c "$cpu" "$exe" run "Hex.Coverings.Bench.$name" --export-file "$base.jsonl" \
    > "$base.log" 2>&1
  rc=$?
  after=$(cut -d' ' -f1-3 /proc/loadavg); end=$(date -u +%FT%TZ)
  exec {fd}>&-
  python3 -I - "$base.context.json" "$name" "$cpu" "$rc" "$before" "$after" "$start" "$end" <<'PYEOF'
import hashlib, json, pathlib, platform, subprocess, sys
out, name, cpu, rc, before, after, start, end = sys.argv[1:]
paths = [pathlib.Path("bench/HexCoverings/Bench.lean"), pathlib.Path("HexCoverings.lean"),
         *sorted(pathlib.Path("HexCoverings").glob("*.lean")), pathlib.Path("lean-toolchain"),
         pathlib.Path("lake-manifest.json"), pathlib.Path("reports/data/hexcoverings-bench/run6.sh")]
ctx = {
    "registration": f"Hex.Coverings.Bench.{name}",
    "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    "dirty_tracked": bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"])),
    "host": "dev-desktop", "cpu": int(cpu), "exit": int(rc),
    "platform": platform.machine(), "toolchain": pathlib.Path("lean-toolchain").read_text().strip(),
    "load_before": before, "load_after": after, "start": start, "end": end,
    "command": f"LEAN_BENCH_HOST=dev-desktop taskset -c <cpu> .lake/build/bin/hexcoverings_bench run Hex.Coverings.Bench.{name} --export-file <base>.jsonl",
    "source_sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
}
pathlib.Path(out).write_text(json.dumps(ctx, indent=2) + "\n")
PYEOF
  echo "$name cpu $cpu rc $rc $start $end"
}
for name in "$@"; do one "$name" & sleep 3; done
wait
