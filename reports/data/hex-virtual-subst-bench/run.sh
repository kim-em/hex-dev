#!/usr/bin/env bash
# One lean-bench run of each named HexVirtualSubst registration with its declared schedule.
# The registrations run one at a time on one CPU chosen by scripts/bench/idle_core.py at
# start, pinning only the measured process, under a 32G memory scope. (Runs 1 and 2 used four
# concurrent workers on distinct CPUs; set workers=4 to reproduce that.) Writes <run>-<name>.jsonl, .log and
# .context.json next to this script. Usage, from the repository root of a built tree:
#   reports/data/hex-virtual-subst-bench/run.sh <run> <name>...
# with <run> "run1" for the first run, "run1-rerun" for its single unchanged rerun and "run2" for
# the run after a model correction.
set -u
run=$1; shift
dir=reports/data/hex-virtual-subst-bench
exe=.lake/build/bin/hexvirtualsubst_bench
workers=1
taken=""
pick() {
  python3 -I - "$taken" <<'PYEOF'
import sys
sys.path.insert(0, "scripts/bench")
import idle_core
taken = frozenset(int(c) for c in sys.argv[1].split())
print(idle_core.pick(avoid=idle_core.AVOID | taken))
PYEOF
}
one() {
  local name=$1 cpu=$2
  local base=$dir/$run-$name
  local before after start end rc
  before=$(cut -d' ' -f1-3 /proc/loadavg); start=$(date -u +%FT%TZ)
  LEAN_BENCH_HOST=dev-desktop systemd-run --user --scope --quiet -p MemoryMax=32G -p MemorySwapMax=0 \
    taskset -c "$cpu" "$exe" run "Hex.VirtualSubst.Bench.$name" --export-file "$base.jsonl" \
    > "$base.log" 2>&1
  rc=$?
  after=$(cut -d' ' -f1-3 /proc/loadavg); end=$(date -u +%FT%TZ)
  python3 -I - "$base.context.json" "$name" "$cpu" "$rc" "$before" "$after" "$start" "$end" <<'PYEOF'
import hashlib, json, pathlib, platform, subprocess, sys
out, name, cpu, rc, before, after, start, end = sys.argv[1:]
paths = [pathlib.Path("bench/HexVirtualSubst/Bench.lean"), pathlib.Path("HexVirtualSubst.lean"),
         *sorted(pathlib.Path("HexVirtualSubst").glob("*.lean")), pathlib.Path("lean-toolchain"),
         pathlib.Path("lake-manifest.json"), pathlib.Path("reports/data/hex-virtual-subst-bench/run.sh")]
ctx = {
    "registration": f"Hex.VirtualSubst.Bench.{name}",
    "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    "dirty_tracked": bool(subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"])),
    "host": "dev-desktop", "cpu": int(cpu), "exit": int(rc),
    "platform": platform.machine(), "toolchain": pathlib.Path("lean-toolchain").read_text().strip(),
    "load_before": before, "load_after": after, "start": start, "end": end,
    "command": f"LEAN_BENCH_HOST=dev-desktop taskset -c <cpu> .lake/build/bin/hexvirtualsubst_bench run Hex.VirtualSubst.Bench.{name} --export-file <base>.jsonl",
    "source_sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
}
pathlib.Path(out).write_text(json.dumps(ctx, indent=2) + "\n")
PYEOF
  echo "$name cpu $cpu rc $rc $start $end"
}
names=("$@")
for ((w = 0; w < workers; w++)); do
  cpu=$(pick); taken="$taken $cpu"
  ( for ((i = w; i < ${#names[@]}; i += workers)); do one "${names[$i]}" "$cpu"; done ) &
done
wait
