#!/usr/bin/env python3
"""Adjacent AB/BA Phase-6 comparison of two frozen SignDet bench executables.

Four trial-major blocks; even blocks run baseline then candidate, odd blocks
candidate then baseline, for each selected workload in turn, on the CPU(s) in
the inherited affinity. Every export, stream and exit code is retained. The
pinned export guard (hexsturm_compare_exports) applies LeanBench's ten-percent
rule to the four exports per arm.
"""
import argparse, hashlib, json, os, subprocess, sys, time
from pathlib import Path

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", required=True)
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--guard", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--fixed", default="", help="comma list of fixed workloads")
    ap.add_argument("--target", action="append", default=[],
                    help="NAME=NANOS matched inner-work target for both arms")
    ap.add_argument("workloads", nargs="+")
    a = ap.parse_args()
    out = Path(a.out); out.mkdir(parents=True, exist_ok=False)
    fixed = set(filter(None, a.fixed.split(",")))
    targets = dict(t.split("=") for t in a.target)
    bins = {"baseline": a.baseline, "candidate": a.candidate}
    env = {**os.environ, "LEAN_ABORT_ON_PANIC": "1", "LEAN_BENCH_HOST": ""}
    ctx = {"workloads": a.workloads, "fixed": sorted(fixed), "targets": targets,
           "binaries": {k: {"path": v, "sha256": sha(v)} for k, v in bins.items()},
           "guard_sha256": sha(a.guard), "affinity": sorted(os.sched_getaffinity(0)),
           "order": "trial-major; AB on even blocks, BA on odd blocks", "commands": []}
    def save(): (out / "context.json").write_text(json.dumps(ctx, indent=1) + "\n")
    def run(cmd, stem):
        rec = {"cmd": cmd, "stem": stem, "start": time.time(), "load_before": os.getloadavg()}
        with open(out / (stem + ".stdout"), "w") as so, open(out / (stem + ".stderr"), "w") as se:
            rec["returncode"] = subprocess.run(cmd, stdout=so, stderr=se, env=env).returncode
        rec.update(end=time.time(), load_after=os.getloadavg())
        ctx["commands"].append(rec); save()
        return rec["returncode"]
    save()
    for arm, b in bins.items():
        if run([b, "verify", *a.workloads], arm + "-verify"):
            ctx["status"] = "verify-failed"; save(); return 1
    for block in range(4):
        for i, name in enumerate(a.workloads):
            order = ("baseline", "candidate") if block % 2 == 0 else ("candidate", "baseline")
            for arm in order:
                cmd = [bins[arm], "run", name]
                if name not in fixed: cmd += ["--outer-trials", "1"]
                if name in targets: cmd += ["--target-inner-nanos", targets[name]]
                cmd += ["--export-file", str(out / f"{block}-{i}-{arm}.json")]
                run(cmd, f"{block}-{i}-{arm}")
            print(f"block {block} {name} done", flush=True)
    verdicts = []
    for i, name in enumerate(a.workloads):
        paths = [str(out / f"{t}-{i}-{arm}.json") for arm in ("baseline", "candidate") for t in range(4)]
        code = run([a.guard, str(out / f"guard-{i}.json"), *paths], f"guard-{i}")
        verdicts.append({"workload": name, "guard": code})
    ctx["verdicts"] = verdicts; ctx["status"] = "completed"; save()
    print(json.dumps(verdicts, indent=1))
    return 0

if __name__ == "__main__":
    sys.exit(main())
