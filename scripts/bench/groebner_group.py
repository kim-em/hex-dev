#!/usr/bin/env python3
"""Retain single-thread whole-process samples for the grouped known-pivot kernel.

Each case leases one CPU (scripts/bench/cpu_lease.py) and runs every arm pinned
to it. Trials are trial-major and alternate the arm order (forward, then
reversed), so adjacent arms swap order between trials. Every completed sample,
failure and timeout is journaled with the host load before and after it. Hex
arms must produce identical complete bases and statistics; msolve bases are
compared with the Hex basis outside the timed process.

Arms are given as NAME=COMMAND-PREFIX; the input path (Hex JSON, or the msolve
input with `.ms` suffix next to it for arms whose name starts with `msolve`)
is appended. msolve arms also receive `-f INPUT -o OUTPUT`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shlex
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease
from scripts.bench.neutral import neutral
from scripts.oracle.groebner_singular import canonical, polynomial


def basis_digest(basis) -> str:
    return hashlib.sha256(json.dumps(canonical(basis)).encode()).hexdigest()


def parse_msolve(path: Path, case: dict):
    data = "".join(line for line in path.read_text().splitlines() if not line.startswith("#")).strip()
    assert data.startswith("[") and data.endswith("]:"), "unexpected msolve output"
    body = data[1:-2].strip()
    return [polynomial(text, case["variables"], case["p"]) for text in body.split(",")] if body else []


def run(command, cpu, out: Path, timeout):
    command = ["taskset", "-c", str(cpu), *command]
    load = os.getloadavg()
    start = time.monotonic_ns()
    with out.open("w") as stdout:
        proc = subprocess.Popen(command, stdout=stdout, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL,
                                env=dict(os.environ, OMP_NUM_THREADS="1"))
        try:
            proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
            return dict(status="timeout", wall_nanos=time.monotonic_ns() - start, load_before=load,
                        load_after=os.getloadavg())
    return dict(status="ok" if proc.returncode == 0 else "failed", returncode=proc.returncode,
                wall_nanos=time.monotonic_ns() - start, load_before=load, load_after=os.getloadavg())


def campaign(path: Path, arms, args, journal, lock):
    case = json.loads(path.read_text())
    cpu, lease = cpu_lease()
    digests, stats = {}, {}
    try:
        for trial in range(args.trials):
            order = arms if trial % 2 == 0 else arms[::-1]
            for name, prefix in order:
                out = args.out / f"{path.stem}.{name}.{trial}"
                if name.startswith("msolve"):
                    command = [*prefix, "-f", str(path.with_suffix(".ms")), "-o", str(out.with_suffix(".basis"))]
                else:
                    command = [*prefix, str(path)]
                record = dict(case=path.stem, arm=name, trial=trial, cpu=cpu,
                              **run(command, cpu, out.with_suffix(".stdout"), args.timeout))
                if record["status"] == "ok":
                    if name.startswith("msolve"):
                        digests.setdefault(name, set()).add(basis_digest(parse_msolve(out.with_suffix(".basis"), case)))
                    else:
                        payload = json.loads(out.with_suffix(".stdout").read_text())
                        digests.setdefault(name, set()).add(basis_digest(payload["basis"]))
                        stats.setdefault(json.dumps(payload["statistics"], sort_keys=True), []).append(name)
                with lock:
                    with journal.open("a") as stream:
                        stream.write(json.dumps(neutral(record)) + "\n")
                print(json.dumps(record), flush=True)
    finally:
        lease.close()
    values = {d for s in digests.values() for d in s}
    return dict(case=path.stem, equal_bases=len(values) == 1, equal_statistics=len(stats) == 1,
                digests={k: sorted(v) for k, v in digests.items()})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--arm", action="append", required=True, help="NAME=COMMAND")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--trials", type=int, default=2)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=600)
    parser.add_argument("cases", type=Path, nargs="+")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    arms = [(a.split("=", 1)[0], shlex.split(a.split("=", 1)[1])) for a in args.arm]
    journal = args.out / "samples.jsonl"
    import threading
    lock = threading.Lock()
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda c: campaign(c, arms, args, journal, lock), args.cases))
    (args.out / "summary.json").write_text(json.dumps(neutral(results), indent=2) + "\n")
    bad = [r["case"] for r in results if not (r["equal_bases"] and r["equal_statistics"])]
    print("mismatched:", bad)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
