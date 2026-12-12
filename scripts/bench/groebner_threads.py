#!/usr/bin/env python3
"""Retain thread-scaling samples of the unchecked F4 driver and msolve.

Each case leases the largest requested number of CPUs. An arm with N threads
is pinned to the first N leased CPUs; Hex uses `--threads N` and msolve
`-t N`. Trials are trial-major and alternate the arm order (forward, then
reversed), so adjacent arms swap order between trials. Every completed sample,
failure and timeout is journaled with the host load before and after it.
Complete reduced bases are compared across every arm outside the timed
process; Hex logical counters must also agree across thread counts.
Certificate generation and checking are excluded.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease
from scripts.bench.neutral import neutral, uname
from scripts.oracle.groebner_singular import canonical, expression, polynomial

LIMIT = str(2**50)
HEX_LIMITS = ["--work", LIMIT, "--packed-bytes", LIMIT, "--monomials", LIMIT, "--pairs", LIMIT,
              "--rounds", LIMIT, "--matrix-entries", LIMIT, "--matrix-rows", LIMIT,
              "--basis", LIMIT, "--variables", "1000000", "--batch-size", "1024",
              "--binary-pivots", "true", "--delayed-reduction", "true"]


def msolve_input(case: dict, path: Path) -> None:
    lines = [",".join(f"x{i}" for i in range(case["variables"])), str(case["p"])]
    lines.append(",\n".join(expression(f) for f in case["generators"]))
    path.write_text("\n".join(lines) + "\n")


def basis_digest(basis) -> str:
    return hashlib.sha256(json.dumps(canonical(basis)).encode()).hexdigest()


def parse_msolve(path: Path, case: dict):
    data = "".join(line for line in path.read_text().splitlines() if not line.startswith("#")).strip()
    assert data.startswith("[") and data.endswith("]:"), "unexpected msolve output"
    body = data[1:-2].strip()
    return [polynomial(text, case["variables"], case["p"]) for text in body.split(",")] if body else []


def run_one(command, cpus, timeout, out: Path):
    # Affinity and the address-space limit are applied by exec'd launchers, not
    # a preexec_fn: cases run on concurrent Python threads, where forking and
    # running Python code before exec can deadlock.
    command = ["taskset", "-c", ",".join(map(str, cpus)), "prlimit", f"--as={32 * 2**30}", "--", *command]
    env = dict(os.environ, MIMALLOC_ALLOW_THP="0", OMP_NUM_THREADS=str(len(cpus)))
    load = os.getloadavg()
    start = time.monotonic_ns()
    with (out.with_suffix(".stdout")).open("w") as stdout:
        proc = subprocess.Popen(command, stdout=stdout, stderr=subprocess.DEVNULL, env=env)
        try:
            _, status, usage = os.wait4(proc.pid, 0) if timeout is None else wait_timeout(proc, timeout)
        except subprocess.TimeoutExpired:
            proc.kill()
            _, status, usage = os.wait4(proc.pid, 0)
            return dict(status="timeout", wall_nanos=time.monotonic_ns() - start, load_before=load,
                        load_after=os.getloadavg(), peak_rss_kib=usage.ru_maxrss)
    elapsed = time.monotonic_ns() - start
    code = os.waitstatus_to_exitcode(status)
    return dict(status="ok" if code == 0 else "failed", returncode=code, wall_nanos=elapsed,
                load_before=load, load_after=os.getloadavg(), peak_rss_kib=usage.ru_maxrss,
                user_seconds=usage.ru_utime, system_seconds=usage.ru_stime)


def wait_timeout(proc, timeout):
    deadline = time.monotonic() + timeout
    while True:
        pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            return pid, status, usage
        if time.monotonic() > deadline:
            raise subprocess.TimeoutExpired(proc.args, timeout)
        time.sleep(0.01)


def campaign(case_path: Path, args, threads, journal, lock):
    case = json.loads(case_path.read_text())
    name = case_path.stem
    work = args.out / name
    work.mkdir(parents=True, exist_ok=True)
    leases = [cpu_lease() for _ in range(max(threads))]
    cpus = [cpu for cpu, _ in leases]
    try:
        ms = work / "input.ms"
        if args.msolve:
            msolve_input(case, ms)
        arms = [("hex", t) for t in threads] + ([("msolve", t) for t in threads] if args.msolve else [])
        bases, counters = {}, {}
        expected = digests = hex_runs = hex_statistics = 0
        for trial in range(args.trials):
            order = arms if trial % 2 == 0 else list(reversed(arms))
            for position, (program, t) in enumerate(order):
                prefix = work / f"{program}-t{t}-trial{trial}"
                if program == "hex":
                    command = [str(args.hex), *HEX_LIMITS, "--threads", str(t), str(case_path)]
                else:
                    command = [str(args.msolve), "-g", "2", "-t", str(t), "-l", "2", "-v", "0",
                               "-f", str(ms), "-o", str(prefix.with_suffix(".basis"))]
                record = dict(case=name, p=case["p"], program=program, threads=t, trial=trial,
                              position=position, cpus=cpus[:t], command=command)
                expected += 1
                record.update(run_one(command, cpus[:t], args.timeout, prefix))
                if record["status"] == "ok":
                    if program == "hex":
                        payload = json.loads(prefix.with_suffix(".stdout").read_text())
                        record["kind"] = payload["kind"]
                        if payload["kind"] == "unchecked_candidate":
                            record["candidate_nanos"] = payload["candidateNanos"]
                            record["basis_sha256"] = basis_digest(payload["basis"])
                            record["statistics"] = payload["statistics"]
                            counters.setdefault(json.dumps(payload["statistics"], sort_keys=True), []).append(t)
                    else:
                        record["basis_sha256"] = basis_digest(parse_msolve(prefix.with_suffix(".basis"), case))
                    if "statistics" in record:
                        hex_statistics += 1
                    if "basis_sha256" in record:
                        digests += 1
                        bases.setdefault(record["basis_sha256"], []).append(f"{program}-{t}")
                prefix.with_suffix(".stdout").unlink(missing_ok=True)
                prefix.with_suffix(".basis").unlink(missing_ok=True)
                with lock:
                    with journal.open("a") as stream:
                        stream.write(json.dumps(neutral(record)) + "\n")
                        stream.flush()
                        os.fsync(stream.fileno())
                hex_runs += program == "hex"
                print(name, program, t, trial, record["status"],
                      f"{record['wall_nanos']/1e9:.3f}s", flush=True)
        # Equality claims need every arm to have produced a basis (and every
        # Hex arm its statistics); a failed or timed-out arm is a mismatch.
        return dict(case=name, equal_bases=len(bases) == 1 and digests == expected, bases=bases,
                    equal_counters=len(counters) == 1 and hex_statistics == hex_runs, cpus=cpus)
    finally:
        for _, lease in leases:
            lease.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hex", type=Path, required=True)
    parser.add_argument("--msolve", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--threads", default="1,2,4,8,16")
    parser.add_argument("--trials", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=300)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("cases", type=Path, nargs="+")
    args = parser.parse_args()
    threads = [int(t) for t in args.threads.split(",")]
    args.out.mkdir(parents=True, exist_ok=True)
    journal = args.out / "samples.jsonl"
    import threading
    lock = threading.Lock()
    host = dict(cpus=os.cpu_count(), uname=uname(), cpu_model=next((l.split(":",1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), None),
                hex_sha256=hashlib.sha256(args.hex.read_bytes()).hexdigest(),
                msolve_sha256=hashlib.sha256(args.msolve.read_bytes()).hexdigest() if args.msolve else None,
                threads=threads, trials=args.trials, jobs=args.jobs, started=time.time())
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda c: campaign(c, args, threads, journal, lock), args.cases))
    host["finished"] = time.time()
    (args.out / "summary.json").write_text(json.dumps(neutral(dict(host=host, cases=results)), indent=2) + "\n")
    bad = [r["case"] for r in results if not (r["equal_bases"] and r["equal_counters"])]
    print("mismatches:", bad or "none")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
