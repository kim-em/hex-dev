#!/usr/bin/env python3
"""Adjacent AB/BA campaign of two frozen `hexgroebner_compute` builds.

`run` leases one CPU, then runs block 0 as A,B and block 1 as B,A for every
case, retaining every completed process: candidate and wall nanoseconds,
child peak RSS, the host load average before and after each process, exit
status and the SHA-256 of the complete reduced basis and of the statistics.
`summarize` recomputes per-pair B/A ratios from those samples, checks that
every pair has identical bases and logical counters (except those named by
`--may-differ`) and prints equal-family geometric means.
"""
import argparse
import hashlib
import json
import math
import os
import platform
import subprocess
import sys
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease  # noqa: E402
from scripts.bench.neutral import host, neutral  # noqa: E402


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args):
    suite = json.loads(args.suite.read_text())
    cases = {c["name"]: c for c in suite["cases"]}
    names = args.cases.split(",")
    limits = []
    for key, value in suite["protocol"]["hex_limits"].items():
        limits += [f"--{key}", str(value)]
    arms = {"A": args.a.resolve(), "B": args.b.resolve()}
    out = args.output
    out.mkdir(parents=True, exist_ok=False)
    cpu, lease = cpu_lease()
    os.sched_setaffinity(0, {cpu})
    meta = dict(cpu=cpu, host=host(), cpus=os.cpu_count(), kernel=platform.release(),
                binaries={k: dict(path=str(v), sha256=sha(v.read_bytes())) for k, v in arms.items()},
                limits=limits, cases=[cases[n] for n in names], env=dict(MIMALLOC_ALLOW_THP="0"),
                started=time.time())
    (out / "metadata.json").write_text(json.dumps(neutral(meta), indent=1) + "\n")
    env = dict(os.environ, MIMALLOC_ALLOW_THP="0", OMP_NUM_THREADS="1")
    with (out / "samples.jsonl").open("a") as journal:
        for block, order in ((0, "AB"), (1, "BA")):
            for name in names:
                path = args.suite.parent / cases[name]["input"]
                for arm in order:
                    load = os.getloadavg()
                    start = time.monotonic_ns()
                    child = subprocess.Popen([str(arms[arm]), *limits, str(path)],
                                             stdout=subprocess.PIPE, env=env, close_fds=False)
                    timer = threading.Timer(args.timeout, child.kill)
                    timer.start()
                    stdout = child.stdout.read()
                    _, status, usage = os.wait4(child.pid, 0)
                    timer.cancel()
                    child.returncode = os.waitstatus_to_exitcode(status)
                    wall = time.monotonic_ns() - start
                    rss = usage.ru_maxrss
                    record = dict(case=name, block=block, arm=arm, status=child.returncode,
                                  wall_nanos=wall, load_before=load, load_after=os.getloadavg(),
                                  children_max_rss_kib=rss)
                    try:
                        result = json.loads(stdout)
                        record["kind"] = result.get("kind")
                        record["candidate_nanos"] = result.get("candidateNanos")
                        record["statistics"] = result.get("statistics")
                        record["basis_sha256"] = sha(json.dumps(result.get("basis")).encode())
                    except ValueError:
                        record["kind"] = "unparsed"
                    journal.write(json.dumps(neutral(record)) + "\n")
                    journal.flush()
                    print(name, block, arm, record.get("kind"), record.get("candidate_nanos"), flush=True)
    lease.close()


def gm(values):
    values = list(values)
    return math.exp(sum(map(math.log, values)) / len(values))


def summarize(args):
    rows, failures = [], []
    for directory in args.campaigns:
        meta = json.loads((directory / "metadata.json").read_text())
        family = {c["name"]: c["family"] for c in meta["cases"]}
        field = {c["name"]: c["p"] for c in meta["cases"]}
        samples = [json.loads(line) for line in (directory / "samples.jsonl").read_text().splitlines()]
        index = {(s["case"], s["block"], s["arm"]): s for s in samples}
        for case in family:
            for block in (0, 1):
                a, b = index.get((case, block, "A")), index.get((case, block, "B"))
                if not a or not b or a.get("kind") != "unchecked_candidate" or b.get("kind") != "unchecked_candidate":
                    failures.append((directory.name, case, block))
                    continue
                if a["basis_sha256"] != b["basis_sha256"]:
                    raise SystemExit(f"bases differ: {case} block {block}")
                for key in a["statistics"]:
                    if a["statistics"][key] != b["statistics"][key] and key not in args.may_differ.split(","):
                        raise SystemExit(f"{key} differs: {case} block {block}")
                rows.append(dict(campaign=directory.name, case=case, family=family[case], p=field[case],
                                 candidate=b["candidate_nanos"] / a["candidate_nanos"],
                                 process=b["wall_nanos"] / a["wall_nanos"],
                                 a_candidate=a["candidate_nanos"], b_candidate=b["candidate_nanos"]))
    families = sorted({r["family"] for r in rows})
    result = dict(pairs=len(rows), failures=failures, families={})
    for f in families:
        fam = [r for r in rows if r["family"] == f]
        result["families"][f] = dict(pairs=len(fam), candidate=gm(r["candidate"] for r in fam),
                                     process=gm(r["process"] for r in fam))
    result["equal_family_candidate"] = gm(v["candidate"] for v in result["families"].values())
    result["equal_family_process"] = gm(v["process"] for v in result["families"].values())
    result["cases"] = {}
    for case in sorted({r["case"] for r in rows}):
        rs = [r for r in rows if r["case"] == case]
        result["cases"][case] = dict(pairs=len(rs), candidate=gm(r["candidate"] for r in rs),
                                     process=gm(r["process"] for r in rs),
                                     a_candidate_seconds=[r["a_candidate"] / 1e9 for r in rs],
                                     b_candidate_seconds=[r["b_candidate"] / 1e9 for r in rs])
    print(json.dumps(result, indent=1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    r = sub.add_parser("run")
    r.add_argument("--suite", type=Path, required=True)
    r.add_argument("--cases", required=True, help="comma-separated case names")
    r.add_argument("--a", type=Path, required=True)
    r.add_argument("--b", type=Path, required=True)
    r.add_argument("--output", type=Path, required=True)
    r.add_argument("--timeout", type=float, default=300)
    s = sub.add_parser("summarize")
    s.add_argument("campaigns", type=Path, nargs="+")
    s.add_argument("--may-differ", default="", help="comma-separated counters allowed to differ")
    args = parser.parse_args()
    run(args) if args.command == "run" else summarize(args)


if __name__ == "__main__":
    main()
