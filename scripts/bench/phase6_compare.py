#!/usr/bin/env python3
"""Phase-6 regression comparison of two builds of one LeanBench executable.

The baseline executable is a fresh build of a committed benchmark baseline
source; the candidate is a build of the current source. For every selected
registration the two arms run adjacently in alternating blocks, AB then BA
(`--blocks 2`, the default) or AB, BA, AB, BA (`--blocks 4`), each arm one
ordinary `run` with its declared configuration, both on the same single
leased CPU. Every completed export, stdout and stderr is
retained, with the host name and home directories scrubbed; nothing is
discarded or retried by the collector.

`analyze` applies LeanBench's ten-percent baseline threshold to paired
per-call medians. A parameter is compared only when every block supplies a
valid observation in both arms. With two blocks:

* regression: both candidate/baseline ratios exceed 1.10;
* inconclusive: exactly one ratio exceeds 1.10;
* pass: otherwise.

With four blocks:

* regression: the median of the four ratios exceeds 1.10 and at least three
  of the four ratios exceed 1.10;
* inconclusive: the median exceeds 1.10 otherwise;
* pass: otherwise.

The block count is recorded in `selection.json` at collection time, so the
rule is fixed before any timing is seen. One unchanged rerun is allowed for
an inconclusive registration; both collections are retained.

A registration fails validation (verdict `invalid`) when any arm exits
nonzero, has a failed or budget-truncated row, fails its declared expected
hash, or lacks the registration; it is `incomplete` when a parameter is
verdict-eligible in some arm or block but not in every run. Result hashes
are compared per parameter across arms and reported for review; a difference
does not change the timing verdict, and each must be explained. A
registration takes its worst parameter verdict. `merge` combines shard
analyses and checks that they cover the declared selection exactly once.
"""
from __future__ import annotations

import argparse
import gzip
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import time

os.environ.setdefault("HEX_BENCH_HOST", "shared-host")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from neutral import host as neutral_host, neutral_text  # noqa: E402

THRESHOLD = 1.10
ORDERS = {2: ("AB", "BA"), 4: ("AB", "BA", "AB", "BA")}
ROLE = {"A": "baseline", "B": "candidate"}


def registrations(exe: str) -> list[str]:
    out = subprocess.run([exe, "list"], check=True, capture_output=True, text=True).stdout
    return [line.split()[0] for line in out.splitlines()
            if line.startswith("  ") and line.split()]


def scrub_text(text: str) -> str:
    text = neutral_text(text)
    return re.sub(r"\bip-\d+-\d+-\d+-\d+(\.[\w-]+)*", neutral_host(), text)


def scrub_json(path: Path) -> None:
    data = json.loads(path.read_text())
    envs = [data.get("env")] + [r.get("env") for r in data.get("results", [])]
    for env in envs:
        if isinstance(env, dict) and "hostname" in env:
            env["hostname"] = neutral_host()
    path.write_text(scrub_text(json.dumps(data, indent=1, sort_keys=True)) + "\n")


def gz(path: Path) -> None:
    with gzip.GzipFile(str(path) + ".gz", "wb", mtime=0) as dst:
        dst.write(path.read_bytes())
    path.unlink()


def finish(stem: Path) -> None:
    export = Path(str(stem) + ".json")
    if export.exists():
        scrub_json(export)
        gz(export)
    for suffix in (".stdout", ".stderr"):
        p = Path(str(stem) + suffix)
        p.write_text(scrub_text(p.read_text(errors="replace")))
        gz(p)


def run_arm(exe: str, cwd: str, name: str, stem: Path, cpu: str, extra: list[str]) -> dict:
    cmd = ["taskset", "-c", cpu, exe, "run", name,
           "--export-file", str(stem.resolve()) + ".json", *extra]
    load = os.getloadavg()
    start = time.time()
    with open(str(stem) + ".stdout", "w") as out, open(str(stem) + ".stderr", "w") as err:
        code = subprocess.run(cmd, stdout=out, stderr=err, cwd=cwd).returncode
    return {"exit": code, "cpu": cpu, "load_start": [round(x, 2) for x in load],
            "wall_seconds": round(time.time() - start, 3)}


def collect(args: argparse.Namespace) -> None:
    out = Path(args.out)
    if out.exists() and any(out.iterdir()):
        sys.exit(f"{out} is not empty; use a fresh directory for every collection")
    leased = set()
    for part in os.environ.get("HEXR_CPUS", "").split(","):
        if re.fullmatch(r"\d+-\d+", part):
            lo, hi = map(int, part.split("-"))
            leased |= set(range(lo, hi + 1))
        elif re.fullmatch(r"\d+", part):
            leased.add(int(part))
    if args.cpu not in leased:
        sys.exit(f"--cpu {args.cpu} is not a leased CPU (HEXR_CPUS={os.environ.get('HEXR_CPUS')!r})")
    cpus = str(args.cpu)
    orders = ORDERS[args.blocks]
    os.sched_setaffinity(0, {args.cpu})
    out.mkdir(parents=True, exist_ok=True)
    names = Path(args.names_file).read_text().split()
    arms = {"A": (args.baseline, args.baseline_cwd), "B": (args.candidate, args.candidate_cwd)}
    available = {arm: set(registrations(exe)) for arm, (exe, _) in arms.items()}
    (out / "selection.json").write_text(json.dumps({
        "names": names, "orders": orders, "extra_run_args": args.extra,
        "absent": {ROLE[a]: [n for n in names if n not in available[a]] for a in arms}},
        indent=1) + "\n")
    log = []
    for index, name in enumerate(names):
        for block, order in enumerate(orders):
            stems = []
            for arm in order:
                stem = out / f"{index:04d}-{block}-{ROLE[arm]}"
                record = run_arm(*arms[arm], name, stem, cpus, args.extra)
                record.update(name=name, block=block, order=order, role=ROLE[arm],
                              stem=stem.name)
                log.append(record)
                stems.append(stem)
            for stem in stems:
                finish(stem)
            (out / "runs.json").write_text(json.dumps(log, indent=1) + "\n")


def load(path: Path) -> list[dict]:
    if not path.exists():
        return []
    with gzip.open(path, "rt") as f:
        return json.load(f).get("results", [])


def observe(result: dict | None, code: int) -> dict:
    """Validated per-parameter per-call medians and hashes of one arm."""
    problems = []
    if code != 0:
        problems.append(f"exit {code}")
    if result is None:
        return {"problems": problems + ["registration missing from export"],
                "times": {}, "hashes": {}, "eligible_seen": set(), "rows": set()}
    if result.get("budget_truncated"):
        problems.append("budget truncated")
    check = (result.get("expected_hash_check") or {}).get("status", "unset")
    if check not in ("unset", "match"):
        problems.append(f"expected hash {check}")
    points = result.get("points", [])
    schedule = (result.get("config") or {}).get("param_schedule") or {}
    declared = schedule.get("params") if isinstance(schedule.get("params"), list) else []
    rows = {p.get("param") for p in points}
    for param in declared:
        if param not in rows:
            problems.append(f"declared param {param} has no row")
    for p in points:
        if p.get("status") != "ok":
            problems.append(f"row status {p.get('status')} at {p.get('param', 'fixed')}")
    hashes: dict[int, set[str]] = {}
    times: dict[int, float] = {}
    if result.get("kind") == "fixed":
        if result.get("hashes_agree") is False:
            problems.append("repeat hashes disagree")
        hashes[0] = {p["result_hash"] for p in points if p.get("result_hash")}
        if result.get("median_nanos") and not problems:
            times[0] = float(result["median_nanos"])
        return {"problems": problems, "times": times, "hashes": hashes,
                "eligible_seen": set(times), "rows": {0} if points else set()}
    eligible = {p["param"] for p in points if p.get("status") == "ok"
                and p.get("part_of_verdict") and not p.get("below_signal_floor")}
    for p in points:
        if p.get("result_hash"):
            hashes.setdefault(p["param"], set()).add(p["result_hash"])
    summaries = {s["param"]: float(s["median_per_call_nanos"])
                 for s in result.get("trial_summaries", [])}
    for param in eligible:
        if param in summaries:
            times[param] = summaries[param]
        else:
            values = [float(p["per_call_nanos"]) for p in points
                      if p["param"] == param and p.get("status") == "ok"]
            times[param] = statistics.median(values)
    return {"problems": problems, "times": times, "hashes": hashes, "eligible_seen": eligible,
            "rows": rows}


def analyze(args: argparse.Namespace) -> int:
    out = Path(args.out)
    selection = json.loads((out / "selection.json").read_text())
    runs = json.loads((out / "runs.json").read_text())
    orders = selection["orders"]
    if [list(o) for o in ORDERS.values()].count(list(orders)) != 1:
        sys.exit(f"{out}: unsupported block schedule {orders!r}")
    exits = {(r["name"], r["block"], r["role"]): r["exit"] for r in runs}
    rows = []
    for index, name in enumerate(selection["names"]):
        problems: list[str] = []
        per_block = []
        for block in range(len(orders)):
            arm = {}
            for role in ("baseline", "candidate"):
                key = (name, block, role)
                if key not in exits:
                    problems.append(f"block {block} {role} not run")
                    arm[role] = observe(None, -1)
                    continue
                found = [r for r in load(out / f"{index:04d}-{block}-{role}.json.gz")
                         if r.get("function") == name]
                arm[role] = observe(found[0] if found else None, exits[key])
                problems += [f"block {block} {role}: {p}" for p in arm[role]["problems"]]
            per_block.append(arm)
        seen = set().union(*(a[r]["eligible_seen"] for a in per_block for r in a))
        measured = set().union(*(a[r]["rows"] for a in per_block for r in a))
        excluded = sorted(measured - seen)
        params, hash_differences = [], []
        incomplete = []
        for param in sorted(seen):
            pairs = [(a["baseline"]["times"].get(param), a["candidate"]["times"].get(param))
                     for a in per_block]
            if any(x is None or y is None for x, y in pairs):
                incomplete.append(param)
                continue
            ratios = [y / x for x, y in pairs]
            med = statistics.median(ratios)
            over = sum(r > THRESHOLD for r in ratios)
            if len(ratios) == 2:
                verdict = ("regression" if over == 2
                           else "inconclusive" if over == 1 else "pass")
            else:
                verdict = ("regression" if med > THRESHOLD and over >= 3
                           else "inconclusive" if med > THRESHOLD else "pass")
            params.append({"param": param, "ratios": [round(r, 4) for r in ratios],
                           "median_ratio": round(med, 4), "verdict": verdict})
            base = set().union(*(a["baseline"]["hashes"].get(param, set()) for a in per_block))
            cand = set().union(*(a["candidate"]["hashes"].get(param, set()) for a in per_block))
            if base and cand and base != cand:
                hash_differences.append({"param": param, "baseline": sorted(base),
                                         "candidate": sorted(cand)})
        verdicts = {p["verdict"] for p in params}
        overall = ("invalid" if problems else
                   "regression" if "regression" in verdicts else
                   "incomplete" if incomplete or not params else
                   "inconclusive" if "inconclusive" in verdicts else "pass")
        rows.append({"name": name, "verdict": overall, "problems": problems,
                     "incomplete_params": incomplete, "excluded_params": excluded,
                     "hash_differences": hash_differences,
                     "params": params})
    summary = {
        "rule": ("per parameter with two valid pairs (AB, BA): regression if both paired "
                 "candidate/baseline ratios > 1.10; inconclusive if exactly one is; else pass."
                 if len(orders) == 2 else
                 "per parameter with four valid pairs: regression if the median paired "
                 "candidate/baseline ratio > 1.10 and >= 3 of 4 ratios > 1.10; inconclusive if "
                 "the median > 1.10 otherwise; else pass.")
                + " invalid: a failed, truncated, hash-guard-failing or missing arm; "
                  "incomplete: a parameter without a pair in every block.",
        "counts": {v: sum(r["verdict"] == v for r in rows)
                   for v in ("pass", "inconclusive", "incomplete", "invalid", "regression")},
        "hash_differences": [r["name"] for r in rows if r["hash_differences"]],
        "registrations": rows,
    }
    text = json.dumps(summary, indent=1) + "\n"
    if args.check:
        return 0 if (out / "analysis.json").read_text() == text else 1
    (out / "analysis.json").write_text(text)
    print(json.dumps(summary["counts"]))
    return 0


def merge(args: argparse.Namespace) -> int:
    declared = Path(args.names_file).read_text().split()
    rows = []
    for shard in args.shards:
        rows += json.loads((Path(shard) / "analysis.json").read_text())["registrations"]
    covered = [r["name"] for r in rows]
    missing = sorted(set(declared) - set(covered))
    extra = sorted(set(covered) - set(declared))
    duplicated = sorted({n for n in covered if covered.count(n) > 1})
    summary = {
        "declared": len(declared), "missing": missing, "undeclared": extra,
        "duplicated": duplicated,
        "counts": {v: sum(r["verdict"] == v for r in rows)
                   for v in ("pass", "inconclusive", "incomplete", "invalid", "regression")},
        "not_pass": [{k: r[k] for k in ("name", "verdict", "problems", "incomplete_params")}
                     | {"params": [p for p in r["params"] if p["verdict"] != "pass"]}
                     for r in rows if r["verdict"] != "pass"],
        "hash_differences": [r["name"] for r in rows if r["hash_differences"]],
    }
    text = json.dumps(summary, indent=1) + "\n"
    if args.check:
        return 0 if Path(args.output).read_text() == text else 1
    Path(args.output).write_text(text)
    print(json.dumps(summary["counts"]), "missing", len(missing), "duplicated", len(duplicated))
    return 0 if not (missing or extra or duplicated) else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("collect")
    c.add_argument("--baseline", required=True)
    c.add_argument("--candidate", required=True)
    c.add_argument("--baseline-cwd", required=True)
    c.add_argument("--candidate-cwd", required=True)
    c.add_argument("--out", required=True)
    c.add_argument("--names-file", required=True)
    c.add_argument("--cpu", type=int, required=True, help="one CPU of the hexr lease")
    c.add_argument("--blocks", type=int, choices=(2, 4), default=2,
                   help="2: AB, BA; 4: AB, BA, AB, BA")
    c.add_argument("--extra", nargs=argparse.REMAINDER, default=[])
    a = sub.add_parser("analyze")
    a.add_argument("--out", required=True)
    a.add_argument("--check", action="store_true")
    m = sub.add_parser("merge")
    m.add_argument("--names-file", required=True)
    m.add_argument("--output", required=True)
    m.add_argument("--check", action="store_true")
    m.add_argument("shards", nargs="+")
    args = parser.parse_args()
    if args.cmd == "collect":
        collect(args)
        return 0
    return analyze(args) if args.cmd == "analyze" else merge(args)


if __name__ == "__main__":
    sys.exit(main())
