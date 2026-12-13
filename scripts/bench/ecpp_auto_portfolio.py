#!/usr/bin/env python3
"""Whole-tactic `primality?` with and without `HexECPPTheory.Auto`.

For each subject of the frozen portfolio corpus, two fresh modules elaborate
`theorem t : Nat.Prime N := by primality?` on one leased CPU:

* `P`: HexIntFactor, HexECPPTheory.Compact and HexPrimalityTheory.NormNum;
* `A`: the same imports plus HexECPPTheory.Auto.

The arms run adjacently, alternating `PA`/`AP` order from case to case. Each
suggestion is then replayed verbatim in a fresh module importing only
`HexECPPTheory.Compact`, after an import-only baseline module `B`. Every
completed sample, error and operational timeout is retained in the output.
Default Lean options are used; nothing raises `maxHeartbeats`.

Usage: ecpp_auto_portfolio.py OUTPUT [--jobs N] [--only ID,...] [--limit SECONDS]
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "bench"))
from cpu_lease import cpu_lease  # noqa: E402

CORPUS = ROOT / "reports" / "ecpp" / "auto" / "portfolio-corpus-v1.tsv"
SCRATCH = "HexECPPTheory.Exp10674"
FOLDER = ROOT / "HexECPPTheory" / "Exp10674"
IMPORTS = "import HexIntFactor\nimport HexECPPTheory.Compact\nimport HexPrimalityTheory.NormNum\n"
MEASURE = """set_option trace.hex.primality.suggestion true
open Lean Elab Tactic in
elab "measured " t:tactic : tactic => do
  let beats ← IO.getNumHeartbeats
  let start ← IO.monoNanosNow
  try evalTactic t finally
    logInfo m!"MEASURE {(← IO.getNumHeartbeats) - beats} {(← IO.monoNanosNow) - start}"
"""
LEASE = None
CPU = None


def corpus() -> list[dict]:
    rows = []
    for line in CORPUS.read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        ident, stratum, digits, bits, subject = line.split("\t")
        rows.append(dict(id=ident, stratum=stratum, digits=int(digits), bits=int(bits),
                         subject=subject))
    return rows


def init() -> None:
    global LEASE, CPU
    CPU, LEASE = cpu_lease()
    os.sched_setaffinity(0, {CPU})


def build(name: str, source: str, limit: float) -> dict:
    path = FOLDER / (name + ".lean")
    path.write_text(source)
    start = time.monotonic_ns()
    try:
        p = subprocess.run(["lake", "build", f"+{SCRATCH}.{name}"], cwd=ROOT,
                           capture_output=True, text=True, timeout=limit)
        output = p.stdout + p.stderr
        status = "ok" if p.returncode == 0 else "error"
    except subprocess.TimeoutExpired as e:
        output = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        status = "timeout"
    wall = time.monotonic_ns() - start
    rec = dict(status=status, wall_ns=wall)
    m = re.search(r"MEASURE (\d+) (\d+)", output)
    if m:
        rec["heartbeats"], rec["tactic_ns"] = int(m.group(1)), int(m.group(2))
    rec["phases"] = re.findall(r"\[hex\.primality\.suggestion\] (.*)", output)
    s = re.search(r"Try this:\n  \[apply\] (.*?)(?=\n(?:info:|warning:|error:|✔|ℹ|✖|⚠|Build|Some)|\Z)",
                  output, re.S)
    if s:
        rec["suggestion"] = s.group(1).strip()
    e = re.search(r"error: [^\n]*?:\d+:\d+: (.*?)(?=\n(?:info:|warning:|error:|✔|ℹ|✖|⚠|Build|Some)|\Z)",
                  output, re.S)
    if e and status != "ok":
        rec["error"] = e.group(1).strip()[:4000]
    if status != "ok" and "error" not in rec:
        rec["tail"] = output[-3000:]
    return rec


def route(suggestion: str | None) -> str | None:
    if suggestion is None:
        return None
    return "ecpp" if "ecpp_cert%" in suggestion else "pocklington"


def job(args) -> dict:
    index, case, limit = args
    n = case["subject"]
    tag = case["id"].replace("-", "_").replace("*", "x").replace("^", "e").replace("+", "p").replace("(", "_").replace(")", "")
    order = "PA" if index % 2 == 0 else "AP"
    rec = dict(id=case["id"], bits=case["bits"], stratum=case["stratum"], cpu=CPU,
               host="dev-desktop", load=list(os.getloadavg()), order=order, arms={})
    for arm in order:
        extra = "import HexECPPTheory.Auto\n" if arm == "A" else ""
        rec["arms"][arm] = build(f"{arm}_{tag}", IMPORTS + extra + MEASURE +
                                 f"\ntheorem t : Nat.Prime {n} := by\n  measured primality?\n", limit)
        rec["arms"][arm]["route"] = route(rec["arms"][arm].get("suggestion"))
    rec["baseline"] = build(f"B_{tag}", "import HexECPPTheory.Compact\n\ntheorem t : True := trivial\n", limit)
    for arm in order:
        suggestion = rec["arms"][arm].get("suggestion")
        if suggestion:
            body = "\n    ".join(suggestion.splitlines())
            rec["arms"][arm]["replay"] = build(
                f"R{arm}_{tag}", "import HexECPPTheory.Compact\n\n"
                f"theorem t : Nat.Prime {n} := by\n  {body}\n\n#print axioms t\n", limit)
    return rec


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("--only")
    parser.add_argument("--limit", type=float, default=900.0)
    args = parser.parse_args()
    if args.output.exists():
        raise SystemExit("refusing to overwrite retained samples")
    cases = [c for c in corpus() if c["bits"] <= 512]
    if args.only:
        keep = set(args.only.split(","))
        cases = [c for c in cases if c["id"] in keep]
    FOLDER.mkdir(exist_ok=True)
    source = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    dirty = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                    cwd=ROOT, text=True).strip() != ""
    header = dict(protocol="ecpp-auto-portfolio/v1", source=source, dirty=dirty,
                  host="dev-desktop", limit_s=args.limit, corpus=str(CORPUS.relative_to(ROOT)))
    results = []
    work = [(i, c, args.limit) for i, c in enumerate(cases)]
    with mp.Pool(args.jobs, initializer=init) as pool:
        for rec in pool.imap_unordered(job, work):
            results.append(rec)
            print(rec["id"], {a: (r["status"], r.get("route"), round(r["wall_ns"] / 1e9, 1))
                              for a, r in rec["arms"].items()}, flush=True)
            args.output.write_text(json.dumps(dict(header, complete=False, results=results), indent=1))
    args.output.write_text(json.dumps(dict(header, complete=True, results=results), indent=1))
    shutil.rmtree(FOLDER, ignore_errors=True)


if __name__ == "__main__":
    main()
