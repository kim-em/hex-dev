#!/usr/bin/env python3
"""Measure the elaboration time of each method of the `rcf` front-end.

Every goal of `GOALS` is elaborated once per method, through
`rcf (methods := [.m])`: exactly what dispatch would run for that method. A
method that the shape pass rules out is recorded as `skipped` and costs
nothing. An attempt is timed by the `rcf.dispatch` trace, which reports its
wall time: search, certificate construction and kernel replay of the auxiliary
theorems, whether it succeeds or fails. A call with no outcome, after a timeout
or an early Lean failure, is recorded as `missing`. The dispatch order
of `HexRealTactic` is chosen from these times (HexRealTactic/SPEC/hex-real-tactic.md
§ Dispatch order).

The methods of a goal run in one order in arm A and in the reverse order
in arm B. Runs alternate AB and BA (`--pairs` of each), each arm one
`lake lean` process pinned to one automatically selected CPU
(`scripts/bench/idle_core.py`). Every completed run is kept. Host activity is
recorded as context (load average before each run), not used to discard runs.

    python3 scripts/bench/real_tactic_dispatch.py --out results.json

Run from the repository root after `lake build HexRealTactic`.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import signal
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "bench"))
import idle_core  # noqa: E402

METHODS = ["rcf", "psatz", "virtualSubst", "nra", "cad"]
TRACE_NAME = {"psatz": "psatz", "rcf": "rcf", "virtualSubst": "virtual_subst", "nra": "nra",
              "cad": "cad"}

# (id, class, statement): `example <statement> := by ...`.
GOALS = [
    ("u1", "univariate", ": ∀ x : ℝ, x ^ 2 + 1 > 0"),
    ("u2", "univariate", ": ∃ x : ℝ, x ^ 3 = 2"),
    ("u3", "univariate", ": ∀ x : ℝ, x ^ 6 - 3 * x ^ 2 + 3 > 0"),
    ("u4", "univariate", ": ∃ x : ℝ, x ^ 5 - x - 1 = 0"),
    ("u5", "univariate false", ": ∀ x : ℝ, x ^ 2 > 0"),
    ("q1", "quadratic", ": ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y"),
    ("q2", "quadratic", ": ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b"),
    ("q3", "quadratic", ": ∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0"),
    ("q4", "quadratic", "(x : ℝ) (hx : x > 0) : x * x * x > 0"),
    ("n1", "block", ": ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0"),
    ("n2", "block", ": ∀ x y : ℝ, x * x + y * y = 1 → x < 2"),
    ("n3", "block", ": ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x"),
    ("n4", "block", ": ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y"),
    ("n5", "block", ": ∃ x y : ℝ, x ^ 3 - y ^ 2 = 1 ∧ x + y > 3"),
    ("n6", "block", ": ∀ x y : ℝ, x ^ 3 * y ^ 3 + 1 > 0 ∨ x * y < 0"),
    ("c1", "alternating", ": ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0"),
    ("c2", "alternating", ": ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2"),
    ("c3", "alternating", "(a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0"),
    ("c4", "alternating", ": ∀ x : ℝ, ∃ y : ℝ, y ^ 3 + x * y + 1 = 0"),
    ("c5", "alternating", ": ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0"),
]

TRACE = re.compile(r"^\[rcf\.dispatch\] (\S+): (proved|failed) in ([0-9.]+) ms")
SKIP = re.compile(r"^\[rcf\.dispatch\] (\S+): not applicable")
# `lake lean` prints trace messages without a position, in file order. Each tactic call is
# preceded by a `@call k` marker, so a call that fails before tracing does not shift the rest.
MARKER = re.compile(r"^@call (\d+)$")


def arm_file(goals: list, order: list[str]) -> tuple[str, list[tuple[str, str]]]:
    """The Lean source of one arm and the (goal, method) of each tactic call, in order."""
    lines = ["import HexRealTactic", "set_option trace.rcf.dispatch true",
             "set_option Elab.async false", ""]
    where: list[tuple[str, str]] = []
    for gid, _, stmt in goals:
        for m in order:
            lines.append(f'#eval IO.println "@call {len(where)}"')
            where.append((gid, m))
            lines.append(f"example {stmt} := by rcf (methods := [.{m}])")
    return "\n".join(lines) + "\n", where


def run_arm(name: str, goals: list, order: list[str], cpu: int, timeout: int) -> dict:
    src, where = arm_file(goals, order)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir="/tmp") as f:
        f.write(src)
        path = f.name
    load = os.getloadavg()
    t0 = time.monotonic()
    proc = subprocess.Popen(["taskset", "-c", str(cpu), "lake", "lean", path], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                            start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, _ = proc.communicate()
    wall = time.monotonic() - t0
    os.unlink(path)
    rows: dict[str, dict[str, dict]] = {}
    call = None
    for text in out.splitlines():
        if (k := MARKER.match(text)):
            call = int(k.group(1))
            continue
        if call is None:
            continue
        gid, m = where[call]
        if (t := TRACE.match(text)) and t.group(1) == TRACE_NAME[m]:
            rows.setdefault(gid, {})[m] = {"outcome": t.group(2), "ms": float(t.group(3))}
        elif (k := SKIP.match(text)) and k.group(1) == TRACE_NAME[m]:
            rows.setdefault(gid, {})[m] = {"outcome": "skipped"}
    # A call with no outcome: the run timed out or Lean stopped before it.
    for gid, m in where:
        rows.setdefault(gid, {}).setdefault(m, {"outcome": "missing"})
    return {"arm": name, "cpu": cpu, "loadavg": load, "wall_s": wall, "rows": rows}


def summarize(runs: list[dict]) -> None:
    print(f"{'goal':5} " + " ".join(f"{m:>22}" for m in METHODS))
    for gid, cls, _ in GOALS:
        cells = []
        for m in METHODS:
            samples = [r["rows"].get(gid, {}).get(m) for r in runs]
            missing = sum(1 for s in samples if not s or s["outcome"] == "missing")
            samples = [s for s in samples if s and "ms" in s]
            if not samples:
                outs = {r["rows"].get(gid, {}).get(m, {}).get("outcome", "-") for r in runs}
                cells.append(f"{'/'.join(sorted(outs)):>22}")
                continue
            med = statistics.median(s["ms"] for s in samples)
            outs = {s["outcome"] for s in samples}
            note = f"{'/'.join(sorted(outs))}{f' ({missing} missing)' if missing else ''}"
            cells.append(f"{note:>13} {med:8.1f}")
        print(f"{gid:5} " + " ".join(cells) + f"  {cls}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--pairs", type=int, default=1, help="AB and BA pairs")
    ap.add_argument("--arms", default="ABBA", help="arm sequence of one pair")
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--goals", nargs="*", help="goal ids to run (default: all)")
    args = ap.parse_args()
    goals = [g for g in GOALS if not args.goals or g[0] in args.goals]
    a, b = METHODS, list(reversed(METHODS))
    runs = []
    for _ in range(args.pairs):
        for name in args.arms:
            cpu = idle_core.pick()
            runs.append(run_arm(name, goals, a if name == "A" else b, cpu, args.timeout))
            print(f"arm {name} on cpu {cpu}: {runs[-1]['wall_s']:.1f} s, "
                  f"load {runs[-1]['loadavg'][0]:.0f}", flush=True)
            if args.out:
                args.out.write_text(json.dumps({"goals": GOALS, "runs": runs}, indent=1) + "\n")
    summarize(runs)


if __name__ == "__main__":
    main()
