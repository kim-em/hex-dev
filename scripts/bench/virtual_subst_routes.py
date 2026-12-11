#!/usr/bin/env python3
"""Paired elaboration timings of the `virtual_subst` proof routes.

Each case is one goal, proved by every applicable route (`reflect`,
`certificate`, `refute`). A probe file imports `HexVirtualSubstTheory` and
states `--copies` renamed copies of the goal; a baseline arm states as many
`True` goals with the same import. Within a trial every arm runs once, in
forward order on even trials and reversed on odd ones (AB/BA), pinned to one
leased CPU. Every completed run is retained; the summary is the median over
trials of each arm minus the baseline median, divided by the copy count.
Host load is recorded with each run, never used to discard it.

Usage: python3 scripts/bench/virtual_subst_routes.py --trials 4 --out results.jsonl
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease  # noqa: E402

CASES = {
    "am-gm": ("∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y", ["reflect", "certificate", "refute"]),
    "shifted-square": ("∀ x y : ℝ, x ^ 2 - 6 * x * y + 9 * y ^ 2 ≥ 0",
                       ["reflect", "certificate", "refute"]),
    "discriminant": ("∀ b : ℝ, b ^ 2 < 4 → ∀ x : ℝ, x ^ 2 + b * x + 1 > 0",
                     ["reflect", "certificate", "refute"]),
    "half-bound": ("∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε", ["reflect", "certificate"]),
    "lower-bounds-3": ("∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 2 * y ∧ x > 3 * y",
                       ["reflect", "certificate"]),
    "lower-bounds-4": ("∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 2 * y ∧ x > 3 * y ∧ x > 4 * y",
                       ["reflect", "certificate"]),
}


def source(goal: str | None, mode: str | None, copies: int) -> str:
    lines = ["import HexVirtualSubstTheory", ""]
    for i in range(copies):
        if goal is None:
            lines.append(f"theorem probe{i} : True := trivial")
        else:
            lines.append(f"theorem probe{i} : {goal} := by virtual_subst (mode := .{mode})")
    return "\n".join(lines) + "\n"


def run(path: Path, cpu: int) -> float:
    start = time.perf_counter()
    subprocess.run(["taskset", "-c", str(cpu), "lake", "env", "lean", str(path)], cwd=ROOT,
                   check=True, stdout=subprocess.DEVNULL)
    return time.perf_counter() - start


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=4)
    parser.add_argument("--copies", type=int, default=3)
    parser.add_argument("--cases", nargs="*", default=list(CASES))
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cpu, lease = cpu_lease()
    arms = [("baseline", None, None)] + [
        (f"{case}/{mode}", CASES[case][0], mode) for case in args.cases for mode in CASES[case][1]]
    samples: dict[str, list[float]] = {name: [] for name, _, _ in arms}
    with tempfile.TemporaryDirectory() as tmp, args.out.open("w") as out:
        files = {}
        for name, goal, mode in arms:
            path = Path(tmp) / (name.replace("/", "_").replace("-", "_") + ".lean")
            path.write_text(source(goal, mode, args.copies))
            files[name] = path
        for trial in range(args.trials):
            order = arms if trial % 2 == 0 else list(reversed(arms))
            for name, _, _ in order:
                seconds = run(files[name], cpu)
                samples[name].append(seconds)
                out.write(json.dumps({"arm": name, "trial": trial, "seconds": seconds,
                                      "cpu": cpu, "copies": args.copies,
                                      "loadavg": os.getloadavg()}) + "\n")
                out.flush()
    lease.close()
    base = statistics.median(samples["baseline"])
    print(f"cpu {cpu}; baseline median {base:.2f} s over {args.trials} trials")
    for name, _, _ in arms[1:]:
        per = (statistics.median(samples[name]) - base) / args.copies
        spread = (max(samples[name]) - min(samples[name])) / args.copies
        print(f"{name:32s} {per * 1000:8.0f} ms per goal (range {spread * 1000:.0f} ms)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
