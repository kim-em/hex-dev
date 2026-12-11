#!/usr/bin/env python3
"""Tabulate `rcf_kernel_replay.py` JSONL: per-goal median kernel time (or,
with `--metric`, `proveGoal` time of the tactic arms, or their sum) and paired
ratios.

`--pair A=B` reports, for each goal, the median over blocks of the per-block
ratio `median(B) / median(A)`, where `A` and `B` are `tree:arm` labels (the
arm may itself contain `:`, as in `part:carrier`), with the block range and
the number `n` of complete pairs. Blocks are paired within one input file
only, so samples from different runs are never paired.

    python3 scripts/bench/rcf_kernel_replay_table.py RUN.jsonl \\
        --pair base:decide=lists:refl --pair base:decide=base:refl
"""
from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path
import statistics


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("runs", type=Path, nargs="+")
    parser.add_argument("--pair", action="append", default=[],
                        help="TREE:ARM=TREE:ARM, ratio second / first")
    parser.add_argument("--metric", default="kernel",
                        choices=["kernel", "meta", "total"],
                        help="kernel_ns, or meta_ns or their sum for the tactic arm")
    parser.add_argument("--columns", default="",
                        help="comma-separated TREE:ARM medians to print")
    args = parser.parse_args()
    rows = []
    for index, run in enumerate(args.runs):
        for line in run.open():
            if '"goal"' in line:
                row = json.loads(line)
                row["block"] = (index, row["block"])
                rows.append(row)
    samples = collections.defaultdict(list)
    for r in rows:
        # Only the tactic arm measures elaboration.
        if args.metric != "kernel" and r["arm"] != "tactic":
            continue
        value = {"kernel": r["kernel_ns"], "meta": r["meta_ns"],
                 "total": r["kernel_ns"] + r["meta_ns"]}[args.metric]
        samples[(r["goal"], r["tree"], r["arm"], r["block"])].append(value / 1e6)
    goals = list(dict.fromkeys(r["goal"] for r in rows))
    blocks = sorted({r["block"] for r in rows})
    meta = {r["goal"]: (r["kind"], r["degree"], r["roots"]) for r in rows}

    def med(goal, tree, arm, block=None):
        values = [v for b in blocks if block is None or b == block
                  for v in samples.get((goal, tree, arm, b), [])]
        return statistics.median(values) if values else None

    def label(spec):
        tree, arm = spec.split(":", 1)
        return tree, arm

    columns = [label(c) for c in args.columns.split(",") if c]
    pairs = [(*label(p.split("=", 1)[0]), *label(p.split("=", 1)[1])) for p in args.pair]
    header = "| goal | kind | deg | roots |"
    header += "".join(f" {t}:{a} ms |" for t, a in columns)
    header += "".join(f" {t2}:{a2} / {t1}:{a1} |" for t1, a1, t2, a2 in pairs)
    print(header)
    print("|" + " --- |" * (4 + len(columns) + len(pairs)))
    for goal in goals:
        kind, degree, roots = meta[goal]
        line = f"| {goal} | {kind} | {degree} | {roots} |"
        for tree, arm in columns:
            m = med(goal, tree, arm)
            line += f" {m:.1f} |" if m is not None else " – |"
        for t1, a1, t2, a2 in pairs:
            ratios = []
            for b in blocks:
                x, y = med(goal, t1, a1, b), med(goal, t2, a2, b)
                if x and y:
                    ratios.append(y / x)
            if ratios:
                line += (f" {statistics.median(ratios):.2f}"
                         f" ({min(ratios):.2f}–{max(ratios):.2f}, n={len(ratios)}) |")
            else:
                line += " – |"
        print(line)


if __name__ == "__main__":
    main()
