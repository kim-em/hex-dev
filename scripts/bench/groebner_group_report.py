#!/usr/bin/env python3
"""Tabulate samples retained by scripts/bench/groebner_group.py.

Each cell is the geometric mean of the completed trials of one arm; ratios
are taken between those means. Every sample stays in the journal.
"""
import argparse
import json
import math
from collections import defaultdict
from pathlib import Path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("samples", type=Path)
    parser.add_argument("--arms", nargs="+", required=True)
    args = parser.parse_args()
    walls = defaultdict(list)
    cases = []
    failures = 0
    for line in args.samples.read_text().splitlines():
        r = json.loads(line)
        if r["case"] not in cases:
            cases.append(r["case"])
        if r["status"] == "ok":
            walls[(r["case"], r["arm"])].append(r["wall_nanos"] / 1e9)
        else:
            failures += 1
    mean = {k: math.exp(sum(map(math.log, v)) / len(v)) for k, v in walls.items()}
    print("| Case | " + " | ".join(f"{a} s" for a in args.arms) + " |")
    print("|---|" + "---:|" * len(args.arms))
    for c in cases:
        print(f"| {c} | " + " | ".join(f"{mean[(c, a)]:.3f}" if (c, a) in mean else "–" for a in args.arms) + " |")
    print()
    print("Per-trial samples (s):")
    print()
    for c in cases:
        print(f"- {c}: " + "; ".join(f"{a} " + ", ".join(f"{w:.3f}" for w in walls[(c, a)]) for a in args.arms))
    print()
    print(f"{failures} failed or timed-out samples.")


if __name__ == "__main__":
    main()
