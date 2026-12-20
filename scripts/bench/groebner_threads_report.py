#!/usr/bin/env python3
"""Tabulate retained thread-scaling samples from groebner_threads.py.

Every completed sample is used: each cell is the geometric mean of all trials
of that arm. Failures and timeouts are listed, never imputed.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import defaultdict
from pathlib import Path


def gmean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples", type=Path)
    parser.add_argument("summary", type=Path)
    args = parser.parse_args()
    rows = [json.loads(line) for line in args.samples.read_text().splitlines() if line]
    summary = json.loads(args.summary.read_text())
    threads = summary["host"]["threads"]
    cases = [c["case"] for c in summary["cases"]]
    wall, cand, failed, loads = defaultdict(list), defaultdict(list), [], []
    for r in rows:
        loads += [r["load_before"][0], r["load_after"][0]]
        key = (r["case"], r["program"], r["threads"])
        if r["status"] != "ok" or (r["program"] == "hex" and r.get("kind") != "unchecked_candidate"):
            failed.append(f"{r['case']} {r['program']} t={r['threads']} trial {r['trial']}: {r['status']}")
            continue
        wall[key].append(r["wall_nanos"] / 1e9)
        if r["program"] == "hex":
            cand[key].append(r["candidate_nanos"] / 1e9)
    out = []
    head = " | ".join(f"{t} thr" for t in threads)
    out.append(f"| Case | Hex 1-thread s | {head} |")
    out.append("|---|---:|" + "---:|" * len(threads))
    for case in cases:
        base = wall.get((case, "hex", 1))
        if not base:
            continue
        b = gmean(base)
        cells = [f"{b / gmean(wall[(case, 'hex', t)]):.2f}" if wall.get((case, "hex", t)) else "–" for t in threads]
        out.append(f"| {case} | {b:.3f} | " + " | ".join(cells) + " |")
    out.append("")
    out.append(f"| Case | msolve 1-thread s | {head} |")
    out.append("|---|---:|" + "---:|" * len(threads))
    for case in cases:
        base = wall.get((case, "msolve", 1))
        if not base:
            continue
        b = gmean(base)
        cells = [f"{b / gmean(wall[(case, 'msolve', t)]):.2f}" if wall.get((case, "msolve", t)) else "–" for t in threads]
        out.append(f"| {case} | {b:.3f} | " + " | ".join(cells) + " |")
    out.append("")
    out.append(f"| Case | {head} |")
    out.append("|---|" + "---:|" * len(threads))
    for case in cases:
        cells = []
        for t in threads:
            h, m = wall.get((case, "hex", t)), wall.get((case, "msolve", t))
            cells.append(f"{gmean(h) / gmean(m):.2f}" if h and m else "–")
        out.append(f"| {case} | " + " | ".join(cells) + " |")
    out.append("")
    equal = all(c["equal_bases"] and c["equal_counters"] for c in summary["cases"])
    out.append(f"Samples: {len(rows)}; failures/timeouts: {len(failed)}; "
               f"all bases and Hex counters equal across arms: {equal}; "
               f"one-minute load average {min(loads):.1f}–{max(loads):.1f}.")
    for f in failed:
        out.append(f"- {f}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
