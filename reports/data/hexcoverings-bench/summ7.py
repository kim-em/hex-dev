#!/usr/bin/env python3
"""Summarize lean-bench JSONL exports: verdict, slope (beta), per-rung median and local
exponents between adjacent rungs' medians, all from the JSONL.
Usage: summ7.py run7-<name>.jsonl ..."""
import json, math, pathlib, sys
for path in sys.argv[1:]:
    try:
        doc = json.loads(pathlib.Path(path).read_text())
    except (OSError, ValueError):
        continue
    name = pathlib.Path(path).stem.split("-", 1)[1]
    for r in doc.get("results", []):
        rows = [(t["param"], t["ok_count"], t["median_per_call_nanos"] / 1e6)
                for t in r.get("trial_summaries", []) if t.get("median_per_call_nanos")]
        loc = [math.log(b[2] / a[2]) / math.log(b[0] / a[0]) for a, b in zip(rows, rows[1:])]
        med = " ".join(f"{p}:{t:.4g}" for p, _, t in rows)
        inc = " ".join(f"{p}:{k}" for p, k, _ in rows if k != 4)
        bad = sorted({pt["status"] for pt in r.get("points", []) if pt.get("status") != "ok"})
        print(f"{name} | {r.get('verdict')} | beta {r.get('slope', float('nan')):+.3f} | median ms {med}"
              f" | local {' '.join(f'{x:.2f}' for x in loc)}"
              + (f" | ok counts {inc}" if inc else "") + (f" | statuses {bad}" if bad else ""))
