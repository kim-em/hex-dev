#!/usr/bin/env python3
"""Summarize run6 lean-bench logs: verdict, beta, per-rung median and local exponents.
Usage: summ6.py run6-<name>.log ..."""
import math, re, sys
UNIT = {"ns": 1e-6, "us": 1e-3, "µs": 1e-3, "ms": 1.0, "s": 1e3}
for path in sys.argv[1:]:
    text = open(path).read()
    m0 = re.search(r"Bench\.(\w+)", text)
    if not m0:
        continue
    name = m0.group(1)
    m = re.search(r"verdict: ([a-z_ ]+?) \(.*?β=([+-]?[0-9.]+)", text)
    verdict, beta = (m.group(1), m.group(2)) if m else ("none", "")
    rows = []
    summ = text.split("trial summaries", 1)[-1]
    for line in summ.splitlines():
        r = re.match(r"\s+([0-9_]+)\s+(\d+)/(\d+)\s+([0-9.]+) (ns|us|µs|ms|s)\b", line)
        if r:
            rows.append((int(r.group(1).replace("_", "")), f"{r.group(2)}/{r.group(3)}", float(r.group(4)) * UNIT[r.group(5)]))
    loc = [math.log(b[2] / a[2]) / math.log(b[0] / a[0]) for a, b in zip(rows, rows[1:])]
    med = " ".join(f"{p}:{t:.4g}" for p, _, t in rows)
    trials = " ".join(f"{p}:{k}" for p, k, _ in rows if not k.startswith("4/"))
    print(f"{name} | {verdict} | beta {beta} | median ms {med} | local {' '.join(f'{x:.2f}' for x in loc)}"
          + (f" | incomplete {trials}" if trials else ""))
