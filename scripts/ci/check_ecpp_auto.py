#!/usr/bin/env python3
"""Check the automatic ECPP allocation against its frozen portfolio corpus.

Runs `hexecpp_native SUBJECT 0 auto` (the compiled `Hex.ECPP.autoBudget`
search) and compares each verdict, stopping resource, unresolved subject,
row count and frozen-row digest with `reports/ecpp/auto/search-v1.jsonl`.
CI checks the cases marked `ci`; `--all` checks the whole corpus, and
`--record OUTPUT` writes a fresh expectation file instead of comparing.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CORPUS = ROOT / "reports" / "ecpp" / "auto" / "portfolio-corpus-v1.tsv"
EXPECTED = ROOT / "reports" / "ecpp" / "auto" / "search-v1.jsonl"
DRIVER = ROOT / ".lake" / "build" / "bin" / "hexecpp_native"
# One subject per outcome kind and size band, kept within a few CI seconds.
CI_CASES = {
    "random-20-0", "special-M127", "hard-40-2", "random-40-2", "hard-50-2",
    "hard-60-1", "hard-70-0", "random-80-2", "hard-80-1", "special-3*2^408+1",
    "random-90-0", "hard-100-1", "random-115-4", "special-P-384", "hard-130-0",
}


def corpus() -> list[dict]:
    cases = []
    for line in CORPUS.read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        ident, stratum, digits, bits, subject = line.split("\t")
        if int(bits) <= 512:
            cases.append(dict(id=ident, bits=int(bits), subject=subject))
    return cases


def outcome(case: dict) -> dict:
    p = subprocess.run([str(DRIVER), case["subject"], "0", "auto"], capture_output=True,
                       text=True, timeout=120, check=True)
    r = json.loads(p.stdout.strip().splitlines()[-1])
    rec = dict(id=case["id"], bits=case["bits"], verdict=r["verdict"])
    if r["verdict"] == "success":
        if not (r["checked"] and r["converted"]):
            raise SystemExit(f"{case['id']}: unchecked or unconverted success")
        rec.update(steps=r["steps"], rows_sha256=hashlib.sha256(r["rows"].encode()).hexdigest())
    else:
        rec.update(resource=r["resource"], unresolved=str(r["unresolved"]))
    rec["search_ns"] = r["search_ns"]
    return rec


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    cases = corpus()
    if not (args.all or args.record):
        cases = [c for c in cases if c["id"] in CI_CASES]
        assert len(cases) == len(CI_CASES), "CI cases missing from the corpus"
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(outcome, cases))
    if args.record:
        if args.record.exists():
            raise SystemExit("refusing to overwrite retained samples")
        lines = [json.dumps(dict(r, ci=r["id"] in CI_CASES)) for r in results]
        args.record.write_text("\n".join(lines) + "\n")
        return
    expected = {}
    for line in EXPECTED.read_text().splitlines():
        rec = json.loads(line)
        expected[rec["id"]] = rec
    failures = 0
    for r in results:
        want = expected[r["id"]]
        keys = [k for k in want if k not in ("search_ns", "ci", "host", "cpu")]
        if any(want[k] != r.get(k) for k in keys):
            failures += 1
            print(f"{r['id']}: expected {[(k, want[k]) for k in keys]}, got {r}", file=sys.stderr)
    print(json.dumps(dict(checked=len(results), failures=failures,
                          search_s=round(sum(r["search_ns"] for r in results) / 1e9, 2))))
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
