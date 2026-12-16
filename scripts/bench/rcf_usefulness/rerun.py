#!/usr/bin/env python3
"""Rerun the `rcf` usefulness corpus with one command.

    python3 scripts/bench/rcf_usefulness/rerun.py [--fresh] [--jobs 20] [--arms …]

From the monorepo root, after `lake build HexRealTactic HexRealCoefficients`
(the generated project's build triggers it otherwise). This:

1. writes and builds the harness project (`project.ensure()`);
2. runs every arm on every goal of `reports/data/rcf-usefulness/corpus.jsonl`
   (`run_corpus.py`), appending to `attempts.jsonl` and skipping attempts
   already recorded at the same revision and source, so an interrupted run
   resumes; `--fresh` first moves the existing attempts to
   `attempts.<timestamp>.jsonl`;
3. runs the closed-constant probe (`closed-wrap.jsonl`) the same way;
4. writes `summary.json` and prints the results table (`analyze.py`).

The report is `reports/rcf-usefulness.md`.
"""
from __future__ import annotations

import argparse
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import project  # noqa: E402

DATA = project.ROOT / "reports" / "data" / "rcf-usefulness"


def step(cmd: list[str]) -> None:
    """Run `cmd`, passing a stop signal on to it, and fail if it fails."""
    try:
        project.run(cmd)
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fresh", action="store_true")
    ap.add_argument("--jobs", type=int, default=20)
    ap.add_argument("--arms", default="rcf,nlinarith,std,orig,rcf+pi")
    a = ap.parse_args()
    try:
        project.ensure()
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode)
    att = DATA / "attempts.jsonl"
    probe = DATA / "closed-wrap-attempts.jsonl"
    if a.fresh:
        stamp = time.strftime("%Y%m%d-%H%M%S")
        for f in (att, probe):
            if f.exists():
                f.rename(f.with_name(f"{f.stem}.{stamp}.jsonl"))
    run = [sys.executable, str(HERE / "run_corpus.py"), "--no-ensure", "--jobs", str(a.jobs)]
    step(run + [str(DATA / "corpus.jsonl"), str(att), "--arms", a.arms])
    step(run + [str(DATA / "closed-wrap.jsonl"), str(probe), "--arms", "rcf,rcf+pi"])
    subprocess.run([sys.executable, str(HERE / "analyze.py"), str(DATA / "corpus.jsonl"),
                    str(att), str(DATA / "summary.json")], check=True)


if __name__ == "__main__":
    main()
