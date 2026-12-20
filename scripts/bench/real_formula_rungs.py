#!/usr/bin/env python3
"""Measure one real-formula registration at extra rungs, trial-major, on one leased CPU.

Each batch is one `hexrealformula_bench _child` spawn, the same child the harness
runs for a registered rung, with the registration's batch target. The rows are
written as JSON lines, one per batch, followed by nothing else; the context file
next to the output records the command, CPU, load and source SHA-256s.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.bench.cpu_lease import cpu_lease  # noqa: E402
from scripts.bench import neutral  # noqa: E402

EXE = ".lake/build/bin/hexrealformula_bench"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", help="registration, e.g. Hex.RealFormula.Bench.nodes")
    parser.add_argument("--params", required=True, help="comma-separated rungs")
    parser.add_argument("--trials", type=int, default=4)
    parser.add_argument("--target-nanos", type=int, default=2_500_000_000)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    os.chdir(ROOT)
    params = [int(p) for p in args.params.split(",")]
    cpu, lease = cpu_lease()
    try:
        os.sched_setaffinity(0, {cpu})
        args.output.parent.mkdir(parents=True, exist_ok=True)
        paths = [Path("bench/HexRealFormula/Bench.lean"), Path("HexRealFormula.lean"),
                 *sorted(Path("HexRealFormula").glob("*.lean")),
                 *sorted(Path("HexMvPoly").glob("*.lean")),
                 Path("scripts/bench/real_formula_rungs.py"), Path("lean-toolchain"),
                 Path("lake-manifest.json")]
        context = {
            "command": [sys.argv[0], *sys.argv[1:]], "cpu": cpu, "host": neutral.host(),
            "platform": platform.platform(), "load": os.getloadavg(),
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
            "dirty": bool(subprocess.check_output(["git", "status", "--porcelain"])),
            "params": params, "trials": args.trials, "target_nanos": args.target_nanos,
            "source_sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        }
        args.output.with_suffix(".context.json").write_text(json.dumps(context, indent=2) + "\n")
        with args.output.open("w") as out:
            for trial in range(args.trials):
                for param in params:
                    row = subprocess.run(
                        [EXE, "_child", "--bench", args.name, "--param", str(param),
                         "--target-nanos", str(args.target_nanos), "--cache-mode", "warm"],
                        check=True, capture_output=True, text=True).stdout.strip()
                    record = json.loads(row.splitlines()[-1])
                    record["trial_index"] = trial
                    out.write(json.dumps(record) + "\n")
                    out.flush()
        return 0
    finally:
        lease.close()


if __name__ == "__main__":
    raise SystemExit(main())
