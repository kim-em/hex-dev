#!/usr/bin/env python3
"""Run the hex-reflect compiled benchmark families on one leased CPU.

Writes the lean-bench JSONL export to OUTPUT, and a context file next to it
recording the command, CPU, neutral host label, load, commit and the SHA-256
of every measured source. Extra arguments are forwarded to `run`.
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

TARGETS = [
    "Hex.ReflectBench.runSession",
    "Hex.ReflectBench.runConvert",
    "Hex.ReflectBench.runConvertChar3",
    "Hex.ReflectBench.runQuoteTerms",
    "Hex.ReflectBench.runQuoteAtoms",
    "Hex.ReflectBench.runDedupConditions",
]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--targets", nargs="*", default=TARGETS)
    args, forwarded = parser.parse_known_args()
    os.chdir(ROOT)
    cpu, lease = cpu_lease()
    try:
        os.sched_setaffinity(0, {cpu})
        args.output.parent.mkdir(parents=True, exist_ok=True)
        command = [".lake/build/bin/hexreflect_bench", "run", *args.targets,
                   "--export-file", str(args.output), *forwarded]
        paths = [Path("bench/HexReflect/Bench.lean"), Path("HexReflect.lean"),
                 *sorted(Path("HexReflect").glob("*.lean")),
                 *sorted(Path("HexMvPoly").glob("*.lean")),
                 Path("scripts/bench/reflect_sweep.py"), Path("lean-toolchain"),
                 Path("lake-manifest.json")]
        context = {
            "command": command, "cpu": cpu, "host": neutral.host(),
            "platform": platform.platform(), "load": os.getloadavg(),
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
            "dirty": bool(subprocess.check_output(["git", "status", "--porcelain",
                                                   "--untracked-files=no"])),
            "source_sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        }
        context_path = args.output.with_suffix(".context.json")
        context_path.write_text(json.dumps(neutral.neutral(context), indent=2) + "\n")
        code = subprocess.run(command).returncode
        if args.output.exists():
            neutral.neutral_file(args.output)
        return code
    finally:
        lease.close()


if __name__ == "__main__":
    raise SystemExit(main())
