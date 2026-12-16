#!/usr/bin/env python3
"""Paired before/after timing of fixed lean-bench registrations.

Each arm is a frozen benchmark executable. Every trial runs each registration
in both arms back to back, alternating AB/BA order between trials. Every
completed run is retained; host load is recorded as context only. The summary
reports per-registration medians and the median paired ratio After/Before.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench import neutral  # noqa: E402
from scripts.bench.cpu_lease import cpu_lease  # noqa: E402


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def per_call_ms(row: dict) -> float:
    points = row["points"]
    if (row["kind"] != "fixed" or row["budget_truncated"] or len(points) != 1
            or points[0]["status"] != "ok" or row["expected_hash_check"]["status"] != "match"):
        raise ValueError("incomplete or mismatched fixed result")
    point = points[0]
    return point["total_nanos"] / point["inner_repeats"] / 1e6


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True, help="frozen Before executable")
    parser.add_argument("--after", type=Path, required=True, help="frozen After executable")
    parser.add_argument("--before-commit", required=True)
    parser.add_argument("--after-commit", required=True)
    parser.add_argument("--trials", type=int, default=6)
    parser.add_argument("--floor", default="0.2", help="minimum seconds per fixed batch")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("targets", nargs="+")
    args = parser.parse_args()
    if args.trials % 2:
        raise SystemExit("an even number of trials keeps AB/BA balanced")
    executables = {"Before": args.before.resolve(), "After": args.after.resolve()}
    hashes = {arm: digest(path) for arm, path in executables.items()}
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    cpu, _lease = cpu_lease()
    os.sched_setaffinity(0, {cpu})
    metadata = {
        "status": "running",
        "commits": {"Before": args.before_commit, "After": args.after_commit},
        "executables": {arm: {"name": path.name, "sha256": hashes[arm]}
                        for arm, path in executables.items()},
        "targets": args.targets,
        "trials": args.trials,
        "floor_seconds": float(args.floor),
        "cpu": cpu,
        "host": neutral.host(),
        "load_start": os.getloadavg(),
        "start": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "schedule": f"{args.trials} trial-major blocks, adjacent Before/After arms, alternating AB/BA",
        "arms": [],
    }

    def save() -> None:
        (output / "metadata.json").write_text(json.dumps(neutral.neutral(metadata), indent=2) + "\n")

    save()
    try:
        for trial in range(args.trials):
            order = ["Before", "After"] if trial % 2 == 0 else ["After", "Before"]
            for target in args.targets:
                for arm in order:
                    label = f"{target.rsplit('.', 1)[-1]}-{trial}-{arm}"
                    command = [str(executables[arm]), "run", target, "--repeats", "1",
                               "--min-total-seconds", args.floor,
                               "--export-file", str(output / f"{label}.json")]
                    load_before = os.getloadavg()
                    start = time.monotonic()
                    with (output / f"{label}.log").open("w") as log:
                        result = subprocess.run(command, cwd=ROOT, stdout=log,
                                                stderr=subprocess.STDOUT, check=False)
                    entry = {"target": target, "trial": trial, "arm": arm, "order": order,
                             "exit_code": result.returncode, "load_before": load_before,
                             "load_after": os.getloadavg(),
                             "elapsed_seconds": time.monotonic() - start,
                             "output": f"{label}.json"}
                    if result.returncode == 0:
                        rows = json.loads((output / f"{label}.json").read_text())["results"]
                        entry["per_call_ms"] = per_call_ms(rows[0])
                    metadata["arms"].append(entry)
                    save()
                    print(label, result.returncode, entry.get("per_call_ms"), flush=True)
        summary = {}
        failed = [a for a in metadata["arms"] if "per_call_ms" not in a]
        for target in args.targets:
            times = {arm: {a["trial"]: a["per_call_ms"] for a in metadata["arms"]
                           if a["target"] == target and a["arm"] == arm and "per_call_ms" in a}
                     for arm in ("Before", "After")}
            paired = sorted(set(times["Before"]) & set(times["After"]))
            ratios = [times["After"][t] / times["Before"][t] for t in paired]
            summary[target] = {
                "pairs": len(paired),
                "before_median_ms": statistics.median(times["Before"].values()) if times["Before"] else None,
                "after_median_ms": statistics.median(times["After"].values()) if times["After"] else None,
                "paired_ratio_median": statistics.median(ratios) if ratios else None,
                "paired_ratio_min": min(ratios, default=None),
                "paired_ratio_max": max(ratios, default=None),
                "after_slower_pairs": sum(r > 1 for r in ratios),
            }
        metadata["summary"] = summary
        metadata["status"] = "incomplete" if failed else "completed"
    except BaseException as error:
        metadata.update(status="failed", error=str(error))
        raise
    finally:
        metadata["load_end"] = os.getloadavg()
        metadata["executables_unchanged"] = all(
            digest(path) == hashes[arm] for arm, path in executables.items())
        save()


if __name__ == "__main__":
    main()
