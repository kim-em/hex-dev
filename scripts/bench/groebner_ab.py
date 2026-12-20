#!/usr/bin/env python3
"""Matched adjacent AB/BA comparison of two frozen standalone F4 drivers.

Both arms run identical inputs and CLI options on one automatically leased CPU;
a minimal fork/exec helper reports each driver's own peak RSS and CPU time.
Pair r runs AB when r is even and BA when r is odd. Every completed sample is
appended to `samples.jsonl` with the host load average observed just before it;
nothing is filtered or retried. Each pair must produce identical complete
reduced bases and, unless `--allow-counter-changes`, identical statistics,
including `work` and `allocatedBytes`. `summary` recomputes the paired ratios.

    groebner_ab.py run --a MAIN --b CANDIDATE --corpus DIR --pairs 6 --output OUT case...
    groebner_ab.py summary OUT
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease  # noqa: E402
from scripts.bench.neutral import host, neutral  # noqa: E402

LIMITS = ["--work", "1000000000000", "--packed-bytes", "68719476736", "--monomials",
          "100000000", "--pairs", "100000000", "--matrix-entries", "10000000000",
          "--matrix-rows", "1000000000"]


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        # Evict, then read in full: both arms' binaries are then cached the
        # same way, however they were last loaded (running a binary caches
        # only the pages it faults, which costs it ~1 ms more process CPU).
        os.posix_fadvise(stream.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
        return hashlib.file_digest(stream, "sha256").hexdigest()


# A forked Python child's pre-exec pages count towards its lifetime peak RSS, so
# each driver is started by this minimal C helper and measured with `wait4`,
# which also reports the driver's user plus system CPU time.
SPAWN = r"""
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int argc, char **argv) {
  pid_t pid = fork();
  if (pid == 0) { execv(argv[1], argv + 1); _exit(127); }
  int status; struct rusage usage;
  if (wait4(pid, &status, 0, &usage) < 0) return 126;
  long long cpu = (usage.ru_utime.tv_sec + usage.ru_stime.tv_sec) * 1000000000LL +
                  (usage.ru_utime.tv_usec + usage.ru_stime.tv_usec) * 1000LL;
  fprintf(stderr, "\nPEAK_RSS_KIB %ld CPU_NANOS %lld\n", usage.ru_maxrss, cpu);
  return WIFEXITED(status) ? WEXITSTATUS(status) : 125;
}
"""


def spawner(directory: Path) -> Path:
    source, binary = directory / "spawn.c", directory / "spawn"
    source.write_text(SPAWN)
    subprocess.run(["cc", "-O2", "-o", str(binary), str(source)], check=True)
    return binary


def run_arm(spawn: Path, exe: Path, options: list[str], path: Path, scratch: Path) -> dict:
    argv = [str(spawn), str(exe), *LIMITS, *options, str(path)]
    start = time.monotonic_ns()
    with (scratch / "stdout").open("wb") as out, (scratch / "stderr").open("wb") as err:
        status = subprocess.run(argv, stdout=out, stderr=err).returncode
    wall = time.monotonic_ns() - start
    data = json.loads((scratch / "stdout").read_text())
    err = (scratch / "stderr").read_text()
    head, _, tail = err.rpartition("PEAK_RSS_KIB")
    return {"status": status, "kind": data["kind"],
            "candidate_nanos": data.get("candidateNanos"), "wall_nanos": wall,
            "peak_rss_kib": int(tail.split()[0]), "cpu_nanos": int(tail.split()[2]),
            "basis_sha256": hashlib.sha256(json.dumps(data.get("basis")).encode()).hexdigest(),
            "statistics": data.get("statistics"), "stderr": head[-2000:]}


def command_run(args: argparse.Namespace) -> None:
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    spawn = spawner(out)
    cpu, lease = cpu_lease()
    os.sched_setaffinity(0, {cpu})
    meta = {"a": str(args.a), "b": str(args.b), "a_sha256": sha(args.a), "b_sha256": sha(args.b),
            "a_options": args.a_options.split(), "b_options": args.b_options.split(),
            "limits": LIMITS, "corpus": str(args.corpus), "cases": args.cases, "pairs": args.pairs,
            "cpu": cpu, "host": host(), "cpu_count": os.cpu_count(),
            "inputs": {c: sha(args.corpus / f"{c}.json") for c in args.cases},
            "started": time.time(), "load_start": os.getloadavg(), "note": args.note}
    (out / "metadata.json").write_text(json.dumps(neutral(meta), indent=2) + "\n")
    with (out / "samples.jsonl").open("a") as stream:
        for case in args.cases:
            path = args.corpus / f"{case}.json"
            for pair in range(args.pairs):
                order = "AB" if pair % 2 == 0 else "BA"
                for arm in order:
                    exe, options = (args.a, meta["a_options"]) if arm == "A" else (args.b, meta["b_options"])
                    record = {"case": case, "pair": pair, "order": order, "arm": arm,
                              "load": os.getloadavg(), "time": time.time()}
                    record.update(run_arm(spawn, exe, options, path, out))
                    stream.write(json.dumps(neutral(record)) + "\n")
                    stream.flush()
                    print(f"{case} {pair} {arm} {record['candidate_nanos']}", flush=True)
    meta["finished"] = time.time()
    meta["load_end"] = os.getloadavg()
    (out / "metadata.json").write_text(json.dumps(neutral(meta), indent=2) + "\n")


def gm(values) -> float:
    values = list(values)
    return math.exp(sum(map(math.log, values)) / len(values))


def family(case: str) -> str:
    name = case.rsplit("-", 1)[0]
    return name.rstrip("0123456789") or name


def command_summary(args: argparse.Namespace) -> None:
    meta = json.loads((args.output / "metadata.json").read_text())
    samples = [json.loads(line) for line in (args.output / "samples.jsonl").read_text().splitlines()]
    index = {(s["case"], s["pair"], s["arm"]): s for s in samples}
    rows = []
    for case in meta["cases"]:
        candidate, process, cpu, loads = [], [], [], []
        for pair in range(meta["pairs"]):
            a, b = index.get((case, pair, "A")), index.get((case, pair, "B"))
            if not a or not b:
                continue
            assert a["basis_sha256"] == b["basis_sha256"], f"{case} pair {pair}: bases differ"
            assert args.allow_counter_changes or a["statistics"] == b["statistics"], \
                f"{case} pair {pair}: counters differ"
            candidate.append(b["candidate_nanos"] / a["candidate_nanos"])
            process.append(b["wall_nanos"] / a["wall_nanos"])
            if "cpu_nanos" in a and "cpu_nanos" in b:
                cpu.append(b["cpu_nanos"] / a["cpu_nanos"])
            loads += [a["load"][0], b["load"][0]]
        if not candidate:
            continue  # an interrupted fragment can stop before this case's first pair
        a0 = statistics.median(index[(case, p, "A")]["candidate_nanos"]
                               for p in range(meta["pairs"]) if (case, p, "A") in index)
        rss = [max(s["peak_rss_kib"] for s in samples if s["case"] == case and s["arm"] == arm)
               for arm in "AB"]
        rows.append((case, len(candidate), a0 / 1e6, gm(candidate), min(candidate), max(candidate),
                     gm(process), statistics.median(loads), rss, gm(cpu) if cpu else float("nan")))
    print("| Input | Pairs | Median A candidate ms | Candidate B/A | Pair range | Process B/A | Process CPU B/A | Peak RSS A/B KiB | Median 1-min load |")
    print("|---|---:|---:|---:|---|---:|---:|---:|---:|")
    for r in rows:
        print(f"| {r[0]} | {r[1]} | {r[2]:.1f} | {r[3]:.4f} | {r[4]:.4f}–{r[5]:.4f} | {r[6]:.4f} | "
              f"{r[9]:.4f} | {r[8][0]}/{r[8][1]} | {r[7]:.1f} |")
    families: dict[str, list[tuple[float, float]]] = {}
    for r in rows:
        families.setdefault(family(r[0]), []).append((r[3], r[9]))
    print()
    print("| Family | Candidate B/A | Process CPU B/A |")
    print("|---|---:|---:|")
    means = {name: (gm(v[0] for v in values), gm(v[1] for v in values)) for name, values in families.items()}
    for name, (c, p) in means.items():
        print(f"| {name} | {c:.4f} | {p:.4f} |")
    print(f"| equal-family mean | {gm(c for c, _ in means.values()):.4f} | "
          f"{gm(p for _, p in means.values()):.4f} |")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("run")
    run.add_argument("--a", type=Path, required=True)
    run.add_argument("--b", type=Path, required=True)
    run.add_argument("--a-options", default="")
    run.add_argument("--b-options", default="")
    run.add_argument("--corpus", type=Path, required=True)
    run.add_argument("--pairs", type=int, default=6)
    run.add_argument("--output", type=Path, required=True)
    run.add_argument("--note", default="")
    run.add_argument("cases", nargs="+")
    summary = sub.add_parser("summary")
    summary.add_argument("output", type=Path)
    summary.add_argument("--allow-counter-changes", action="store_true")
    args = parser.parse_args()
    command_run(args) if args.command == "run" else command_summary(args)


if __name__ == "__main__":
    main()
