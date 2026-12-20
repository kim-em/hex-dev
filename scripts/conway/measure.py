#!/usr/bin/env python3
"""Measure clean Conway rebuilds, retaining dependency caches (Linux).

First build the targets to warm dependencies. Run from the repository root.
All Conway output directories and umbrella artifacts are removed before each
run; companion measurements remove both HexGFq and HexGFqTheory outputs.
--no-cache forbids Lake restoring the removed outputs from remote cache.
The kernel's resource usage for the waited-for build reports CPU time and
maximum child RSS; sampled process-tree RSS also captures simultaneous
compilers. Compressed verbose logs retain per-module timings.
A measurement is rejected if it unexpectedly rebuilds an external dependency.
"""

import argparse
import hashlib
import gzip
import signal
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time
from provenance import sources, dependencies, hashes, imports
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.bench import neutral  # noqa: E402


def clean(prefix):
    root = Path(".lake/build")
    for path in list(root.rglob("*")):
        if path.exists() and (
            path.name == prefix or path.name.startswith(prefix + ".")
        ):
            if path.is_dir():
                shutil.rmtree(path)
            else:
                path.unlink()


def rss_tree(pid):
    pending, total = [pid], 0
    while pending:
        current = pending.pop()
        try:
            status = Path(f"/proc/{current}/status").read_text()
            match = re.search(r"VmRSS:\s+(\d+)", status)
            total += int(match[1]) if match else 0

            for task in Path(f"/proc/{current}/task").iterdir():
                pending.extend(map(int, (task / "children").read_text().split()))
        except (FileNotFoundError, ProcessLookupError):
            pass
    return total


def max_rss_kib(usage):
    """`ru_maxrss` is in KiB on Linux and in bytes on macOS."""
    return usage.ru_maxrss // 1024 if sys.platform == "darwin" else usage.ru_maxrss


def elapsed(seconds):
    hours, rest = divmod(seconds, 3600)
    minutes, seconds = divmod(rest, 60)
    if hours >= 1:
        return f"{int(hours)}:{int(minutes):02d}:{int(seconds):02d}"
    return f"{int(minutes)}:{seconds:05.2f}"


def timing_text(cmd, wall, status, usage):
    """Resource usage in the field format of GNU `time -v`."""
    cpu = usage.ru_utime + usage.ru_stime
    if os.WIFSIGNALED(status):
        exit_line = f"Command terminated by signal {os.WTERMSIG(status)}"
    else:
        exit_line = f"Exit status: {os.waitstatus_to_exitcode(status)}"
    lines = [
        f'Command being timed: "{" ".join(cmd)}"',
        f"User time (seconds): {usage.ru_utime:.2f}",
        f"System time (seconds): {usage.ru_stime:.2f}",
        f"Percent of CPU this job got: {int(100 * cpu / wall) if wall else 0}%",
        f"Elapsed (wall clock) time (h:mm:ss or m:ss): {elapsed(wall)}",
        f"Maximum resident set size (kbytes): {max_rss_kib(usage)}",
        f"Major (requiring I/O) page faults: {usage.ru_majflt}",
        f"Minor (reclaiming a frame) page faults: {usage.ru_minflt}",
        f"Voluntary context switches: {usage.ru_nvcsw}",
        f"Involuntary context switches: {usage.ru_nivcsw}",
        f"File system inputs: {usage.ru_inblock}",
        f"File system outputs: {usage.ru_oublock}",
        exit_line,
    ]
    return "".join(f"\t{line}\n" for line in lines)


def run(cmd, stdout, env, stop):
    """Run `cmd` in its own session and reap it with `wait4`.

    `stop(pid, seconds)` is polled every 0.1 s; returning true terminates the
    process group. Returns wall seconds, wait status and the child's rusage,
    which covers every descendant the child waited for.
    """
    start = time.monotonic()
    proc = subprocess.Popen(
        cmd, stdout=stdout, stderr=subprocess.STDOUT, env=env, start_new_session=True
    )
    while True:
        pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            break
        if stop(proc.pid, time.monotonic() - start):
            os.killpg(proc.pid, signal.SIGTERM)
            _, status, usage = os.wait4(proc.pid, 0)
            break
        time.sleep(0.1)
    wall = time.monotonic() - start
    # Already reaped: tell Popen so it never waits for the pid again.
    proc.returncode = os.waitstatus_to_exitcode(status)
    return wall, status, usage


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("label")
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--companion", action="store_true")
    ap.add_argument(
        "--machine",
        default=neutral.host(),
        help="Host label recorded in the report (default: the neutral label of scripts/bench/neutral.py)",
    )
    ap.add_argument(
        "--warm-dependencies",
        action="store_true",
        help="Build external imports before cleaning and starting the clock",
    )
    ap.add_argument(
        "--ceiling",
        type=float,
        default=0,
        help="Terminate candidates exceeding this wall time; zero means no cap",
    )
    ap.add_argument(
        "--keep-going",
        action="store_true",
        help="Record all failed or capped candidate runs",
    )
    ap.add_argument(
        "--max-rss-kib",
        type=int,
        default=0,
        help="Stop a candidate at this aggregate memory limit; zero disables",
    )
    args = ap.parse_args()
    if args.runs < 1 or args.threads < 1 or args.ceiling < 0 or args.max_rss_kib < 0:
        ap.error(
            "runs and threads must be positive; resource limits must be nonnegative"
        )
    prefix = "HexGFqTheory" if args.companion else "HexConway"
    prefixes = ["HexGFq", "HexGFqTheory"] if args.companion else [prefix]
    targets = ["HexGFq", "HexGFqTheory"] if args.companion else ["HexConway"]
    measured_sources = sources(prefixes)
    external_imports = sorted(
        {
            name
            for path in measured_sources
            for name in imports(path)
            if name.split(".", 1)[0] not in prefixes
            and Path(name.replace(".", "/") + ".lean").is_file()
        }
    )
    # Elaborating against a `precompileModules` library loads the library's
    # native shared library, so warm that facet too, not only the oleans.
    precompiled, lib = set(), None
    for line in Path("lakefile.lean").read_text().splitlines():
        if match := re.match(r"lean_lib (\w+) where", line):
            lib = match[1]
        elif line and not line[0].isspace():
            lib = None
        elif lib and line.strip() == "precompileModules := true":
            precompiled.add(lib)
    native_imports = sorted(
        {
            path.parts[0].removesuffix(".lean") + ":shared"
            for path in dependencies(measured_sources)
            if path.parts[0].removesuffix(".lean") in precompiled
        }
    )
    if args.warm_dependencies and external_imports:
        subprocess.run(
            ["lake", "--no-cache", "build", *external_imports, *native_imports],
            check=True,
            env={**os.environ, "LEAN_NUM_THREADS": str(args.threads)},
        )
    out = Path("reports/conway")
    out.mkdir(exist_ok=True, parents=True)
    report = dict(
        machine=args.machine,
        cpu=next(
            x.split(":", 1)[1].strip()
            for x in Path("/proc/cpuinfo").read_text().splitlines()
            if x.startswith("model name")
        ),
        platform=platform.platform(),
        toolchain=Path("lean-toolchain").read_text().strip(),
        threads=args.threads,
        scheduling="Lake default scheduling; four import chains per polynomial-proof family; compatibility follows its primitivity chain; factor-prime proofs form one chain",
        cpu_affinity=sorted(os.sched_getaffinity(0)),
        mem_total_kib=int(
            re.search(r"MemTotal:\s+(\d+)", Path("/proc/meminfo").read_text())[1]
        ),
        lake_manifest_sha256=hashlib.sha256(
            Path("lake-manifest.json").read_bytes()
        ).hexdigest(),
        cleaned_prefixes=prefixes,
        ceiling_seconds=args.ceiling,
        memory_ceiling_kib=args.max_rss_kib,
        rss_sampling_seconds=0.1,
        targets=targets,
        commit=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        dirty=bool(
            subprocess.check_output(
                ["git", "status", "--porcelain", "--", ".", ":(exclude)reports/"],
                text=True,
            )
        ),
        dirty_excludes=["reports/"],
        warmed_imports=external_imports if args.warm_dependencies else [],
        runs=[],
    )
    report["scope"] = json.loads(Path("scripts/conway/scope.json").read_text())
    report["input_sha256"] = {
        str(p): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(Path("scripts/conway").glob("*"))
        if p.is_file() and p.suffix in {".py", ".json", ".in", ".txt"}
    }
    report["source_sha256"] = hashes(measured_sources)
    report["dependency_sha256"] = hashes(dependencies(measured_sources))
    for i in range(args.runs):
        for name in prefixes:
            clean(name)
        log = out / f"{args.label}-{i+1}.log"
        timing = out / f"{args.label}-{i+1}.time"
        cmd = ["lake", "--no-cache", "-v", "build", *targets]
        load_start = os.getloadavg()
        peak = 0
        capped = False
        memory_capped = False

        def stop(pid, seconds):
            nonlocal peak, capped, memory_capped
            peak = max(peak, rss_tree(pid))
            if args.max_rss_kib and peak > args.max_rss_kib:
                memory_capped = True
            elif args.ceiling and seconds > args.ceiling:
                capped = True
            return capped or memory_capped

        with log.open("w") as f:
            wall, status, usage = run(
                cmd, f, {**os.environ, "LEAN_NUM_THREADS": str(args.threads)}, stop
            )
        returncode = os.waitstatus_to_exitcode(status)
        timing.write_text(timing_text(cmd, wall, status, usage))
        sizes = {
            str(p): p.stat().st_size
            for p in Path(".lake/build").rglob("*")
            if p.is_file()
            and any(
                name in p.parts or p.name.startswith(name + ".") for name in prefixes
            )
        }
        sizes_by_suffix = {}
        for path, size in sizes.items():
            suffix = Path(path).suffix
            sizes_by_suffix[suffix] = sizes_by_suffix.get(suffix, 0) + size
        max_child_rss = max_rss_kib(usage)
        modules = re.findall(r"Built ([^\n]+)", log.read_text())
        dependency_builds = [
            name
            for name in modules
            if name.split()[0].split(".", 1)[0].split(":", 1)[0] not in prefixes
        ]
        row = dict(
            load_average_start=load_start,
            load_average_end=os.getloadavg(),
            dependency_builds=dependency_builds,
            capped=capped,
            memory_capped=memory_capped,
            max_child_rss_kib=max_child_rss,
            wall_seconds=wall,
            peak_tree_rss_kib=peak,
            exit_code=returncode,
            artifact_bytes=sum(sizes.values()),
            artifact_count=len(sizes),
            artifact_bytes_by_suffix=sizes_by_suffix,
            modules=modules,
            log=str(log),
            timing=str(timing),
        )
        packed_log = log.with_suffix(".log.gz")
        text = log.read_bytes().decode(errors="surrogateescape")
        packed_log.write_bytes(gzip.compress(
            neutral.neutral_text(text).encode(errors="surrogateescape"), mtime=0))
        log.unlink()
        row["log"] = str(packed_log)
        report["runs"].append(row)
        (out / f"{args.label}.json").write_text(json.dumps(report, indent=2) + "\n")
        print(
            f"{args.label} {i+1}: {wall:.3f}s, tree RSS {peak} KiB, exit {returncode}",
            flush=True,
        )
        if dependency_builds:
            raise SystemExit(
                "Dependencies were rebuilt; warm them and repeat this measurement"
            )
        if returncode and not args.keep_going:
            raise SystemExit(returncode)


if __name__ == "__main__":
    main()
