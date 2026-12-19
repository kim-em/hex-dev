#!/usr/bin/env python3
"""Record the goal of every `nlinarith` and `linear_combination` call in Mathlib.

The `linarith` and `positivity` calls of the same files are recorded too, as a
sample of routine real-arithmetic goals chosen independently of `nlinarith`.

    capture_mathlib.py <mathlib root> <out dir> [--jobs 12] [--dirs Mathlib,Archive]

Every file that calls one of the tactics is copied with
`public import RcfUse.CaptureNl` and/or `public import RcfUse.CaptureLc` added
after its `module` line and re-elaborated against the built Mathlib, with
Mathlib's `autoImplicit` and `maxSynthPendingDepth` options. The added
elaborators append one JSON line per call to `<out dir>/<file>.jsonl` and then
decline, so Mathlib's own elaborators run unchanged. Each file is one `lean --setup`
process, with the setup `lake setup-file` gives for its header, pinned to a CPU
chosen as `run_corpus.py` chooses one.
"""
from __future__ import annotations

import argparse
import os
import re
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import project  # noqa: E402
import run_corpus  # noqa: E402

PROJECT = project.PROJECT

FILE_CAP = 1800.0
lock = threading.Lock()
# Files whose setup failed: the run exits nonzero, and a later run takes them again.
failed: list[str] = []


def launched(output: bytes, rc: int) -> bool:
    """Whether Lean ran, given the output after the log's header and the exit code:
    `taskset` exits 126 or 127 when it cannot run Lean, and 1 with its own message as
    the first line when it cannot set the CPU."""
    return rc not in (126, 127) and not (rc == 1 and output.startswith(b"taskset: "))


def main() -> None:
    caught: list[int] = []

    def stop(signum: int, _frame: object) -> None:
        # The setups and Lean runs are process groups of their own, out of reach of a
        # terminal's interrupt: kill them here.
        caught.append(signum)
        run_corpus.stopping.set()
        run_corpus.kill_live()

    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, stop)
    ap = argparse.ArgumentParser()
    ap.add_argument("mathlib")
    ap.add_argument("out")
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("--dirs", default="Mathlib,Archive")
    ap.add_argument("--only", default=None, help="comma-separated paths relative to the root")
    a = ap.parse_args()
    root, out = Path(a.mathlib), Path(a.out)
    (out / "src").mkdir(parents=True, exist_ok=True)
    files = []
    for d in a.dirs.split(","):
        for f in sorted((root / d).rglob("*.lean")):
            t = f.read_text()
            nl = re.search(r"\bnlinarith\b", t) is not None
            lc = re.search(r"\blinear_combination\b", t) is not None
            if (nl or lc) and "Mathlib/Tactic/" not in str(f):
                li = re.search(r"\blinarith\b", t) is not None
                po = re.search(r"\bpositivity\b", t) is not None
                files.append((f, nl or li, lc, po))
    if a.only:
        keep = set(a.only.split(","))
        files = [x for x in files if str(x[0].relative_to(root)) in keep]
    if caught:
        sys.exit(128 + caught[0])
    project.ensure()
    if caught:
        sys.exit(128 + caught[0])
    # Each file runs as `lean --setup` with the setup `lake setup-file` gives for its
    # header, which names the imports' build outputs as a downstream build finds them,
    # including those kept only in Lake's artifact cache.
    try:
        env = run_corpus.lake_env()
    except run_corpus.Stopped:
        sys.exit(128 + caught[0])
    harness = run_corpus.harness_digest()
    it = iter(files)
    print(f"{len(files)} files", flush=True)

    def run(f: Path, nl: bool, lc: bool, po: bool) -> None:
        rel = str(f.relative_to(root))
        key = rel.replace("/", "__")
        jl = out / f"{key}.jsonl"
        log = out / f"{key}.log"
        # A file is done when its log ends a Lean run under the same harness modules.
        head = f"RCFUSE-HARNESS {harness}\n".encode()
        if log.exists() and (t := log.read_bytes()).startswith(head):
            m = re.search(rb"^RCFUSE-DONE rc=(-?\d+) s=\d+\.\d cpu=\d+\n\Z", t, re.M)
            if m and launched(t[len(head):], int(m[1])):
                return
        jl.unlink(missing_ok=True)
        text = f.read_text()
        add = ("public import RcfUse.CaptureNl\n" if nl else "") + \
              ("public import RcfUse.CaptureLc\n" if lc else "") + \
              ("public import RcfUse.CapturePos\n" if po else "")
        text, n = re.subn(r"^module\s*$", "module\n" + add, text, count=1, flags=re.M)
        if n == 0:
            text = add.replace("public ", "") + text
        src = out / "src" / f"{key}.lean"
        src.write_text(text)
        # The corpus runner's choice: round-robin over the allowed CPUs, avoiding only
        # those of this run's other files, with no look at the host's load.
        cpu = run_corpus.pick_cpu()
        try:
            e = dict(env)
            e["RCFUSE_CAPTURE_OUT"] = str(jl)
            t0 = time.monotonic()
            with log.open("w") as h:
                h.write(f"RCFUSE-HARNESS {harness}\n")
                h.flush()
                setup = out / "src" / f"{key}.setup.json"
                try:
                    sout, serr, src_rc = run_corpus.run_group(["lake", "setup-file", str(src)],
                                                              dict(os.environ), timeout=FILE_CAP)
                except Exception as ex:  # noqa: BLE001 - recorded as a setup failure
                    sout, serr, src_rc = "", repr(ex), 1
                if src_rc != 0:
                    # No `RCFUSE-DONE` line, so a later run takes the file again.
                    h.write(serr)
                    with lock:
                        failed.append(rel)
                        print(f"{rel} setup failed", flush=True)
                    return
                setup.write_text(sout)
                p = subprocess.Popen(["taskset", "-c", str(cpu), env["LEAN"],
                                      "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
                                      str(src), "--setup", str(setup)],
                                     cwd=PROJECT, env=e, stdout=h, stderr=subprocess.STDOUT,
                                     start_new_session=True)
                with run_corpus.lock:
                    run_corpus.live.add(p.pid)
                if run_corpus.stopping.is_set():
                    os.killpg(p.pid, signal.SIGKILL)
                try:
                    rc = p.wait(timeout=FILE_CAP)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    rc = p.wait()
                with run_corpus.lock:
                    run_corpus.live.discard(p.pid)
                if run_corpus.stopping.is_set():
                    # A file cut off by a stop is not done.
                    return
                if not launched(log.read_bytes()[len(head):], rc):
                    # Lean never ran: no `RCFUSE-DONE` line, so a later run takes the file again.
                    with lock:
                        failed.append(rel)
                        print(f"{rel} did not start (rc={rc})", flush=True)
                    return
                h.write(f"\nRCFUSE-DONE rc={rc} s={time.monotonic() - t0:.1f} cpu={cpu}\n")
            setup.unlink(missing_ok=True)
            with lock:
                print(f"{rel} rc={rc} {time.monotonic() - t0:.0f}s", flush=True)
        finally:
            with run_corpus.lock:
                run_corpus.busy.discard(cpu)

    def worker() -> None:
        while not run_corpus.stopping.is_set():
            with lock:
                nxt = next(it, None)
            if nxt is None:
                return
            try:
                run(*nxt)
            except run_corpus.Stopped:
                return
            except Exception as ex:  # noqa: BLE001 - the file is reported and taken again later
                rel = str(nxt[0].relative_to(root))
                with lock:
                    failed.append(rel)
                    print(f"{rel} failed: {ex!r}", flush=True)

    ths = [threading.Thread(target=worker) for _ in range(a.jobs)]
    for t in ths:
        t.start()
    for t in ths:
        while t.is_alive():
            t.join(timeout=0.5)
    if caught:
        sys.exit(128 + caught[0])
    if failed:
        sys.exit(f"{len(failed)} files were not captured: {', '.join(failed)}")


if __name__ == "__main__":
    main()
