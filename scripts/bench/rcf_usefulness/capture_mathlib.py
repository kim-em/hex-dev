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
decline, so Mathlib's own elaborators run unchanged. Each file is one `lean`
process pinned to a CPU chosen by `scripts/bench/idle_core.py`.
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
import idle_core  # noqa: E402
import project  # noqa: E402

PROJECT = project.PROJECT

FILE_CAP = 1800.0
lock = threading.Lock()
busy: set[int] = set()


def main() -> None:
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
    project.ensure()
    env = dict(os.environ)
    env["LEAN_PATH"] = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT,
                                      capture_output=True, text=True, check=True).stdout.strip()
    lean = subprocess.run(["lake", "env", "which", "lean"], cwd=PROJECT, capture_output=True,
                          text=True, check=True).stdout.strip()
    it = iter(files)
    print(f"{len(files)} files", flush=True)

    def run(f: Path, nl: bool, lc: bool, po: bool) -> None:
        rel = str(f.relative_to(root))
        key = rel.replace("/", "__")
        jl = out / f"{key}.jsonl"
        log = out / f"{key}.log"
        if log.exists() and "RCFUSE-DONE" in log.read_text():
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
        with lock:
            sib = idle_core.sibling_map()
            avoid = set(idle_core.AVOID)
            for c in busy:
                avoid |= sib.get(c, {c})
            cpu = idle_core.pick(frozenset(avoid))
            busy.add(cpu)
        e = dict(env)
        e["RCFUSE_CAPTURE_OUT"] = str(jl)
        t0 = time.monotonic()
        with log.open("w") as h:
            p = subprocess.Popen(["taskset", "-c", str(cpu), lean, "-DautoImplicit=false",
                                  "-DmaxSynthPendingDepth=3", str(src)], cwd=PROJECT, env=e,
                                 stdout=h, stderr=subprocess.STDOUT)
            try:
                rc = p.wait(timeout=FILE_CAP)
            except subprocess.TimeoutExpired:
                os.kill(p.pid, signal.SIGKILL)
                rc = p.wait()
            h.write(f"\nRCFUSE-DONE rc={rc} s={time.monotonic() - t0:.1f} cpu={cpu}\n")
        with lock:
            busy.discard(cpu)
            print(f"{rel} rc={rc} {time.monotonic() - t0:.0f}s", flush=True)

    def worker() -> None:
        while True:
            with lock:
                nxt = next(it, None)
            if nxt is None:
                return
            run(*nxt)

    ths = [threading.Thread(target=worker) for _ in range(a.jobs)]
    for t in ths:
        t.start()
    for t in ths:
        t.join()


if __name__ == "__main__":
    main()
