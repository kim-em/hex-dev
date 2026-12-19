#!/usr/bin/env python3
"""Run `rcf`, `nlinarith`, a routine workflow and the original proof on a corpus.

    run_corpus.py corpus.jsonl results.jsonl [--arms rcf,nlinarith,std,orig,rcf+pi] [--jobs 12]

Each corpus line has `id`, `statement` (the text after `example`), `opens` and
optionally `orig` (the original tactic call). Every (goal, arm) attempt is one
`lean` process that imports Mathlib, `HexRealTactic` and
`HexRealCoefficients`, run through `lake lean` (so the native code of the
precompiled Hex modules is loaded, as in a downstream `lake build`), pinned
with `taskset` to one CPU chosen by
`scripts/bench/idle_core.py` (avoiding the CPUs of the other running
attempts). The attempt elaborates

    #rcfuse_run "id" "arm" theorem rcfuse_goal <statement> := by <tactic>

with `maxHeartbeats 0` and `Elab.async false`, so the time covers tactic search,
proof construction and the kernel check. The timeout is 60 s of wall time from
the `RCFUSE start` line, enforced by killing the process group of the
attempt's recorded PID; an attempt that has reported but not exited is killed
after a further grace period. Each result records the monorepo revision and a
hash of the attempt's source. A result already present in the output with the
same revision and source is skipped, so the script resumes; any other
recorded result is rerun, and the analysis keeps the last result per goal and
arm. An arm `m:<method>` (`m:rcf`, `m:psatz`, `m:virtual_subst`, `m:nra`,
`m:cad`) runs one method stage by stage (`RcfUse.Steps`) and records each
stage's outcome and time under `steps`. With `RCFUSE_LAPLACE=1` in the environment the attempt
also enables `trace.nra.laplace` and `trace.cad.laplace`, and its informational lines from
them (the estimated kernel Laplace work of each `nra` or `cad` certificate) are recorded under
`laplace`. A signal stops the run: running attempts are killed and not recorded,
and the script exits nonzero, as it does when an attempt raises.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import idle_core  # noqa: E402
import project  # noqa: E402

PROJECT = project.PROJECT

TIMEOUT = 60.0
# Time past the timeout for an attempt that finished in time to report.
REPORT_GRACE = 5.0
IMPORT_CAP = 600.0
# Time an attempt may take to exit after reporting its result.
EXIT_GRACE = 30.0
HEADER = """import Mathlib
import HexRealTactic
import HexRealCoefficients
import RcfUse.Run
set_option maxHeartbeats 0
set_option Elab.async false
"""

LAPLACE = "set_option trace.nra.laplace true\nset_option trace.cad.laplace true\n"

lock = threading.Lock()
# Process groups of running attempts, killed if the harness itself is stopped.
live: set[int] = set()
# Set by a signal: workers stop taking attempts and kill the running ones.
stopping = threading.Event()


class Stopped(Exception):
    pass


def kill_live() -> None:
    for pgid in list(live):
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
busy: set[int] = set()


def lean_env() -> dict[str, str]:
    out = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT,
                         capture_output=True, text=True, check=True).stdout.strip()
    env = dict(os.environ)
    env["LEAN_PATH"] = out
    return env


def lean_bin() -> str:
    return subprocess.run(["lake", "env", "which", "lean"], cwd=PROJECT, capture_output=True,
                          text=True, check=True).stdout.strip()


STD = "first | positivity | (norm_num; done) | nlinarith"


def tactic(row: dict, arm: str) -> str | None:
    """The tactic of an arm: `rcf`, `rcf+pi` (with `HexRealCoefficients.Pi`, only
    on goals mentioning `π`), `nlinarith`, `std` (a fixed routine workflow) or
    `orig` (the original call, where one exists)."""
    if arm == "rcf":
        return "rcf"
    if arm == "rcf+pi":
        return "rcf" if "π" in row["statement"] or "Real.pi" in row["statement"] else None
    if arm == "nlinarith":
        return "nlinarith"
    if arm == "std":
        return STD
    if arm.startswith("m:"):
        return f'rcfuse_method "{arm[2:]}"'
    return row.get("orig")


def source(row: dict, arm: str, tac: str) -> str:
    opens = "".join(f"open {o}\n" for o in row.get("opens", []))
    st = row["statement"]
    extra = {"rcf+pi": "import HexRealCoefficients.Pi\n"}.get(arm, "")
    if arm.startswith("m:"):
        extra = "import RcfUse.Steps\n"
    if os.environ.get("RCFUSE_LAPLACE") == "1":
        opens = LAPLACE + opens
    return (extra + HEADER + opens + f'#rcfuse_run "{row["id"]}" "{arm}"\n'
            f"theorem rcfuse_goal {st} := by\n  {tac}\n")


def leased() -> list[int] | None:
    """The CPUs leased to this job by the remote build host (`HEXR_CPUS`, a
    list such as `96-103,110`), or `None` when running locally."""
    spec = os.environ.get("HEXR_CPUS", "").strip()
    if not spec:
        return None
    cpus: list[int] = []
    for part in spec.split(","):
        lo, _, hi = part.partition("-")
        cpus.extend(range(int(lo), int(hi or lo) + 1))
    allowed = os.sched_getaffinity(0)
    usable = [c for c in cpus if c in allowed]
    if not usable:
        raise RuntimeError(f"no leased CPU in {spec} is in this process's affinity mask")
    return usable


def pick_cpu() -> int:
    with lock:
        sib = idle_core.sibling_map()
        if (own := leased()) is not None:
            # Leased CPUs are reserved for this job: take a free one with no busy sibling.
            for c in own:
                if c not in busy and not (sib.get(c, {c}) & busy):
                    busy.add(c)
                    return c
            raise RuntimeError("more attempts than leased CPUs")
        avoid = set(idle_core.AVOID)
        allowed = os.sched_getaffinity(0)
        avoid |= {c for c in sib or range(os.cpu_count() or 1) if c not in allowed}
        for c in busy:
            avoid |= sib.get(c, {c})
        cpu = idle_core.pick(frozenset(avoid))
        # `pick` ignores the exclusions when no CPU is left; never share one.
        if cpu in avoid:
            raise RuntimeError("no CPU free of other attempts; lower --jobs")
        busy.add(cpu)
        return cpu


def revision() -> str:
    """The monorepo commit, with a hash of any uncommitted change outside
    `reports/`, which holds the results themselves."""
    def git(*args: str) -> str:
        return subprocess.run(["git", *args], cwd=project.ROOT, capture_output=True,
                              text=True, check=True).stdout
    rev = git("rev-parse", "HEAD").strip()
    dirty = git("diff", "HEAD", "--", ".", ":!reports")
    if dirty:
        rev += "+" + hashlib.sha256(dirty.encode()).hexdigest()[:12]
    return rev


def digest(row: dict, arm: str) -> str | None:
    """A hash of the attempt's source, or `None` for an arm that does not apply."""
    tac = tactic(row, arm)
    return None if tac is None else hashlib.sha256(source(row, arm, tac).encode()).hexdigest()


def attempt(row: dict, arm: str, env: dict, lean: str, tmp: Path, rev: str) -> dict:
    tac = tactic(row, arm)
    base = {"id": row["id"], "arm": arm, "tactic": tac, "rev": rev, "source": digest(row, arm)}
    if tac is None:
        return {**base, "status": "n/a"}
    f = tmp / f"{abs(hash((row['id'], arm)))}.lean"
    f.write_text(source(row, arm, tac))
    cpu = pick_cpu()
    try:
        return run(base, f, cpu, env)
    finally:
        with lock:
            busy.discard(cpu)
        f.unlink(missing_ok=True)


def run(base: dict, f: Path, cpu: int, env: dict) -> dict:
    """Run one attempt's file on `cpu` under the timeout."""
    load = os.getloadavg()[0]
    t_spawn = time.monotonic()
    mark = f.with_suffix(".mark")
    env = dict(env, RCFUSE_MARK=str(mark))
    with lock:
        if stopping.is_set():
            raise Stopped
        p = subprocess.Popen(["taskset", "-c", str(cpu), "lake", "lean", str(f)], cwd=PROJECT,
                             env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, start_new_session=True)
        live.add(p.pid)
    lines: list[str] = []
    started: list[float] = []
    result: list[dict] = []

    def reader() -> None:
        assert p.stdout is not None
        for ln in p.stdout:
            lines.append(ln.rstrip("\n"))
            if ln.startswith("RCFUSE start"):
                started.append(time.monotonic())
            elif ln.startswith("RCFUSE result "):
                result.append(json.loads(ln[len("RCFUSE result "):]))

    th = threading.Thread(target=reader, daemon=True)
    th.start()
    killed = None
    reported: list[float] = []
    while p.poll() is None:
        now = time.monotonic()
        if not started and mark.exists():
            started.append(now)
        res_file = Path(str(mark) + ".result")
        if not result and res_file.exists():
            try:
                result.append(json.loads(res_file.read_text()))
            except ValueError:
                pass
        if result and not reported:
            reported.append(now)
        if stopping.is_set():
            killed = "stopped"
        elif started and now - started[0] > TIMEOUT + REPORT_GRACE and not result:
            killed = "timeout"
        elif not started and now - t_spawn > IMPORT_CAP:
            killed = "import_cap"
        elif reported and now - reported[0] > EXIT_GRACE:
            killed = "exit_hang"
        if killed:
            os.killpg(p.pid, signal.SIGKILL)
            break
        time.sleep(0.05)
    t_end = time.monotonic()
    p.wait()
    with lock:
        live.discard(p.pid)
    th.join(timeout=5)
    res_file = Path(str(mark) + ".result")
    if not result and res_file.exists():
        try:
            result.append(json.loads(res_file.read_text()))
        except ValueError:
            pass  # cut off when the attempt was killed
    steps_file = Path(str(mark) + ".steps")
    steps = None
    if steps_file.exists():
        steps = []
        for ln in steps_file.read_text().splitlines():
            try:
                steps.append(json.loads(ln))
            except ValueError:
                # A line cut off when the attempt was killed.
                steps.append({"stage": "?", "status": "partial"})
    mark.unlink(missing_ok=True)
    res_file.unlink(missing_ok=True)
    steps_file.unlink(missing_ok=True)
    if killed == "stopped" or stopping.is_set():
        raise Stopped
    out = {**base, "cpu": cpu, "load1": load,
           "import_s": round(started[0] - t_spawn, 2) if started else None}
    if steps is not None:
        out["steps"] = steps
    if os.environ.get("RCFUSE_LAPLACE") == "1":
        out["laplace"] = [ln for ln in lines if ".laplace]" in ln or "Laplace" in ln]
    if result:
        r = result[0]
        status = "proved" if r["proved"] else "failed"
        if r["ms"] > TIMEOUT * 1000:
            status = "timeout"
        out.update(status=status, ms=r["ms"], axioms=r["axioms"], errors=r["errors"])
    elif killed == "timeout":
        out.update(status="timeout", ms=round((t_end - started[0]) * 1000, 1))
    else:
        out.update(status="crash", tail=lines[-15:], killed=killed, rc=p.returncode)
    return out


def main() -> None:
    caught: list[int] = []

    def stop(signum: int, _frame: object) -> None:
        caught.append(signum)
        stopping.set()
        kill_live()

    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, stop)
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("results")
    ap.add_argument("--arms", default="rcf,nlinarith,std,orig,rcf+pi")
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("--only", default=None, help="comma-separated ids")
    ap.add_argument("--no-ensure", action="store_true",
                    help="skip writing and building the harness project")
    a = ap.parse_args()
    rows = [json.loads(l) for l in Path(a.corpus).read_text().splitlines() if l.strip()]
    if a.only:
        keep = set(a.only.split(","))
        rows = [r for r in rows if r["id"] in keep]
    rev = revision()
    # The analysis keeps the last result per goal and arm, so only that one
    # can make an attempt current.
    last: dict[tuple[str, str], tuple[str | None, str | None]] = {}
    res = Path(a.results)
    if res.exists():
        for l in res.read_text().splitlines():
            if l.strip():
                j = json.loads(l)
                last[(j["id"], j["arm"])] = (j.get("rev"), j.get("source"))
    tasks = [(r, arm) for r in rows for arm in a.arms.split(",")
             if last.get((r["id"], arm)) != (rev, digest(r, arm))]
    random.Random(0).shuffle(tasks)
    if not a.no_ensure:
        project.ensure()
    env, lean = lean_env(), lean_bin()
    # Attempt sources and `lake lean`'s per-call temporary file
    # (leanprover/lean4#17238) go to one disk directory, removed at the end.
    tmp = Path(tempfile.mkdtemp(prefix="rcfuse-", dir="/var/tmp"))
    env = dict(env, TMPDIR=str(tmp))
    it = iter(tasks)
    if (own := leased()) is not None:
        sib = idle_core.sibling_map()
        # One attempt per physical core of the lease.
        cores = {min(sib.get(c, {c}) & set(own) or {c}) for c in own}
        a.jobs = min(a.jobs, len(cores))
    print(f"{len(tasks)} attempts, {a.jobs} jobs", flush=True)

    failures: list[str] = []

    def worker() -> None:
        while not stopping.is_set():
            with lock:
                nxt = next(it, None)
            if nxt is None:
                return
            try:
                r = attempt(nxt[0], nxt[1], env, lean, tmp, rev)
            except Stopped:
                return
            except Exception as e:  # noqa: BLE001 - reported, and the run fails
                with lock:
                    failures.append(f"{nxt[0]['id']} {nxt[1]}: {e!r}")
                    print(f"harness error: {failures[-1]}", file=sys.stderr, flush=True)
                continue
            with lock:
                try:
                    with res.open("a") as h:
                        h.write(json.dumps(r, ensure_ascii=False) + "\n")
                except OSError as e:
                    failures.append(f"{r['id']} {r['arm']}: {e!r}")
                    print(f"harness error: {failures[-1]}", file=sys.stderr, flush=True)
                    stopping.set()
                    return
                print(f"{r['id']} {r['arm']} {r['status']} {r.get('ms', '')}", flush=True)

    ths = [threading.Thread(target=worker) for _ in range(a.jobs)]
    for t in ths:
        t.start()
    try:
        for t in ths:
            while t.is_alive():
                t.join(timeout=0.5)
    finally:
        kill_live()
        shutil.rmtree(tmp, ignore_errors=True)
    if caught:
        sys.exit(128 + caught[0])
    if failures:
        sys.exit(f"{len(failures)} attempts raised; they were not recorded")


if __name__ == "__main__":
    main()
