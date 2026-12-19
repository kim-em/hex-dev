#!/usr/bin/env python3
"""Run `rcf`, `nlinarith`, a routine workflow and the original proof on a corpus.

    run_corpus.py corpus.jsonl results.jsonl [--arms rcf,nlinarith,std,orig,rcf+pi] [--jobs 12]
        [--heartbeats default|0] [--tier realistic,large]

Each corpus line has `id`, `statement` (the text after `example`), `opens` and
optionally `orig` (the original tactic call). Every (goal, arm) attempt is one
`lean` process that imports Mathlib, `HexRealTactic` and
`HexRealCoefficients`, run as `lean --setup` with the module setup that
`lake setup-file` gives once per import header (so the build outputs, from the
build directories or Lake's artifact cache, and the native code of the
precompiled Hex modules are loaded as in a downstream `lake build`, without a
`lake` process per attempt), pinned with `taskset` to one CPU, picked
round-robin over all the allowed CPUs, distinct from the CPUs (and their
siblings) of the other running attempts. The attempt elaborates

    #rcfuse_run "id" "arm" theorem rcfuse_goal <statement> := by <tactic>

with `Elab.async false`, and with `maxHeartbeats 0` unless `--heartbeats default`
asks for Lean's default limit (the release metric's setting), so the time covers tactic search,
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

Results are shared through `--cache` (`~/rcf-scratch/corpus-cache` by default):
an attempt whose key (the revision under test, or the Mathlib pin for an arm
that reads only Mathlib, the attempt's source, the timeout and the generated
harness modules) is already there is not run again, and its recorded result, marked
`cached` with the revision that computed it, is written instead. A paired run
therefore computes main's arms once per main revision, whatever the variant
trees. `--no-cache` neither reads nor writes the cache, for a timing comparison
whose arms must run adjacently; give each such run a fresh output file, whose
own resume would otherwise skip what it already holds.
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import math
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
set_option Elab.async false
"""
# `--heartbeats 0` lifts the heartbeat limit; the default runs at Lean's default
# `maxHeartbeats`, as a user does.
HEARTBEATS = "set_option maxHeartbeats 0\n"
heartbeats = "0"
# The digest of the generated harness modules (`harness_digest`), recorded on each result.
HARNESS = ""

LAPLACE = "set_option trace.nra.laplace true\nset_option trace.cad.laplace true\n"

lock = threading.Lock()
# Process groups of running attempts, killed if the harness itself is stopped.
live: set[int] = set()
# Set by a signal: workers stop taking attempts and kill the running ones.
stopping = threading.Event()


class Stopped(Exception):
    pass


class Busy(Exception):
    """Another process holds the attempt's cache key."""


def kill_live() -> None:
    for pgid in list(live):
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
busy: set[int] = set()
turn = random.randrange(1 << 16)


# Arms whose tactic is fixed Mathlib text: their results depend on the Mathlib pin and
# the toolchain, not on the Hex revision under test. `orig` runs the corpus's own call,
# which may be `rcf`, so it is keyed on the revision.
MATHLIB_ARMS = ("nlinarith", "positivity", "std")
CACHE_DIR = Path.home() / "rcf-scratch" / "corpus-cache"
# Outcomes worth reusing; a crash or a killed attempt is run again.
CACHED = ("proved", "failed", "timeout")


def mathlib_pin() -> str:
    man = json.loads((project.ROOT / "lake-manifest.json").read_text())
    rev = next((p.get("rev") for p in man.get("packages", []) if p.get("name") == "mathlib"), "")
    return f"{rev}/{(project.ROOT / 'lean-toolchain').read_text().strip()}"


def harness_digest() -> str:
    """A hash of the harness modules every attempt imports, as written into the harness
    project (which `--no-ensure` leaves as they are)."""
    h = hashlib.sha256()
    for f in sorted((PROJECT / "RcfUse").rglob("*.lean")):
        h.update(str(f.relative_to(PROJECT)).encode() + b"\0" + f.read_bytes())
    return h.hexdigest()


class Cache:
    """Results shared between runs and between workers, one file per attempt key in
    `CACHE_DIR`: the revision under test (for a Mathlib arm, the Mathlib pin instead),
    the attempt's source, the timeout and the generated harness modules. A key is computed by
    one process at a time (an exclusive lock on `<key>.lock`) and written with
    `os.replace`, so a reader never sees a partial file and two runs on one revision
    never both compute it."""

    def __init__(self, root: Path, harness: str) -> None:
        self.root = root
        self.pin = mathlib_pin()
        self.harness = harness

    def key(self, arm: str, rev: str, src_digest: str | None) -> str:
        pin = ["mathlib", self.pin] if arm in MATHLIB_ARMS else ["tree", rev]
        k = json.dumps([*pin, arm, src_digest, TIMEOUT, self.harness])
        return hashlib.sha256(k.encode()).hexdigest()

    def get_or_run(self, key: str, compute, base: dict, wait: bool) -> dict:
        """The cached result of `key`, or `compute()`'s, stored. If another process is
        computing it and not `wait`, raise `Busy` so the caller can take other work."""
        d = self.root / key[:2]
        d.mkdir(parents=True, exist_ok=True)
        path = d / f"{key}.json"
        with open(d / f"{key}.lock", "w") as lk:
            while True:
                try:
                    fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    if not wait:
                        raise Busy from None
                    if stopping.is_set():
                        raise Stopped from None
                    time.sleep(0.5)
            if path.exists():
                r = json.loads(path.read_text())
                # The revision and time of the run that computed the result.
                return {**r, **base, "cached": r.get("rev"), "cached_at": r.get("cached_at")}
            r = compute()
            if r.get("status") in CACHED:
                part = d / f".{key}.{os.getpid()}.{threading.get_ident()}"
                stamp = time.strftime("%Y-%m-%dT%H:%M:%S%z")
                part.write_text(json.dumps({**r, "cached_at": stamp}, ensure_ascii=False))
                os.replace(part, path)
            return r


def lake_env() -> dict[str, str]:
    """The environment `lake env` sets in the harness project (`LEAN`, `LEAN_PATH`,
    `LD_LIBRARY_PATH`, ...), read once per run."""
    out, err, rc = run_group(["lake", "env", "env", "-0"], dict(os.environ))
    if rc != 0:
        sys.exit(f"`lake env` failed in {PROJECT} (exit {rc}):\n{err}")
    return dict(kv.split("=", 1) for kv in out.split("\0") if "=" in kv)


def header(src: str) -> str:
    """The import lines that open an attempt's source."""
    lines = []
    for ln in src.splitlines():
        if not ln.startswith("import "):
            break
        lines.append(ln)
    return "\n".join(lines) + "\n"


def run_group(cmd: list[str], env: dict[str, str], timeout: float = IMPORT_CAP,
              cwd: Path = PROJECT) -> tuple[str, str, int]:
    """Run `cmd` in its own process group, recorded in `live` so that a stop kills it with
    the Lean processes it starts, as at a timeout. Returns stdout, stderr and the exit code
    (`-9` when killed)."""
    with lock:
        if stopping.is_set():
            raise Stopped
        p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True, start_new_session=True)
        live.add(p.pid)
    # A stop that came before the group was recorded has not killed it.
    if stopping.is_set():
        os.killpg(p.pid, signal.SIGKILL)
    rc = None
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        err += f"\ntimed out after {timeout:.0f} s"
        rc = -9
    finally:
        with lock:
            live.discard(p.pid)
    if stopping.is_set():
        raise Stopped
    return out, err, p.returncode if rc is None else rc


class Setups:
    """One `lake setup-file` per distinct import header, run once and shared by every
    attempt with that header. The setup names the build output of each imported module,
    in the build directories or in Lake's artifact cache, and the shared libraries of
    the precompiled Hex modules, so `lean --setup` loads what `lake lean` would without
    a `lake` process per attempt. Its modules are all imported, whatever the file's
    header says, so attempts with different headers use different setups."""

    def __init__(self, tmp: Path, env: dict[str, str]) -> None:
        self.tmp, self.env = tmp, env
        self.files: dict[str, Path] = {}
        self.lock = threading.Lock()

    def get(self, hdr: str) -> Path:
        with self.lock:
            if hdr not in self.files:
                key = hashlib.sha256(hdr.encode()).hexdigest()[:16]
                stub = self.tmp / f"setup-{key}.lean"
                stub.write_text(hdr)
                if stopping.is_set():
                    raise Stopped
                stdout, stderr, rc = run_group(["lake", "setup-file", str(stub)], self.env)
                if rc != 0:
                    raise RuntimeError(f"lake setup-file failed:\n{stderr[-2000:]}")
                path = self.tmp / f"setup-{key}.json"
                path.write_text(stdout)
                self.files[hdr] = path
            return self.files[hdr]


STD = "first | positivity | (norm_num; done) | nlinarith"
ARMS = ("rcf", "rcf+pi", "nlinarith", "positivity", "std", "orig")
METHODS = ("rcf", "psatz", "virtual_subst", "nra", "cad")


def tactic(row: dict, arm: str) -> str | None:
    """The tactic of an arm: `rcf`, `rcf+pi` (with `HexRealCoefficients.Pi`, only
    on goals mentioning `π`), `nlinarith`, `std` (a fixed routine workflow) or
    `orig` (the original call, where one exists); `positivity` is Mathlib's
    tactic, as a reference arm."""
    if arm == "rcf":
        return "rcf"
    if arm == "rcf+pi":
        return "rcf" if "π" in row["statement"] or "Real.pi" in row["statement"] else None
    if arm in ("nlinarith", "positivity"):
        return arm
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
    hb = HEARTBEATS if heartbeats == "0" else ""
    return (extra + HEADER + hb + opens + f'#rcfuse_run "{row["id"]}" "{arm}"\n'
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
        # A plain round-robin over all the allowed CPUs, from a random start so that
        # two runs do not step through the same CPUs together, skipping those of
        # running attempts and their siblings: no idleness test and no waiting
        # (CLAUDE.md, performance measurements on the shared host).
        pool = sorted(os.sched_getaffinity(0))
        avoid = set()
        for c in busy:
            avoid |= sib.get(c, {c})
        global turn
        for i in range(len(pool)):
            c = pool[(turn + i) % len(pool)]
            if c not in avoid:
                turn = (turn + i + 1) % len(pool)
                busy.add(c)
                return c
        raise RuntimeError("no CPU free of other attempts; lower --jobs")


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


def attempt(row: dict, arm: str, env: dict, setups: Setups, tmp: Path, rev: str,
            cache: Cache | None, wait: bool = True) -> dict:
    tac = tactic(row, arm)
    base = {"id": row["id"], "arm": arm, "tactic": tac, "rev": rev, "source": digest(row, arm),
            "timeout_s": TIMEOUT, "harness": HARNESS}
    if tac is None:
        return {**base, "status": "n/a"}
    src = source(row, arm, tac)
    if cache is None:
        return measure(base, src, env, setups, tmp)
    return cache.get_or_run(cache.key(arm, rev, base["source"]),
                            lambda: measure(base, src, env, setups, tmp), base, wait)


def measure(base: dict, src: str, env: dict, setups: Setups, tmp: Path) -> dict:
    setup = setups.get(header(src))
    f = tmp / f"{base['source'][:24]}.lean"
    f.write_text(src)
    cpu = pick_cpu()
    try:
        return run(base, f, cpu, env, setup)
    finally:
        with lock:
            busy.discard(cpu)
        f.unlink(missing_ok=True)


def run(base: dict, f: Path, cpu: int, env: dict, setup: Path) -> dict:
    """Run one attempt's file on `cpu` under the timeout."""
    load = os.getloadavg()[0]
    t_spawn = time.monotonic()
    mark = f.with_suffix(".mark")
    env = dict(env, RCFUSE_MARK=str(mark))
    with lock:
        if stopping.is_set():
            raise Stopped
        p = subprocess.Popen(["taskset", "-c", str(cpu), env["LEAN"], str(f),
                              "--setup", str(setup)],
                             cwd=PROJECT,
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
    global heartbeats, TIMEOUT, HARNESS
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
    ap.add_argument("--heartbeats", choices=["default", "0"], default="0",
                    help="`default`: Lean's default maxHeartbeats, as a user runs; `0`: unlimited")
    ap.add_argument("--tier", default=None, help="only goals of these tiers (comma-separated)")
    ap.add_argument("--timeout", type=float, default=TIMEOUT,
                    help="wall seconds per attempt "
                         "(60 for the realistic tier, 600 large, 3600 perf)")
    ap.add_argument("--only", default=None, help="comma-separated ids")
    ap.add_argument("--no-ensure", action="store_true",
                    help="skip writing and building the harness project")
    ap.add_argument("--cache", default=str(CACHE_DIR),
                    help="directory of results shared between runs (see `Cache`)")
    ap.add_argument("--no-cache", action="store_true",
                    help="neither read nor write the shared results (the output file's own "
                         "resume still applies: give a fresh output for a full run)")
    a = ap.parse_args()
    rows = [json.loads(l) for l in Path(a.corpus).read_text().splitlines() if l.strip()]
    if a.only:
        keep = set(a.only.split(","))
        rows = [r for r in rows if r["id"] in keep]
    if a.tier:
        tiers = set(a.tier.split(","))
        rows = [r for r in rows if r.get("tier", "realistic") in tiers]
    heartbeats = a.heartbeats
    if not 0 < a.timeout < math.inf:
        sys.exit(f"--timeout must be a positive number of seconds, not {a.timeout}")
    TIMEOUT = a.timeout
    rev = revision()
    # The analysis keeps the last result per goal and arm, so only that one
    # can make an attempt current.
    last: dict[tuple[str, str], tuple[str | None, str | None]] = {}
    res = Path(a.results)
    if res.exists():
        for l in res.read_text().splitlines():
            if l.strip():
                j = json.loads(l)
                last[(j["id"], j["arm"])] = (j.get("rev"), j.get("source"), j.get("timeout_s"),
                                             j.get("harness"))
    ids = [r["id"] for r in rows]
    if len(ids) != len(set(ids)):
        sys.exit(f"duplicate ids in {a.corpus}: {sorted({i for i in ids if ids.count(i) > 1})}")
    arms = list(dict.fromkeys(a.arms.split(",")))
    unknown = [x for x in arms if x not in ARMS and not (x.startswith("m:") and x[2:] in METHODS)]
    if unknown:
        sys.exit(f"unknown arms: {', '.join(unknown)} (known: {', '.join(ARMS)}, m:<method>)")
    own = leased()
    if not a.no_ensure:
        project.ensure()
    harness = HARNESS = harness_digest()
    try:
        lenv = lake_env()
    except Stopped:
        sys.exit(128 + caught[0])
    tasks = [(r, arm) for r in rows for arm in arms
             if last.get((r["id"], arm)) != (rev, digest(r, arm), TIMEOUT, harness)]
    random.Random(0).shuffle(tasks)
    # Attempt sources and the setups go to one disk directory, removed at the end.
    cache = None if a.no_cache else Cache(Path(a.cache), harness)
    tmp = Path(tempfile.mkdtemp(prefix="rcfuse-", dir="/var/tmp"))
    env = dict(lenv, TMPDIR=str(tmp))
    setups = Setups(tmp, dict(os.environ, TMPDIR=str(tmp)))
    # Every setup is made before the first attempt, so none is timed with one.
    try:
        for hdr in sorted({header(source(r, arm, t)) for r, arm in tasks
                           if (t := tactic(r, arm)) is not None}):
            setups.get(hdr)
    except Stopped:
        shutil.rmtree(tmp, ignore_errors=True)
        sys.exit(128 + caught[0])
    except BaseException:
        shutil.rmtree(tmp, ignore_errors=True)
        raise
    it = iter(tasks)
    if own is not None:
        sib = idle_core.sibling_map()
        # One attempt per physical core of the lease.
        cores = {min(sib.get(c, {c}) & set(own) or {c}) for c in own}
        a.jobs = min(a.jobs, len(cores))
    print(f"{len(tasks)} attempts, {a.jobs} jobs", flush=True)

    failures: list[str] = []

    # Attempts whose cache key another run is computing, taken again once the others
    # are done, then waiting for that run.
    deferred: list[tuple[dict, str]] = []

    def worker() -> None:
        while not stopping.is_set():
            with lock:
                nxt = next(it, None)
                wait = nxt is None
                if wait and deferred:
                    nxt = deferred.pop()
            if nxt is None:
                return
            try:
                r = attempt(nxt[0], nxt[1], env, setups, tmp, rev, cache, wait)
            except Busy:
                with lock:
                    deferred.append(nxt)
                continue
            except Stopped:
                return
            except Exception as e:  # noqa: BLE001 - reported, and the run fails
                with lock:
                    failures.append(f"{nxt[0]['id']} {nxt[1]}: {e!r}")
                    print(f"harness error: {failures[-1]}", file=sys.stderr, flush=True)
                continue
            with lock:
                if stopping.is_set():
                    # A result that arrives after a stop, as a cache hit can, is not recorded.
                    return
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
