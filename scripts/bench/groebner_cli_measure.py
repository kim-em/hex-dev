#!/usr/bin/env python3
"""Retain matched development sweeps of the standalone unchecked F4 driver.

Supply a frozen binary/source manifest and suite JSON. Legacy suites keep inputs
as sibling files <case>.json and <case>.ms; fixed-corpus suites (the output of
groebner_corpus.py) name each case's JSON input and are filtered with --split
and --cases. With --comparator, arm B is msolve, Groebner.jl, Giac or Singular
(see groebner_comparators.py), reading inputs rendered from the same JSON and
returning complete reduced grevlex bases. Each campaign uses adjacent AB then
BA, leased CPUs on the Linux shared host and identical GNU-time wrappers.
With a comparator, `--previous` adds arm P, a second frozen Hex build (the
before arm of a before/after comparison), `--second-route` adds arm R, the
same Hex build on another `--route` (arm A's route is `--hex-route`), and
`--second-signature-f4` adds arm M, the msolve comparator with another
`--signature-f4` policy, and `--second-comparator` adds arm X, a second
external comparator on the same inputs. `--orders` replaces the two
blocks by trial-major repetitions in the given arm orders, each arm taking
every position equally often (for example the six orders of A, B and P).
`--warm` reads each arm's executable, GNU time and the shared libraries the
dynamic loader resolves for it once before the schedule, untimed, so no arm
pays a cold page cache that the others do not. Every process records its
user and system CPU time beside its wall time.
--threads 1 (default) is the single-thread route; larger counts are a separate
parallel mode in which Hex still runs its single algorithm thread. Complete outputs are independently
parsed. Partial campaigns, failures and mismatches are retained and cannot
establish coverage or leadership. Certificate generation/checking is excluded.
"""

from pathlib import Path
import argparse, os, sys, json, hashlib, subprocess, time, resource, select, signal, ctypes, math, statistics, shutil
import contextlib, fcntl, io, threading

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease
from scripts.bench.neutral import host, neutral
from scripts.oracle.groebner_singular import polynomial, canonical, expression
from scripts.bench.groebner_measure import FAMILY
from scripts.bench.groebner_freeze import msolve_build
from scripts.bench.sweep_freshness import fingerprint, index_listing
from scripts.bench import groebner_comparators as comparators
from scripts.bench import groebner_comparator_capsule as capsule_packer


def read_rss(path):
    """A killed GNU-time wrapper may leave no memory observation."""
    try:
        lines = path.read_text().splitlines()
    except OSError:
        return None
    return int(lines[-1]) if lines and lines[-1].isascii() and lines[-1].isdigit() else None


def atomic_json(path, value):
    """Keep the preceding complete checkpoint if publication runs out of space."""
    pending = path.with_name(path.name + ".pending")
    try:
        with pending.open("w") as stream:
            json.dump(neutral(value), stream, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(pending, path)
    finally:
        pending.unlink(missing_ok=True)


def canonical_in_place(basis):
    """`canonical(basis)`, reusing `basis`'s list: each polynomial is replaced by
    its sorted terms as it is reached, so the original and canonical forms are
    not both held whole. A `CompactBasis` is already canonical."""
    if isinstance(basis, comparators.CompactBasis):
        return basis
    for i, f in enumerate(basis):
        basis[i] = sorted((tuple(powers), c) for powers, c in f) if f else None
    basis[:] = [f for f in basis if f is not None]
    basis.sort()
    return basis


def basis_digest(basis):
    """SHA-256 of `json.dumps(basis, separators=(",", ":"))`, encoded one
    polynomial at a time instead of as one string."""
    if isinstance(basis, comparators.CompactBasis):
        return basis.digest()
    digest = hashlib.sha256(b"[")
    for i, f in enumerate(basis):
        if i:
            digest.update(b",")
        digest.update(json.dumps(f, separators=(",", ":")).encode())
    digest.update(b"]")
    return digest.hexdigest()


BASIS_FIELD = ',"basis":['
HEAD_LIMIT = 1 << 20  # the metadata before the basis is a few hundred bytes


def read_candidate(source, chunk=1 << 24):
    """Hex's candidate output with its `basis` streamed into a `CompactBasis`.

    The driver writes one JSON object whose `basis` array follows the other
    metadata fields (`emitCandidate`). The fields before and after the array are
    parsed as JSON, and the array one polynomial at a time, so neither the text
    nor the parsed basis is held whole. Returns None for any output this layout
    does not cover; the caller then parses the whole object, which also gives
    an invalid output its usual error. `source` is a path or an open text
    stream."""
    decoder = json.JSONDecoder()
    try:
        with (open(source) if isinstance(source, (str, os.PathLike))
              else contextlib.nullcontext(source)) as stream:
            text = stream.read(chunk)
            at = text.find(BASIS_FIELD)
            while at < 0 and len(text) < HEAD_LIMIT:
                data = stream.read(chunk)
                if not data:
                    return None
                text += data
                at = text.find(BASIS_FIELD)
            if at < 0:
                return None
            head = json.loads(text[:at] + "}")
            if not isinstance(head, dict) or "basis" in head:
                return None
            basis = comparators.CompactBasis(head.get("variables"))
            text, at, done, first = text[at + len(BASIS_FIELD):], 0, False, True

            def skip():
                nonlocal text, at, done
                while True:
                    while at < len(text) and text[at] in " \t\n\r":
                        at += 1
                    if at < len(text) or done:
                        return at < len(text)
                    data = stream.read(chunk)
                    done = not data
                    text, at = text[at:] + data, 0

            while True:
                if not skip():
                    return None
                if text[at] == "]":
                    at += 1
                    break
                if not first:
                    if text[at] != ",":
                        return None
                    at += 1
                    if not skip():
                        return None
                first = False
                while True:
                    try:
                        f, end = decoder.raw_decode(text, at)
                        break
                    except json.JSONDecodeError:
                        if done:
                            return None
                        data = stream.read(chunk)
                        done = not data
                        text, at = text[at:] + data, 0
                if not isinstance(f, list):
                    return None
                basis.add(f)
                at = end
                if at > chunk:
                    text, at = text[at:], 0
            rest = (text[at:] + stream.read()).strip(" \t\n\r")
        if rest == "}":
            tail = {}
        elif rest.startswith(","):
            tail = json.loads("{" + rest[1:])
        else:
            return None
        if not isinstance(tail, dict) or "basis" in tail:
            return None
    except (ValueError, TypeError, KeyError, IndexError):
        return None
    return {**head, **tail, "basis": basis}


F_SETPIPE_SZ = 1031  # fcntl.F_SETPIPE_SZ, Linux
PIPE_BYTES = 1 << 20  # the default /proc/sys/fs/pipe-max-size


class Capture:
    """One output of a measured process, read from a pipe into memory.

    A thread free to run on any CPU drains the pipe as fast as it is written,
    so the process never waits on a disk; the output is hashed and parsed after the process
    exits, outside its timing. `cap` is the per-file output limit: RLIMIT_FSIZE does
    not apply to pipes, so the first `cap` bytes are kept, as the limit leaves
    them in a file, and the first byte past them calls `stop()` once, which
    sends the process the SIGXFSZ the limit would. `capped` records it, since a
    process may finish its last writes into the pipe and exit before the
    signal arrives; its output is then still limited."""

    def __init__(self, path, fd, cap, stop):
        self.path, self.cap, self.stop = Path(path), cap, stop
        self.buffer, self.size, self.written, self.capped = io.BytesIO(), 0, False, False
        self.thread = threading.Thread(target=self.drain, args=(fd,), daemon=True)
        self.thread.start()

    def drain(self, fd):
        # Free to run on any CPU, so it neither shares the measured process's leased
        # CPU nor waits for a busy other one; and a larger pipe, so it is woken less often.
        try:
            os.sched_setaffinity(threading.get_native_id(), range(os.cpu_count() or 1))
        except OSError:
            pass
        try:
            fcntl.fcntl(fd, F_SETPIPE_SZ, PIPE_BYTES)
        except OSError:
            pass
        try:
            while data := os.read(fd, 1 << 20):
                keep = data[:max(self.cap - self.size, 0)]
                self.buffer.write(keep)
                self.size += len(keep)
                if len(keep) < len(data) and not self.capped:
                    self.capped = True
                    self.stop()
        finally:
            os.close(fd)

    def sha256(self):
        return hashlib.sha256(self.buffer.getbuffer()).hexdigest()

    @contextlib.contextmanager
    def text(self):
        """The output as a text stream, decoded as `Path.read_text` decodes a file."""
        self.buffer.seek(0)
        stream = io.TextIOWrapper(self.buffer)
        try:
            yield stream
        finally:
            stream.detach()

    def write(self):
        """Write the output to its path, as the file a process writing it directly leaves."""
        if not self.written:
            with self.path.open("wb") as stream:
                stream.write(self.buffer.getbuffer())
            self.written = True


def capture_pipe(path, cap, stop):
    """A `Capture` of a new pipe, and the pipe's write end for the process."""
    read, write = os.pipe()
    return Capture(path, read, cap, stop), write


def capture_fifo(path, cap, stop):
    """A `Capture` of whatever a process writes to `path`, made a FIFO, and a
    write end the caller holds until the process exits and then closes: the
    capture sees end of file only after that, however often the process opens
    `path`, and also when it never does."""
    path = Path(path)
    path.unlink(missing_ok=True)
    os.mkfifo(path)
    read = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    keeper = os.open(path, os.O_WRONLY | os.O_NONBLOCK)
    os.set_blocking(read, True)
    return Capture(path, read, cap, stop), keeper


def stop_child(pid):
    """Send SIGXFSZ to the measured process under the GNU-time wrapper `pid`,
    which reports it as RLIMIT_FSIZE's 128 + SIGXFSZ with the child's rusage."""
    try:
        children = Path(f"/proc/{pid}/task/{pid}/children").read_text().split()
    except OSError:
        return
    for child in children:
        try:
            os.kill(int(child), signal.SIGXFSZ)
        except ProcessLookupError:
            pass


def checkpoint_sample(directory, metadata, record):
    """Journal exact completed timings before publishing their updated context."""
    metadata["samples"].append(record)
    with (directory / "samples.jsonl").open("a") as stream:
        stream.write(json.dumps(neutral(record)) + "\n")
        stream.flush()
        os.fsync(stream.fileno())
    atomic_json(directory / "metadata.json", metadata)


def check_orders(orders, arms):
    """Every order is a permutation of `arms`, and every arm has the same mean
    position (AB/BA, a Latin square, all permutations, or an order and its reverse)."""
    if not orders or any(sorted(order) != sorted(arms) for order in orders):
        raise ValueError(f"each order must be a permutation of {arms}")
    totals = {arm: sum(order.index(arm) for order in orders) for arm in arms}
    if len(set(totals.values())) != 1:
        raise ValueError(f"orders do not balance arm positions: {totals}")


SCHED_TICK = 10  # seconds between run-queue samples of a measured process


def schedstat(pid):
    """`/proc` schedstat of the processes under the GNU-time wrapper `pid`,
    summed over their threads: CPU time, time waiting on a run queue (both in
    nanoseconds) and timeslices. None once they have exited."""
    total = [0, 0, 0]
    try:
        children = Path(f"/proc/{pid}/task/{pid}/children").read_text().split()
        for child in children:
            for task in Path(f"/proc/{child}/task").iterdir():
                for i, value in enumerate((task / "schedstat").read_text().split()[:3]):
                    total[i] += int(value)
    except (OSError, ValueError):
        return None
    return total if children else None


def cgroup_cpu():
    """The cpu.stat counters of this process's cgroup (CPU use and any
    throttling), without its path."""
    try:
        path = Path("/proc/self/cgroup").read_text().splitlines()[0].split(":", 2)[2]
        lines = Path("/sys/fs/cgroup" + path, "cpu.stat").read_text().splitlines()
        return {key: int(value) for key, value in (line.split() for line in lines)}
    except (OSError, ValueError, IndexError):
        return None


def group_cpu(pgid):
    """User and system CPU nanoseconds of the processes in group `pgid`, from /proc."""
    tick = os.sysconf("SC_CLK_TCK")
    user = system = 0
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        try:
            stat = Path("/proc", entry, "stat").read_text()
        except OSError:
            continue
        fields = stat[stat.rindex(")") + 2:].split()
        # fields[0] is field 3 (state): pgrp is field 5, utime..cstime are fields 14..17
        if int(fields[2]) == pgid:
            user += int(fields[11]) + int(fields[13])
            system += int(fields[12]) + int(fields[14])
    return round(user * 1e9 / tick), round(system * 1e9 / tick)


def shared_libraries(ldd_output):
    """Absolute paths of the libraries `ldd` reports as resolved, the loader included."""
    paths = []
    for line in ldd_output.splitlines():
        words = line.split()
        if "=>" in words:
            target = words[words.index("=>") + 1]
            if target.startswith("/"):
                paths.append(target)
        elif words and words[0].startswith("/"):
            paths.append(words[0])
    return paths


def warm(path, environment):
    """Read an executable and its resolved shared libraries once (untimed); return what was read."""
    files = [Path(path).resolve()]
    listed = subprocess.run(["ldd", str(path)], env=environment, capture_output=True, text=True)
    if listed.returncode == 0:
        files += [Path(p).resolve() for p in shared_libraries(listed.stdout)]
    read = []
    for file in dict.fromkeys(files):
        digest = hashlib.sha256()
        with file.open("rb") as stream:
            while chunk := stream.read(1 << 20):
                digest.update(chunk)
        read.append({"path": str(file), "bytes": file.stat().st_size, "sha256": digest.hexdigest()})
    return read


def main():
    if not __debug__:
        raise RuntimeError("measurement validation requires Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--suite", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--start-index", type=int, default=0,
                        help="continue the fixed process schedule; earlier samples must be retained separately")
    parser.add_argument("--hex", type=Path, required=True)
    parser.add_argument("--sampled", action="store_true")
    parser.add_argument("--seed", type=int, default=10987)
    parser.add_argument("--block-rows", type=int, default=32)
    parser.add_argument("--zero-tests", type=int, default=3)
    parser.add_argument("--min-targets", type=int, default=0)
    parser.add_argument("--baseline-min-targets", type=int)
    parser.add_argument("--hex-scheduling", choices=["degree", "sugar"])
    parser.add_argument("--hex-dense-pivots", choices=["true", "false"])
    parser.add_argument("--baseline-dense-pivots", choices=["true", "false"])
    parser.add_argument("--hex-binary-pivots", choices=["true", "false"])
    parser.add_argument("--baseline-binary-pivots", choices=["true", "false"])
    parser.add_argument("--hex-delayed-reduction", choices=["true", "false"])
    parser.add_argument("--baseline-delayed-reduction", choices=["true", "false"])
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--baseline-sampled", action="store_true")
    parser.add_argument("--baseline-manifest", type=Path)
    parser.add_argument("--baseline-scheduling", choices=["degree", "sugar"])
    parser.add_argument("--msolve", type=Path)
    parser.add_argument("--msolve-source", type=Path)
    parser.add_argument("--msolve-mode", type=int, choices=[2, 42], default=2)
    parser.add_argument("--msolve-signature-f4", type=int, choices=[-1, 0, 1, 2],
                        help="pass --signature-f4 to msolve; omitted runs msolve's default "
                        "(signature-based F4 first, -1, over prime fields below 2^31)")
    parser.add_argument("--comparator", choices=comparators.NAMES,
                        help="external comparator for arm B; --msolve implies msolve")
    parser.add_argument("--comparator-binary", type=Path,
                        help="comparator executable (msolve: the source tree's .libs/msolve)")
    parser.add_argument("--julia-project", type=Path)
    parser.add_argument("--julia-depot", type=Path)
    parser.add_argument("--julia-sysimage", type=Path, help="optional Groebner.jl PackageCompiler sysimage")
    parser.add_argument("--groebnerjl-linalg", choices=["deterministic", "randomized", "las_vegas"],
                        default="deterministic")
    parser.add_argument("--singular-algorithm", choices=comparators.SINGULAR_ALGORITHMS, default="slimgb")
    parser.add_argument("--mathicgb-reducer", type=int,
                        help="mgb -reducer code for every field (default: F4 below 2^16, else classic)")
    parser.add_argument("--threads", type=int, default=1,
                        help="comparator algorithm threads and leased CPUs; Hex uses one thread")
    parser.add_argument("--split", help="fixed-corpus split to measure (default primary)")
    parser.add_argument("--cases", action="append", default=[],
                        help="comma-separated case names to measure (repeatable); default all")
    parser.add_argument("--time", default=shutil.which("time"))
    parser.add_argument("--previous", type=Path,
                        help="frozen Hex binary of the before arm P (comparator mode only)")
    parser.add_argument("--previous-manifest", type=Path, help="freeze manifest of --previous")
    parser.add_argument("--orders", default="AB,BA",
                        help="comma-separated arm orders, one repetition each (default AB,BA)")
    parser.add_argument("--hex-route", choices=["f4", "signature", "auto"],
                        help="pass --route to the Hex arms A and P (default: the driver's default)")
    parser.add_argument("--second-route", choices=["f4", "signature", "auto"],
                        help="add arm R: arm A's Hex build with this --route")
    parser.add_argument("--second-signature-f4", type=int, choices=[-1, 0, 1, 2],
                        help="add arm M: the msolve comparator with this --signature-f4")
    parser.add_argument("--second-comparator", choices=comparators.NAMES,
                        help="add arm X: another external comparator (not msolve) on the same inputs")
    parser.add_argument("--second-comparator-binary", type=Path, help="arm X's executable")
    parser.add_argument("--cpu-seconds", type=int,
                        help="time out on this much user+system CPU (RLIMIT_CPU) instead of the "
                             "protocol's wall-clock limit; needs --wall-seconds as a backstop")
    parser.add_argument("--wall-seconds", type=int, help="wall-clock limit per process (default: the protocol's)")
    parser.add_argument("--output-bytes", type=int,
                        help="per-file output cap (RLIMIT_FSIZE; default: the protocol's)")
    parser.add_argument("--omit-outputs", action="store_true",
                        help="after each run's own checks, hash and delete its outputs that a capsule omits "
                             "(digests kept in the output directory's sidecar for the capsule packer)")
    parser.add_argument("--warm", action="store_true",
                        help="read every arm's executable and shared libraries before the schedule")
    args = parser.parse_args()
    if not 0 <= args.seed < 2**64 or not 1 <= args.block_rows <= 4096 or args.zero_tests < 1 or args.min_targets < 0 or (args.baseline_min_targets is not None and args.baseline_min_targets < 0):
        parser.error("invalid sampling controls")
    if args.baseline_min_targets is not None and not args.baseline_sampled:
        parser.error("--baseline-min-targets requires --baseline-sampled")
    if args.min_targets and not args.sampled:
        parser.error("--min-targets requires --sampled")
    candidate_key = "sample" if args.sampled else "compute"
    if args.baseline_sampled and not (args.sampled and args.baseline):
        parser.error("--baseline-sampled requires --sampled and --baseline")

    def minimum_targets(arm):
        return args.baseline_min_targets if arm == "A" and args.baseline_sampled and args.baseline_min_targets is not None else args.min_targets

    def sampled_arm(arm):
        return args.sampled and not (args.baseline and arm == "A" and not args.baseline_sampled)

    comparator = "msolve" if args.msolve else args.comparator
    if args.msolve and args.comparator not in (None, "msolve"):
        parser.error("--msolve conflicts with another --comparator")
    if args.msolve and args.comparator_binary:
        parser.error("give the msolve executable once")
    comparator_binary = args.msolve or args.comparator_binary
    if comparator and not comparator_binary:
        parser.error("--comparator requires --comparator-binary")
    if comparator == "groebnerjl" and not (args.julia_project and args.julia_depot):
        parser.error("Groebner.jl requires --julia-project and --julia-depot")
    if args.threads < 1 or (args.threads > 1 and comparator not in comparators.PARALLEL):
        parser.error("parallel mode requires a comparator with a parallel route")
    if sum(map(bool, [args.reference, args.baseline, comparator])) != 1:
        parser.error("select exactly one of --reference, --baseline or --comparator/--msolve")
    if bool(args.baseline) != bool(args.baseline_manifest):
        parser.error("--baseline and --baseline-manifest are required together")
    if args.baseline_scheduling and not args.baseline:
        parser.error("--baseline-scheduling requires --baseline")
    if args.baseline_dense_pivots is not None and not args.baseline:
        parser.error("--baseline-dense-pivots requires --baseline")
    if args.baseline_binary_pivots is not None and not args.baseline:
        parser.error("--baseline-binary-pivots requires --baseline")
    if args.baseline_delayed_reduction is not None and not args.baseline:
        parser.error("--baseline-delayed-reduction requires --baseline")
    if args.sampled and (args.hex_delayed_reduction is not None or args.baseline_delayed_reduction is not None):
        parser.error("delayed reduction controls require the deterministic driver")
    if args.sampled and (args.hex_binary_pivots is not None or args.baseline_binary_pivots is not None):
        parser.error("binary pivot controls require the deterministic driver")
    if args.sampled and (args.hex_dense_pivots is not None or args.baseline_dense_pivots is not None):
        parser.error("dense pivot controls require the deterministic driver")
    if comparator == "msolve" and not args.msolve_source:
        parser.error("--msolve requires --msolve-source for provenance")
    if bool(args.previous) != bool(args.previous_manifest):
        parser.error("--previous and --previous-manifest are required together")
    if args.previous and (not comparator or args.sampled):
        parser.error("--previous adds a deterministic Hex arm to a comparator campaign")
    if args.second_route and not comparator:
        parser.error("--second-route adds a Hex arm to a comparator campaign")
    if args.second_signature_f4 is not None and comparator != "msolve":
        parser.error("--second-signature-f4 requires the msolve comparator")
    if args.second_signature_f4 is not None and args.second_signature_f4 == args.msolve_signature_f4:
        parser.error("--second-signature-f4 must differ from arm B's policy")
    if args.second_comparator and (not comparator or args.second_comparator in (comparator, "msolve")
                                   or not args.second_comparator_binary):
        parser.error("--second-comparator adds a non-msolve comparator other than arm B's, "
                     "with --second-comparator-binary, to a comparator campaign")
    if args.second_comparator and args.threads > 1 and args.second_comparator not in comparators.PARALLEL:
        parser.error("parallel mode requires a second comparator with a parallel route")
    if args.second_route and not args.hex_route:
        # The default route depends on the build under test, so arm A's route is explicit.
        parser.error("--second-route requires --hex-route")
    if args.second_route and args.second_route == args.hex_route:
        parser.error("--second-route must differ from arm A's route")
    if (args.hex_route or args.second_route) and args.sampled:
        parser.error("route controls require the deterministic driver")
    arms = ("AB" + ("P" if args.previous else "") + ("R" if args.second_route else "")
            + ("M" if args.second_signature_f4 is not None else "") + ("X" if args.second_comparator else ""))
    # External comparator of each comparator arm.
    engines = {arm: name for arm, name in
               [("B", comparator), ("M", comparator), ("X", args.second_comparator)] if name and arm in arms}
    orders = [order for order in args.orders.split(",") if order]
    try:
        check_orders(orders, arms)
    except ValueError as error:
        parser.error(str(error))
    if orders != ["AB", "BA"] and not comparator:
        parser.error("--orders requires a comparator campaign")
    if not args.time:
        parser.error("GNU time is required for child peak RSS")
    time_version = subprocess.check_output([args.time, "--version"], text=True)
    if "GNU" not in time_version:
        parser.error("--time must select GNU time")
    manifest = json.loads(args.manifest.read_text())
    root = args.suite.resolve().parent
    plan = json.loads(args.suite.read_text())
    corpus = all("input" in case for case in plan["cases"])
    if corpus:
        split = args.split or "primary"
        plan["cases"] = [case for case in plan["cases"] if case["split"] == split]
    elif args.split:
        parser.error("--split requires a fixed-corpus suite")
    selected = [name for group in args.cases for name in group.split(",") if name]
    if selected:
        known = {case["name"] for case in plan["cases"]}
        if not set(selected) <= known:
            parser.error("unknown cases: " + ", ".join(sorted(set(selected) - known)))
        plan["cases"] = [case for case in plan["cases"] if case["name"] in selected]
    if not plan["cases"]:
        parser.error("no cases selected")
    timeout_seconds = args.wall_seconds or plan["protocol"].get(
        "timeout_seconds", plan["protocol"].get("wall_seconds_per_process"))
    if args.cpu_seconds is not None and (args.wall_seconds is None or args.wall_seconds <= args.cpu_seconds):
        parser.error("--cpu-seconds needs a larger --wall-seconds backstop")
    if args.msolve_signature_f4 is not None and comparator != "msolve":
        parser.error("--msolve-signature-f4 requires the msolve comparator")
    comparator_options = {"msolve_mode": args.msolve_mode,
                          "msolve_signature_f4": args.msolve_signature_f4,
                          "julia_project": args.julia_project.resolve() if args.julia_project else None,
                          "julia_depot": args.julia_depot.resolve() if args.julia_depot else None,
                          "julia_sysimage": args.julia_sysimage.resolve() if args.julia_sysimage else None,
                          "groebnerjl_linalg": args.groebnerjl_linalg,
                          "singular_algorithm": args.singular_algorithm,
                          "mathicgb_reducer": args.mathicgb_reducer}
    schedule_size = len(orders) * len(arms) * len(plan["cases"])
    if not 0 <= args.start_index <= schedule_size:
        parser.error("start index exceeds the fixed process schedule")
    mode = args.msolve_mode if comparator == "msolve" else None
    out = args.output.resolve()
    out.mkdir(exist_ok=False)

    def sha(path):
        with path.open("rb") as stream:
            return hashlib.file_digest(stream, "sha256").hexdigest()

    def check_sources():
        dirty = subprocess.check_output(
            ["git", "diff", "--name-only"], cwd=ROOT, text=True
        ).splitlines()
        dirty += subprocess.check_output(
            ["git", "ls-files", "--others", "--exclude-standard"], cwd=ROOT, text=True
        ).splitlines()
        if any(FAMILY.matches(path) for path in dirty):
            parser.error("stage every measured source before fingerprinting")
        listing = index_listing(FAMILY)
        if (
            listing != manifest["source_manifest"]
            or fingerprint(listing) != manifest["source_fingerprint"]
        ):
            parser.error("current staged sources differ from the frozen manifest")
        return fingerprint(listing)

    check_sources()
    leases = []
    try:
        for _ in range(args.threads):
            leases.append(cpu_lease())
    except RuntimeError:
        for _, held in leases:
            held.close()
        raise
    cpus = sorted(c for c, _ in leases)
    cpu = cpus[0] if args.threads == 1 else cpus

    class Leases:
        def close(self):
            for _, held in leases:
                held.close()

    lease = Leases()
    os.sched_setaffinity(0, set(cpus))
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    if sha(args.hex.resolve()) != manifest["binary_sha256"][candidate_key]:
        parser.error("Hex binary differs from frozen manifest")
    if (
        args.reference
        and sha(args.reference.resolve())
        != manifest["binary_sha256"][candidate_key+"-reference"]
    ):
        parser.error("reference binary differs from frozen manifest")
    baseline_manifest = None
    if args.baseline:
        baseline_manifest = json.loads(args.baseline_manifest.read_text())
        if (
            sha(args.baseline.resolve())
            != baseline_manifest["binary_sha256"]["sample" if args.baseline_sampled else "compute"]
        ):
            parser.error("baseline binary differs from its frozen manifest")
    previous_manifest = None
    if args.previous:
        previous_manifest = json.loads(args.previous_manifest.read_text())
        if sha(args.previous.resolve()) != previous_manifest["binary_sha256"]["compute"]:
            parser.error("previous binary differs from its frozen manifest")
    inputs = out / "inputs"
    inputs.mkdir()
    shutil.copy2(args.suite, inputs / args.suite.name)
    if corpus:
        (inputs / "selected-cases.json").write_text(
            json.dumps([c["name"] for c in plan["cases"]], indent=2) + "\n")
    for case in plan["cases"]:
        if corpus:
            source = root / case["input"]
            assert sha(source) == case["input_sha256"], "corpus input differs from its suite hash"
            shutil.copy2(source, inputs / (case["name"] + ".json"))
        else:
            for extension in [".json"] + ([".ms"] if comparator in (None, "msolve") else []):
                shutil.copy2(
                    root / (case["name"] + extension), inputs / (case["name"] + extension)
                )
        for engine in dict.fromkeys(engines.values()):
            if not corpus and engine == "msolve":
                continue
            payload = json.loads((inputs / (case["name"] + ".json")).read_text())
            assert (payload["p"], payload["variables"], payload["order"]) == (
                case["p"], case["variables"], "grevlex"), "comparator input metadata differs"
            (inputs / (case["name"] + comparators.EXTENSION[engine])).write_text(
                comparators.render(engine, payload, args.threads, comparator_options))
    root = inputs
    if mode and not corpus:
        for case in plan["cases"]:
            payload = json.loads((root / (case["name"] + ".json")).read_text())
            assert payload["order"] == "grevlex", "msolve mode requires grevlex"
            assert (payload["p"], payload["variables"]) == (
                case["p"],
                case["variables"],
            )
            lines = (root / (case["name"] + ".ms")).read_text().splitlines()
            assert lines[0].split(",") == [f"x{i}" for i in range(case["variables"])]
            assert int(lines[1]) == case["p"]
            texts = [
                text.strip() for text in "".join(lines[2:]).split(",") if text.strip()
            ]
            observed = [
                polynomial(text, case["variables"], case["p"]) for text in texts
            ]
            expected = [
                polynomial(expression(f), case["variables"], case["p"])
                for f in payload["generators"]
            ]
            assert [f for f in observed if f] == [f for f in expected if f], (
                "generator mismatch"
            )
    cliargs = [
        "--work",
        "100000000000",
        "--packed-bytes",
        str(16 * 1024**3),
        "--pairs",
        "100000000",
        "--monomials",
        "10000000",
        "--matrix-entries",
        "1000000000",
    ]
    if "hex_limits" in plan["protocol"]:
        specified = plan["protocol"]["hex_limits"]
        allowed = {"work", "packed-bytes", "monomials", "pairs", "rounds",
                   "matrix-entries", "matrix-rows", "batch-size", "basis", "variables"}
        assert set(specified) == allowed and all(type(v) is int and v > 0 for v in specified.values()), \
            "invalid explicit Hex resource limits"
        cliargs = [part for key, value in specified.items() for part in ["--" + key, str(value)]]
    binaries = {
        "A": (args.hex if comparator else args.baseline or args.reference).resolve(),
        "B": (comparator_binary if comparator else args.hex).resolve(),
    }
    environments = {arm: dict(env) for arm in ["A", "B"]}
    if comparator:
        environments["B"] = comparators.environment(comparator, env, args.threads, comparator_options)
    scheduling = {
        "A": args.hex_scheduling
        if comparator
        else args.baseline_scheduling
        if args.baseline
        else args.hex_scheduling,
        "B": None if comparator else args.hex_scheduling,
    }
    dense_pivots = {
        "A": args.hex_dense_pivots if comparator or not args.baseline else args.baseline_dense_pivots,
        "B": None if comparator else args.hex_dense_pivots,
    }
    delayed_reduction = {
        "A": args.hex_delayed_reduction if comparator or not args.baseline else args.baseline_delayed_reduction,
        "B": None if comparator else args.hex_delayed_reduction,
    }
    binary_pivots = {
        "A": args.hex_binary_pivots if comparator or not args.baseline else args.baseline_binary_pivots,
        "B": None if comparator else args.hex_binary_pivots,
    }
    route = {"A": args.hex_route}
    hex_arms = [arm for arm in ["P", "R"] if arm in arms]
    if args.previous:
        # The before arm is the same deterministic driver at another commit.
        binaries["P"] = args.previous.resolve()
        route["P"] = args.hex_route
    if args.second_route:
        # The same build on another route.
        binaries["R"] = binaries["A"]
        route["R"] = args.second_route
    for arm in hex_arms:
        # Every extra Hex arm runs with arm A's controls.
        environments[arm] = dict(env)
        for controls in (scheduling, dense_pivots, delayed_reduction, binary_pivots):
            controls[arm] = controls["A"]
    arm_options = {"B": comparator_options}
    if "M" in arms:
        arm_options["M"] = dict(comparator_options, msolve_signature_f4=args.second_signature_f4)
    if comparator == "msolve":
        library_path = str(args.msolve_source.resolve() / "src/neogb/.libs")
        inherited = environments["B"].get("LD_LIBRARY_PATH", "")
        environments["B"]["LD_LIBRARY_PATH"] = library_path + (
            ":" + inherited if inherited else ""
        )
    if "M" in arms:
        binaries["M"] = binaries["B"]
        environments["M"] = dict(environments["B"])
    if "X" in arms:
        binaries["X"] = args.second_comparator_binary.resolve()
        environments["X"] = comparators.environment(args.second_comparator, env, args.threads, comparator_options)
        arm_options["X"] = comparator_options
    legacy = orders == ["AB", "BA"] and arms == "AB"
    m = {
        **manifest,
        "cpu": cpu,
        "threads": args.threads,
        "hex_threads": 1,
        "comparator": comparator,
        "comparator_options": {k: str(v) if isinstance(v, Path) else v
                               for k, v in comparator_options.items()} if comparator else None,
        "comparator_provenance": comparators.provenance(comparator, comparator_binary, comparator_options)
        if comparator and comparator != "msolve" else None,
        "selected_cases": [c["name"] for c in plan["cases"]],
        "corpus_split": (args.split or "primary") if corpus else None,
        "requested_scheduling": scheduling,
        "requested_dense_pivots": dense_pivots,
        "requested_binary_pivots": binary_pivots,
        "requested_delayed_reduction": delayed_reduction,
        "host": host(),
        "load_start": os.getloadavg(),
        "cgroup_cpu_start": cgroup_cpu(),
        "suite_sha256": sha(args.suite),
        "timeout_seconds": timeout_seconds,
        "cpu_seconds": args.cpu_seconds,
        "schedule": "two fixed blocks, adjacent AB then BA per input; retain all completed samples"
        if legacy else
        f"trial-major repetitions in orders {','.join(orders)}; within a repetition the arms of each "
        "input run adjacently; retain all completed samples",
        "arms": arms,
        "orders": orders,
        "requested_route": route,
        "second_comparator_options": {k: str(v) if isinstance(v, Path) else v
                                      for k, v in arm_options["M"].items()} if "M" in arms else None,
        "second_comparator": args.second_comparator,
        "second_comparator_provenance": comparators.provenance(
            args.second_comparator, args.second_comparator_binary, comparator_options)
        if args.second_comparator else None,
        "start_index": args.start_index,
        "expected_schedule_size": schedule_size,
        "contract": "Full unchecked reduced candidates; no certificate generation, independent final certification or kernel replay in timing. GNU time wrapper is identical on both arms and supplies post-exec peak RSS; wall time includes wrapper/launch/startup/parse/full output. A/B are ordinary/minimal SDK initialization of identical driver code unless msolve mode is present, then A is the dedicated driver and B is msolve full reduced grevlex output. One algorithm thread; resource caps match. No quiet-host filtering.",
        "baseline_source_fingerprint": (baseline_manifest or manifest)[
            "source_fingerprint"
        ],
        "baseline_manifest": baseline_manifest,
        "baseline_manifest_sha256": sha(args.baseline_manifest)
        if args.baseline_manifest
        else None,
        "script": Path(__file__).read_text(),
        "samples": [],
        "msolve_mode": mode,
        "sampled": args.sampled,
        "baseline_sampled": args.baseline_sampled,
        "sampling_controls": {"seed": args.seed,"block_rows": args.block_rows,"total_zero_tests": args.zero_tests,"minimum_targets": args.min_targets} if args.sampled else None,
        "baseline_sampling_min_targets": minimum_targets("A") if args.baseline_sampled else None,
        "binary_sha256": {a: sha(f) for a, f in binaries.items()},
        "time_version": time_version,
        "time_sha256": sha(Path(args.time).resolve()),
        "protocol": {
            **plan["protocol"],
            "A": "Hex unchecked candidate"
            if comparator
            else "previous unchecked candidate driver"
            if args.baseline
            else "identical driver, full initialization",
            "B": f"msolve direct ELF, mode {mode}, signature F4 "
            f"{'default' if args.msolve_signature_f4 is None else args.msolve_signature_f4}, "
            f"{args.threads} thread(s)"
            if mode
            else f"{comparator}, {args.threads} thread(s)"
            if comparator
            else "new unchecked candidate driver"
            if args.baseline
            else "identical driver, minimal initialization",
            **({"P": "Hex unchecked candidate, before arm (previous frozen build)"} if args.previous else {}),
            **({"R": f"Hex unchecked candidate, arm A's build on route {args.second_route}"}
               if args.second_route else {}),
            **({"M": f"msolve direct ELF, mode {mode}, signature F4 {args.second_signature_f4}, "
                     f"{args.threads} thread(s)"} if "M" in arms else {}),
            **({"X": f"{args.second_comparator}, {args.threads} thread(s)"} if "X" in arms else {}),
        },
        "previous_manifest": {key: previous_manifest[key] for key in
                              ["commit", "source_fingerprint", "binary_sha256"]} if previous_manifest else None,
        "previous_manifest_sha256": sha(args.previous_manifest) if args.previous_manifest else None,
        "manifest_binary_sha256": manifest["binary_sha256"],
        "helper_sha256": {
            name: sha(ROOT / name)
            for name in [
                "scripts/bench/cpu_lease.py",
                "scripts/bench/groebner_freeze.py",
                "scripts/oracle/groebner_singular.py",
                "scripts/oracle/common.py",
                "scripts/bench/sweep_freshness.py",
                "scripts/bench/groebner_comparators.py",
                "scripts/bench/groebner_julia_driver.jl",
            ]
        },
        "child_environment": {
            arm: {
                key: value
                for key, value in environment.items()
                if key
                in [
                    "LD_LIBRARY_PATH",
                    "LD_PRELOAD",
                    "LANG",
                    "LC_ALL",
                    "TZ",
                    "OMP_NUM_THREADS",
                    "OPENBLAS_NUM_THREADS",
                    "MKL_NUM_THREADS",
                ]
            }
            for arm, environment in environments.items()
        },
        "input_sha256": {f.name: sha(f) for f in sorted(inputs.iterdir())},
    }
    if args.baseline:
        m["contract"] = (
            "Full unchecked reduced candidates with recorded frozen source manifests and explicit controls; algorithm statistics, dense-pivot admission and degree/sugar scheduling may differ, but complete reduced bases and all other field/order/batch/random-state metadata must agree. Requested dense-pivot controls and requested/returned scheduling are retained for each arm; older baselines without that field use their archived source's default. Candidate time includes canonicalization, F4 and final interreduction; process time additionally includes initialization, parse, full output and identical GNU-time wrappers. Certificate generation, independent final certification and kernel checking are excluded. One thread, matched resource caps, adjacent AB then BA; every completed sample retained."
        )
    if args.sampled:
        m["contract"] = ("Full unchecked reduced candidates, with explicit sampled F4 using SplitMix64 full-field rejection draws and total-zero stopping, without a probability bound. The --baseline arm uses the recorded deterministic or sampled producer; --reference compares two initializers of the same sampled driver; an msolve arm retains its recorded mode. Random-state and sampling metadata are checked against each producer's controls. Complete mathematical bases and common field/order/batch metadata must agree outside timing. Candidate timing includes canonicalization, F4 and interreduction. Process timing also includes initialization, parsing, full output and identical GNU-time wrappers. Certificate generation, independent certification and kernel checking are excluded; no checked-computation speedup is claimed. One algorithm thread, matched resource caps, adjacent AB then BA, all completed samples retained.")
    if comparator and comparator != "msolve":
        m["contract"] = (
            f"Full unchecked Hex reduced candidates against {comparator}'s complete reduced grevlex basis "
            "over the same prime field and variable precedence, rendered from the same JSON input. "
            "Whole-process wall time includes launch, startup, parse, computation and full output under "
            "identical GNU-time wrappers. Comparator outputs are scaled to monic form before comparison "
            "(count retained). Groebner.jl additionally reports an in-process call time after a same-field "
            "warm-up (comparator_nanos), compared separately with Hex candidateNanos. "
            f"Comparator threads {args.threads}; Hex runs one algorithm thread. Matched resource caps, "
            "adjacent AB then BA, every completed sample retained. No certificate generation or kernel checking.")
    if mode:
        ms = args.msolve_source.resolve()
        assert comparator_binary.resolve() == (ms / ".libs/msolve").resolve(), (
            "execute the recorded source tree's .libs/msolve ELF directly"
        )
        m["msolve_build"] = msolve_build(ms)
        m.update(
            msolve_commit=subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=ms, text=True
            ).strip(),
            msolve_engine_sha256=sha(ms / "src/neogb/.libs/libneogb.so.4.0.0"),
            msolve_cli_sha256=sha(ms / ".libs/msolve"),
            msolve_build_flags={
                str(f): "\n".join(
                    line
                    for line in f.read_text().splitlines()
                    if line.startswith(
                        ("CC =", "CFLAGS =", "CPPFLAGS =", "LDFLAGS =", "LIBS =")
                    )
                )
                for f in [ms / "Makefile", ms / "src/neogb/Makefile"]
            },
        )
    libc = ctypes.CDLL(None, use_errno=True)
    try:
        libc.pidfd_open.argtypes = [ctypes.c_int, ctypes.c_uint]
        libc.pidfd_open.restype = ctypes.c_int
    except AttributeError:
        # glibc before 2.36 lacks the wrapper. Python's os.pidfd_open uses the
        # syscall, but only in a Python built against headers that declare it;
        # otherwise call the syscall (434 on x86-64 and arm64) directly.
        def raw_pidfd_open(pid, flags):
            if not hasattr(os, "pidfd_open"):
                return libc_raw.syscall(434, ctypes.c_int(pid), ctypes.c_uint(flags))
            try:
                return os.pidfd_open(pid, flags)
            except OSError as error:
                ctypes.set_errno(error.errno)
                return -1
        libc_raw = libc
        libc = type("Libc", (), {"pidfd_open": staticmethod(raw_pidfd_open)})()

    output_bytes = args.output_bytes or plan["protocol"].get("output_bytes_per_file", 64 * 1024**2)
    m["output_bytes_per_file"] = output_bytes
    # Hex runs one algorithm thread, so in parallel mode only the comparator
    # arm sees every leased CPU; Hex stays on the first.
    affinity = {arm: set(cpus) if arm in engines else {cpus[0]} for arm in arms}
    m["arm_affinity"] = {arm: sorted(v) for arm, v in affinity.items()}
    if args.warm:
        # Untimed: equal page-cache state for every arm before the first timed process.
        m["warmed"] = {arm: warm(binaries[arm], environments[arm]) for arm in arms}
        m["warmed"]["time"] = warm(Path(args.time), env)

    def limits(arm):
        def apply():
            os.setsid()
            os.sched_setaffinity(0, affinity[arm])
            resource.setrlimit(
                resource.RLIMIT_AS, (plan["protocol"]["address_space_bytes"],) * 2
            )
            resource.setrlimit(resource.RLIMIT_FSIZE, (output_bytes,) * 2)
            if args.cpu_seconds is not None:
                # SIGXCPU at the soft limit; SIGKILL a second later if it is ignored.
                resource.setrlimit(resource.RLIMIT_CPU, (args.cpu_seconds, args.cpu_seconds + 1))
                # SIGXCPU and SIGXFSZ dump core by default; writing a multi-GiB
                # core would add minutes of wall clock and disk traffic.
                resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        return apply

    def cpu_limited(returncode, usage):
        if args.cpu_seconds is None:
            return False
        if returncode in (128 + signal.SIGXCPU, -signal.SIGXCPU):
            return True
        return returncode in (128 + signal.SIGKILL, -signal.SIGKILL) and \
            usage.ru_utime + usage.ru_stime >= args.cpu_seconds

    finished_schedule = False
    m["campaign_status"] = "running"
    try:
        atomic_json(out / "metadata.json", m)
        for block, order in enumerate(orders):
            for case_index, case in enumerate(plan["cases"]):
                bases = {}
                results = {}
                pair_records = []
                for arm_index, arm in enumerate(order):
                    schedule_index = len(arms)*(block*len(plan["cases"])+case_index)+arm_index
                    if schedule_index < args.start_index:
                        continue
                    prefix = f"{case['name']}-b{block}-{arm}"
                    rss = out / (prefix + ".rss")
                    basisfile = out / (prefix + ".basis")
                    program = (
                        comparators.command(
                            engines[arm], binaries[arm],
                            root / (case["name"] + comparators.EXTENSION[engines[arm]]),
                            basisfile, args.threads, arm_options[arm])
                        if arm in engines
                        else [
                            str(binaries[arm]),
                            *cliargs,
                            *(["--route", route[arm]] if route.get(arm) else []),
                            *(["--seed",str(args.seed),"--block-rows",str(args.block_rows),"--zero-tests",str(args.zero_tests),*(["--min-targets",str(minimum_targets(arm))] if minimum_targets(arm) else [])]
                              if sampled_arm(arm) else []),
                            *(
                                ["--scheduling", scheduling[arm]]
                                if scheduling[arm]
                                else []
                            ),
                            *(["--dense-pivots",dense_pivots[arm]] if dense_pivots[arm] is not None else []),
                            *(["--binary-pivots",binary_pivots[arm]] if binary_pivots[arm] is not None else []),
                            *(["--delayed-reduction",delayed_reduction[arm]] if delayed_reduction[arm] is not None else []),
                            str(root / (case["name"] + ".json")),
                        ]
                    )
                    command = [args.time, "-f", "%M", "-o", str(rss), *program]
                    # Hex's stdout and msolve's stdout and basis are read from pipes
                    # into memory (`Capture`); other comparators write files.
                    captures, keeper, measured = {}, None, {}
                    if arm not in engines or engines[arm] == "msolve":
                        def stop():
                            stop_child(measured["pid"])
                        captures["stdout"], stdout = capture_pipe(out / (prefix + ".stdout"), output_bytes, stop)
                        if arm in engines:
                            captures["basis"], keeper = capture_fifo(basisfile, output_bytes, stop)
                    start = time.monotonic_ns()
                    timeout = False
                    with (
                        (contextlib.nullcontext(stdout) if captures
                         else (out / (prefix + ".stdout")).open("wb")) as stdout,
                        (out / (prefix + ".stderr")).open("wb") as stderr,
                    ):
                        proc = subprocess.Popen(
                            command,
                            stdout=stdout,
                            stderr=stderr,
                            env=environments[arm],
                            preexec_fn=limits(arm),
                            cwd=out,  # Giac writes session files into its working directory
                        )
                        measured["pid"] = proc.pid
                        if captures:
                            os.close(stdout)
                        fd = libc.pidfd_open(proc.pid, 0)
                        if fd < 0:
                            raise OSError(ctypes.get_errno(), "pidfd_open")
                        try:
                            # Woken every SCHED_TICK seconds to sample the run-queue wait;
                            # the last sample before exit is recorded.
                            deadline = None if timeout_seconds is None else time.monotonic() + timeout_seconds
                            sched = None
                            while True:
                                wait = SCHED_TICK if deadline is None else min(
                                    SCHED_TICK, max(deadline - time.monotonic(), 0))
                                ready, _, _ = select.select([fd], [], [], wait)
                                if ready or (deadline is not None and time.monotonic() >= deadline):
                                    break
                                sample = schedstat(proc.pid)
                                if sample:
                                    sched = (sample, time.monotonic_ns() - start)
                            sampled = None
                            if not ready:
                                timeout = True
                                # Killing the wrapper discards its child's rusage, so
                                # read the group's CPU time while it is stopped.
                                os.killpg(proc.pid, signal.SIGSTOP)
                                sampled = group_cpu(proc.pid)
                                os.killpg(proc.pid, signal.SIGKILL)
                            _, status, usage = os.wait4(proc.pid, 0)
                            proc.returncode = os.waitstatus_to_exitcode(status)
                        finally:
                            os.close(fd)
                    elapsed = time.monotonic_ns() - start
                    if keeper is not None:
                        os.close(keeper)
                    for capture in captures.values():
                        capture.thread.join()
                    if "basis" in captures:
                        basisfile.unlink()
                    capped = any(capture.capped for capture in captures.values())

                    def materialise():
                        for capture in captures.values():
                            capture.write()

                    if not args.omit_outputs:
                        materialise()
                    else:
                        for capture in captures.values():
                            if not capsule_packer.omitted(capture.path, capture.size):
                                capture.write()
                    record = {
                        "case": case["name"],
                        "family": case["family"],
                        "p": case["p"],
                        "block": block,
                        "arm": arm,
                        "schedule_index": schedule_index,
                        "command": command,
                        "wall_nanos": elapsed,
                        # rusage of the GNU-time wrapper, which includes its reaped child;
                        # at the wall-clock limit, the group's CPU time read before the kill
                        "user_nanos": round(usage.ru_utime * 1e9) if sampled is None else sampled[0],
                        "system_nanos": round(usage.ru_stime * 1e9) if sampled is None else sampled[1],
                        # GNU time reports a child killed by RLIMIT_FSIZE as 128 + SIGXFSZ,
                        # and one stopped by RLIMIT_CPU as 128 + SIGXCPU (or SIGKILL after it).
                        "status": "timeout"
                        if timeout or cpu_limited(proc.returncode, usage)
                        else "ok"
                        if proc.returncode == 0 and not capped
                        else "output_limit"
                        if proc.returncode in (128 + signal.SIGXFSZ, -signal.SIGXFSZ) or capped
                        else "failed",
                        "returncode": proc.returncode,
                        **({"limit": "wall" if timeout else "cpu" if cpu_limited(proc.returncode, usage)
                            else None} if args.cpu_seconds is not None else {}),
                        "peak_rss_kib": read_rss(rss),
                        # Diagnostics of a wall clock well above CPU time: voluntary switches
                        # are waits (IO, sleep), involuntary ones preemption; the run-queue
                        # wait is the last sample before exit (none for runs under SCHED_TICK).
                        "voluntary_switches": usage.ru_nvcsw,
                        "involuntary_switches": usage.ru_nivcsw,
                        **({"schedstat": {"cpu_nanos": sched[0][0], "run_queue_nanos": sched[0][1],
                                          "timeslices": sched[0][2], "at_wall_nanos": sched[1]}}
                           if sched else {}),
                        "complete_basis_equal": False,
                    }
                    if proc.returncode == 0 and not capped:
                        try:
                            if arm in engines:
                                if "basis" in captures:
                                    with captures["basis"].text() as basis:
                                        bases[arm], extras = comparators.parse_compact(
                                            engines[arm], out / (prefix + ".stdout"), basisfile, case,
                                            args.threads, basis=basis, materialise=materialise)
                                else:
                                    bases[arm], extras = comparators.parse_compact(
                                        engines[arm], out / (prefix + ".stdout"), basisfile, case, args.threads)
                                record.update(extras)
                            else:
                                payload = None
                                if captures:
                                    with captures["stdout"].text() as candidate:
                                        payload = read_candidate(candidate)
                                if payload is None:
                                    materialise()
                                    payload = read_candidate(out / (prefix + ".stdout")) or json.loads(
                                        (out / (prefix + ".stdout")).read_text()
                                    )
                                assert payload["kind"] == "unchecked_candidate"
                                if route.get(arm):
                                    assert payload["statistics"].get("route") == route[arm], \
                                        "requested route was ignored"
                                if comparator:
                                    assert (payload["p"], payload["variables"], payload["order"]) == (
                                        case["p"], case["variables"], "grevlex"), "Hex output metadata differs"
                                selected = payload.get("scheduling")
                                if selected is None:
                                    assert (
                                        args.baseline
                                        and arm == "A"
                                        and scheduling[arm] is None
                                    ), "missing scheduling metadata"
                                else:
                                    assert selected in ["degree", "sugar"], (
                                        "invalid scheduling metadata"
                                    )
                                if scheduling[arm] is not None:
                                    assert selected == scheduling[arm], (
                                        "requested scheduling was ignored"
                                    )
                                if sampled_arm(arm):
                                    assert payload["algorithm"] == "f4-sampled"
                                    assert (payload["seed"],payload["blockRows"],payload["totalZeroTests"]) == (args.seed,args.block_rows,args.zero_tests)
                                    assert payload["randomState"] == (args.seed+payload["sampling"]["randomWords"]*0x9e3779b97f4a7c15) % 2**64
                                    assert payload.get("minimumTargets",0) == minimum_targets(arm)
                                    record["sampling"] = payload["sampling"]
                                    record["random_state"] = payload["randomState"]
                                elif args.sampled:
                                    assert payload["randomState"] == 0
                                record["scheduling"] = selected
                                if binary_pivots[arm] is not None:
                                    assert payload["binaryPivots"] == (binary_pivots[arm] == "true"), "requested binary pivot control was ignored"
                                elif "binaryPivots" in payload:
                                    # The default policy depends on the driver's revision.
                                    assert isinstance(payload["binaryPivots"], bool), "invalid binary pivot policy"
                                if delayed_reduction[arm] is not None:
                                    assert payload["delayedReduction"] == (delayed_reduction[arm] == "true"), "requested delayed reduction was ignored"
                                elif "delayedReduction" in payload:
                                    # The default policy depends on the driver's revision.
                                    assert isinstance(payload["delayedReduction"], bool), "invalid delayed reduction policy"
                                bases[arm] = canonical_in_place(payload.pop("basis"))
                                results[arm] = {
                                    k: v
                                    for k, v in payload.items()
                                    if k
                                    not in (
                                        [
                                            "basis",
                                            "candidateNanos",
                                            "statistics",
                                            "scheduling",
                                            "binaryPivots",
                                            "delayedReduction",
                                        ]
                                        if args.baseline
                                        else ["basis", "candidateNanos"]
                                    )
                                }
                                if args.baseline_sampled:
                                    results[arm].setdefault("minimumTargets",0)
                                    results[arm]["statistics"] = payload["statistics"]
                                    results[arm]["scheduling"] = selected
                                record["statistics"] = {
                                    **payload["statistics"],
                                    "candidate_nanos": payload["candidateNanos"],
                                }
                                del payload  # not held while the next run's output is parsed
                        except (
                            ValueError,
                            TypeError,
                            KeyError,
                            AssertionError,
                            IndexError,
                            OSError,
                        ) as error:
                            record["status"] = "invalid_output"
                            record["error"] = str(error)
                            bases.pop(arm, None)
                            results.pop(arm, None)
                    if arm in bases:
                        # Same canonical encoding on both arms, so equality stays checkable
                        # when the raw outputs are later omitted from a capsule. Only the
                        # digest is kept: the pair's bases are compared by it.
                        record["canonical_basis_sha256"] = basis_digest(bases[arm])
                        record["basis_polynomials"] = len(bases[arm])
                        bases[arm] = record["canonical_basis_sha256"]
                    # Outputs held only in memory are omitted from the capsule: their
                    # digests are recorded before the sample that refers to them.
                    capsule_packer.record_omitted(out, [(capture.path, capture.sha256())
                                                        for capture in captures.values() if not capture.written])
                    captures.clear()
                    checkpoint_sample(out, m, record)
                    if args.omit_outputs:
                        # Parsed and hashed above; the capsule keeps only digests of large outputs.
                        capsule_packer.omit(out, out.glob(prefix + ".*"))
                    pair_records.append(record)
                    print(prefix, record["status"], round(elapsed / 1e6, 2), flush=True)
                equal = len(bases) == len(arms) and all(basis == bases["A"] for basis in bases.values())
                if not comparator and len(results) == 2:
                    if args.sampled and args.baseline and (not args.baseline_sampled or minimum_targets("A") != minimum_targets("B")):
                        common = ["kind","p","variables","order","batchSize"]
                        equal = equal and all(results["A"][key] == results["B"][key] for key in common)
                    else:
                        equal = equal and results["A"] == results["B"]
                for sample in pair_records:
                    sample["complete_basis_equal"] = equal
                atomic_json(out / "metadata.json", m)
        finished_schedule = True
    finally:
        m["binary_sha256_after"] = {
            arm: sha(binary) for arm, binary in binaries.items()
        }
        after = index_listing(FAMILY)
        dirty = subprocess.check_output(
            ["git", "diff", "--name-only"], cwd=ROOT, text=True
        ).splitlines()
        dirty += subprocess.check_output(
            ["git", "ls-files", "--others", "--exclude-standard"], cwd=ROOT, text=True
        ).splitlines()
        m["source_fingerprint_after"] = fingerprint(after)
        m["source_unchanged"] = after == manifest["source_manifest"] and not any(
            FAMILY.matches(p) for p in dirty
        )
        if mode:
            m["msolve_build_after"] = msolve_build(ms, require_clean=False)
            m["source_unchanged"] = (
                m["source_unchanged"] and m["msolve_build_after"] == m["msolve_build"]
            )
            m["msolve_engine_sha256_after"] = sha(
                ms / "src/neogb/.libs/libneogb.so.4.0.0"
            )
            m["source_unchanged"] = (
                m["source_unchanged"]
                and m["msolve_engine_sha256_after"] == m["msolve_engine_sha256"]
            )
        m["load_end"] = os.getloadavg()
        m["cgroup_cpu_end"] = cgroup_cpu()
        m["campaign_status"] = "completed" if finished_schedule else "interrupted"
        try:
            atomic_json(out / "metadata.json", m)
        finally:
            lease.close()
    def sample(name, block, arm):
        return next((s for s in m["samples"]
                     if s["case"] == name and s["block"] == block and s["arm"] == arm), None)

    def paired(x, y):
        """Both processes completed with the same complete basis."""
        if x is None or y is None or not x["status"] == y["status"] == "ok":
            return False
        if legacy:
            return x["complete_basis_equal"]
        digest = x.get("canonical_basis_sha256")
        return digest is not None and digest == y.get("canonical_basis_sha256")

    def cpu_time(s):
        return s.get("user_nanos", 0) + s.get("system_nanos", 0)

    ratios = []
    families = {}
    fields = {}
    inner = {}
    steps, cpu_families, cpu_steps = {}, {}, {}
    for case in plan["cases"]:
        for block in range(len(orders)):
            a, b, p = [sample(case["name"], block, arm) for arm in "ABP"]
            if paired(a, b):
                r = (
                    a["wall_nanos"] / b["wall_nanos"]
                    if comparator
                    else b["wall_nanos"] / a["wall_nanos"]
                )
                ratios.append(r)
                families.setdefault(case["family"], []).append(r)
                fields.setdefault(str(case["p"]), []).append(r)
                if comparator and "comparator_nanos" in b and "statistics" in a:
                    inner.setdefault(case["family"], []).append(
                        a["statistics"]["candidate_nanos"] / b["comparator_nanos"])
                if comparator and cpu_time(a) > 0 and cpu_time(b) > 0:
                    cpu_families.setdefault(case["family"], []).append(cpu_time(a) / cpu_time(b))
            if paired(a, p):
                steps.setdefault(case["family"], []).append(a["wall_nanos"] / p["wall_nanos"])
                if cpu_time(a) > 0 and cpu_time(p) > 0:
                    cpu_steps.setdefault(case["family"], []).append(cpu_time(a) / cpu_time(p))
    combos = {}
    if len(arms) > 2:
        for i, x in enumerate(arms):
            for y in arms[i + 1:]:
                wall, cpu = {}, {}
                for case in plan["cases"]:
                    for block in range(len(orders)):
                        sx, sy = sample(case["name"], block, x), sample(case["name"], block, y)
                        if paired(sx, sy):
                            wall.setdefault(case["family"], []).append(sx["wall_nanos"] / sy["wall_nanos"])
                            if cpu_time(sx) > 0 and cpu_time(sy) > 0:
                                cpu.setdefault(case["family"], []).append(cpu_time(sx) / cpu_time(sy))
                combos[f"{x}/{y}"] = (wall, cpu)
    g = lambda v: math.exp(sum(map(math.log, v)) / len(v)) if v else None
    # Solved means completed in every repetition; partial completions are reported apart.
    ok_blocks = {}
    for s in m["samples"]:
        if s["status"] == "ok":
            ok_blocks.setdefault((s["arm"], s["case"]), set()).add(s["block"])
    every = set(range(len(orders)))
    solved = {arm: sorted(c["name"] for c in plan["cases"] if ok_blocks.get((arm, c["name"])) == every)
              for arm in arms}
    one_block = {arm: sorted(c["name"] for c in plan["cases"]
                             if 0 < len(ok_blocks.get((arm, c["name"]), ())) < len(orders))
                 for arm in arms}
    summary = {
        "cpu": cpu,
        "samples": len(m["samples"]),
        "complete_bases_equal": sum(s["complete_basis_equal"] for s in m["samples"])
        // len(arms),
        "paired_inputs": len(plan["cases"]) * len(orders),
        "missing_processes": schedule_size - len(m["samples"]),
        "missing_rss_observations": sum(s["peak_rss_kib"] is None for s in m["samples"]),
        "successful_processes": {
            arm: sum(s["arm"] == arm and s["status"] == "ok" for s in m["samples"])
            for arm in arms
        },
        "timeouts": sum(s["status"] == "timeout" for s in m["samples"]),
        "output_limits": sum(s["status"] == "output_limit" for s in m["samples"]),
        "failed_processes": sum(s["status"] != "ok" for s in m["samples"]),
        "ratio_direction": f"Hex/{comparator} process"
        if comparator
        else "candidate/baseline process"
        if args.baseline
        else "minimal/full process",
        "geomean": g(ratios),
        "median": statistics.median(ratios) if ratios else None,
        "minimum": min(ratios) if ratios else None,
        "maximum": max(ratios) if ratios else None,
        "per_family": {k: g(v) for k, v in families.items()},
        "family_balanced_geomean": g([g(v) for v in families.values()])
        if set(families) == {c["family"] for c in plan["cases"]}
        else None,
        "per_field": {k: g(v) for k, v in fields.items()},
        "solved_cases": {arm: len(v) for arm, v in solved.items()},
        "one_block_cases": one_block,
        "unsolved_cases": {arm: sorted({c["name"] for c in plan["cases"]} - set(v))
                           for arm, v in solved.items()},
        "in_process": {
            "ratio_direction": "Hex candidateNanos / comparator in-process call after warm-up",
            "per_family": {k: g(v) for k, v in inner.items()},
            "family_balanced_geomean": g([g(v) for v in inner.values()]),
        } if inner else None,
        "cpu_time": {
            "ratio_direction": f"Hex/{comparator} process user+system CPU time",
            "per_family": {k: g(v) for k, v in cpu_families.items()},
            "family_balanced_geomean": g([g(v) for v in cpu_families.values()])
            if set(cpu_families) == {c["family"] for c in plan["cases"]} else None,
        } if comparator else None,
        "pairs": {
            name: {"per_family": {k: g(v) for k, v in wall.items()},
                   "cpu_time_per_family": {k: g(v) for k, v in cpu.items()}}
            for name, (wall, cpu) in combos.items()
        } if combos else None,
        "previous": {
            "ratio_direction": "Hex/previous Hex process (A/P)",
            "per_family": {k: g(v) for k, v in steps.items()},
            "cpu_time_per_family": {k: g(v) for k, v in cpu_steps.items()},
        } if args.previous else None,
        "peak_rss_kib": {
            arm: max(
                (
                    s["peak_rss_kib"]
                    for s in m["samples"]
                    if s["arm"] == arm and s["peak_rss_kib"] is not None
                ),
                default=None,
            )
            for arm in arms
        },
    }
    atomic_json(out / "analysis.json", summary)
    print(json.dumps(summary, indent=2))

    if (
        not m["source_unchanged"]
        or m["binary_sha256_after"] != m["binary_sha256"]
        or summary["failed_processes"]
        or summary["complete_bases_equal"] != summary["paired_inputs"]
    ):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
