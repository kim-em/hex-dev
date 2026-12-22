#!/usr/bin/env python3
"""Animated cactus plot of HexGroebner F4 against its comparators.

The figure is the F4 progress view of `GOAL.md` ("Progress reporting"). It
plots, for every solver, the number of fixed-corpus inputs solved (x) against
the per-input whole-process time (y, log scale): the k-th point of a curve is
the solver's k-th fastest solved input. Default msolve (signature-based F4)
is the bold target. Plain-F4 msolve, Groebner.jl, Giac, Singular and mathicgb are
static. Hex's curve animates through `main`'s history, one frame per merged
performance PR. Each frame is labelled with its commit, PR number and the
family-balanced Hex/default-msolve ratio. The animation is one
self-contained SVG animated with SMIL (no JavaScript), built the same way as
`kim-em/lean-zip-benchmark`'s `pareto_history.py`.

Outputs, all regenerated from the committed records:

    reports/bench-results/hexgroebner-cactus-history.svg  animated history
    reports/bench-results/hexgroebner-cactus.svg          latest frame, static
    reports/bench-results/hexgroebner-cactus.md           per-family ratio tables

Records. `reports/bench-results/hexgroebner-cactus.json` lists the
comparator-sweep capsules (`groebner_comparator_capsule.py` output, named under
`reports/bench-results/raw/` and listed in its `MANIFEST.tsv`; see
`fetch_raw.py`) that the figure is drawn from, with each capsule's SHA-256.
A frame measures Hex at one `main` commit against default msolve under the
corpus protocol (single thread, 300 s, every completed run retained); its headline ratio uses only its own campaign's matched pairs.

Process limits. Frames recorded before the limits revision stop every
process after 300 s of wall clock or 256 MiB of output per file. Frames
measured since stop it after 300 s of user+system CPU (RLIMIT_CPU), with a
1200 s wall-clock backstop, or 2 GiB of output per file, for every arm, and
record these limits in `frame.json`. A frame measured under the old limits
can carry a revision: its limit-stopped inputs re-measured under the new
limits, every arm in that input's own schedule, by

    python3 scripts/bench/groebner_cactus.py revise-frame REV

The revision is its own capsule (`<frame capsule>-limits.tar.xz`, entered as
the frame's `revision`); the frame's capsule and every run in it stay.

Frame methods. Method 1 (every capsule without a `frame.json`) is one
`groebner_comparator_sweep.sh` campaign per corpus family, each on one leased
CPU, Hex and msolve adjacent per input in two blocks, AB then BA. Method 2
(the current method; `frame.json` records it) is one campaign per input, each
on its own leased CPU, 14 at a time, longest expected first. Each input runs
three arms adjacently, Hex (A), msolve (B) and the previous frame's Hex (P),
in all six orders, trial-major, after reading every arm's executable and
shared libraries once (untimed), so a cold page cache cannot fall on one arm.
Inputs the previous frame's Hex did not solve run A and B in the two orders
AB and BA only. Every process records user and system CPU time beside wall
time. Two blocks proved too few: one stalled process (a cold msolve start)
moves a short-input family by 15-25%
(`reports/bench-results/raw/f4-cactus-remeasure-6a4cb997b-4f5934611.tar.xz`
holds the three-arm remeasure of frames 17 and 18 that showed it). Method 2
frames also report Hex/previous (A/P), the chained ratio (the previous
frame's Hex/msolve times A/P, per family) and the CPU-time Hex/msolve ratio
as cross-checks of the headline.

Corpora. A frame measures the primary split of one fixed corpus: v2 (90
inputs, every frame before the v3 baseline) or v3 (`groebner_corpus_v3.py`:
every v2 input plus 30 larger ones; the default of `add-frame --corpus`, which records
`corpus` in `frame.json`). The corpus is the suite its campaigns carry.
Headlines on different corpora are not comparable, so the chained ratio
stops at a corpus change, the history marks it, and the figures draw every
frame on its 90 v2 inputs (where the static curves were measured). Each frame
also reports a second headline, the family-balanced ratio over only the inputs
on which default msolve took at least `SLOW` seconds.

Hosts. A frame's `frame.json` may record `host`, a description of the
measuring machine (never its name), set by `add-frame --host`; frames
without one ran on shared development hosts.

The static curves are the comparator arms of their own (method-1)
campaigns; the target curve is the default-msolve arm of the latest frame.
Magma and Maple (FGb), which are not installed here, are drawn dashed. They
were measured on a collaborator's machine, which has Magma and Maple licences,
and extrapolated to comparable numbers here by a host model fitted on the
solvers both hosts ran. Every frame reports its Hex/Magma and Hex/Maple
estimates. The record is the `translated` entry of the index, and the
derivation is `groebner_translated.py`.
Every figure carries, visibly and in its `<metadata>` element, the capsules,
the Hex source fingerprints (`groebner_measure.FAMILY`) and the frame
methods it was rendered from (SPEC/benchmarking.md §Figure freshness).
Rendering verifies each capsule's SHA-256, the corpus suite hash, the
complete schedule of every case, the solver identity and executables (for
method 2, that P is the previous frame's recorded Hex, or a commit between it and the frame), the basis equality of
every jointly completed pair, and cross-checks every recomputed ratio and
solved count against the campaign's own `analysis.json`. It refuses to write
output containing this host's name, home path or login name.

Adding a frame after a merged performance PR (run from an up-to-date checkout
of `main`, on the measurement host, with the comparators of
`groebner_comparators_install.sh` installed):

    git fetch origin && python3 scripts/bench/groebner_cactus.py add-frame

This measures `origin/main` (or `--commit REV`, which must be on its
first-parent history) by method 2 against the latest frame before it, or
with `--parent` against REV's first parent, so that Hex/previous isolates
the PR merged at REV (how the per-PR backfill of frames that covered several
PRs was taken; the chained ratio then continues only when that parent's Hex
is the latest earlier frame's executable). Frames are ordered by first-parent
position whenever they were added. It
creates worktrees under `~/hex-cactus-work/` (never /tmp), freezes Hex at REV
and at the previous frame's commit with `groebner_freeze.py` (or reuses
`--previous-freeze DIR`, by default the previous frame's freeze kept under
`$HEX_CACTUS_FREEZES` (`/var/tmp/cactus-freezes`, the last two frames); for the previous frame's commit the build must be
its recorded executable, unless `--rebuilt-previous` records that the
previous frame's commit was rebuilt on a new host because its executable is
gone; that frame's Hex/previous still pairs adjacent arms, but its chained
ratio is "—" and the chain restarts from it), runs the input campaigns (`--jobs`, default 14),
packs the capsule, appends the frame (its PR is the one that last changed
Hex's measured sources at or before REV, read from that commit's subject;
else `--pr N` is required), re-renders the figures and removes the
worktrees. `--supersede` replaces a frame already recorded at REV (its
local capsule is deleted; say why with `--note`). If anything fails, the work
directory and every completed sample are kept and the record index is left
untouched. Upload the new capsule with `scripts/bench/upload_raw.py`, then
commit `raw/MANIFEST.tsv`, `hexgroebner-cactus.json` and the regenerated
outputs (a superseded capsule stays in the manifest). When a comparator
version changes, rerun its static curve by method 1 (it is paired with the
Hex of `--commit`):

    python3 scripts/bench/groebner_cactus.py add-comparator giac

Cost: method 2 spends about 16,000 process-seconds per frame (about 9,000 of
them on the inputs Hex does not solve), about 30 minutes of wall clock on a
lightly loaded host, bounded below by the longest single input's six
repetitions; method 1 spent about 10,500 over about 70 minutes, bounded by
one family's serial chain.

Excluding a frame from the animation. A frame entry may carry
`"excluded": "<reason>"`: its capsule stays listed and validated, its row
stays in the history table (marked, with the reason under Notes), but the
animated history skips it. Exclude a frame whose balanced ratio is within
measurement noise of the previous animated frame at an unchanged solved
count, or whose regression has been explained and fixed; the latest frame is
never excluded, since it supplies the target curve and the static figure.

Other commands: `render` regenerates the outputs and `render --check` fails if
a committed output is stale. `register SWEEP FREEZE --commit REV` packs an
already-measured sweep directory (one `<family>/<campaign>/` per family) as a
frame, or with `--comparator NAME` as a static curve; `--replace OLD=NEW`
redacts identifying strings of another measuring host. When REV is not the
checkout's HEAD, measurement replaces REV's harness (`scripts/bench`,
`scripts/oracle`, the initialization checker) with the checkout's, so old
commits are measured by the current harness; the replaced harness is part of
the frozen source fingerprint and the harness commit is recorded.
"""
from __future__ import annotations

import argparse
import fcntl
import getpass
import hashlib
import io
import json
import math
import os
import re
import shlex
import shutil
import signal
import statistics
import subprocess
import sys
import tarfile
import tempfile
from concurrent.futures import ThreadPoolExecutor
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from scripts.bench import fetch_raw, groebner_comparator_capsule as packer  # noqa: E402

RESULTS = ROOT / "reports/bench-results"
RECORDS = RESULTS / "hexgroebner-cactus.json"
OUTPUTS = {"history": "hexgroebner-cactus-history.svg", "latest": "hexgroebner-cactus.svg",
           "table": "hexgroebner-cactus.md"}
CORPUS = RESULTS / "raw/f4-fixed-corpus-v2.tar.xz"
SUITE_SHA256 = "6c31fbb932b207c8ed965d12ab7c8b352adda94ccda40d7601f7c9870f689463"
# Corpus v3 (`groebner_corpus_v3.py`): every v2 input unchanged plus larger
# instances of the families v2 only sampled below one second.
CORPUS_V3 = RESULTS / "raw/f4-fixed-corpus-v3.tar.xz"
SUITE_V3_SHA256 = "311780ddf0bd264612465a1d1ea8169181a29ae11c2898075dcdfc6278e8f3df"
CASES_V3 = 120
# A frame's corpus is the suite its campaigns carry; the default for add-frame.
DEFAULT_CORPUS = "v3"
# The second headline keeps the inputs on which default msolve takes at least
# this long (the median of its own repetitions in the frame).
SLOW = 1.0
WORK = Path.home() / "hex-cactus-work"
# Each frame's Hex freeze, kept for the next frame's previous arm: a rebuild of
# the same commit need not reproduce the recorded executable.
FREEZES = Path(os.environ.get("HEX_CACTUS_FREEZES", "/var/tmp/cactus-freezes"))
KEEP_FREEZES = 2
HARNESS = ["scripts/bench", "scripts/oracle", "scripts/ci/check_groebner_initialization.py"]

FAMILIES = ["cyclic", "kat", "eco", "noon", "reimer", "minrank", "sparse-structured",
            "dense-quadratic", "triangular", "positive-dimensional"]
CASES = 90
PER_FAMILY = 9
TIMEOUT = 300
# Process limits. Captures before the limits revision stop a process after
# TIMEOUT seconds of wall clock or 256 MiB of output per file; captures under
# it after TIMEOUT seconds of user+system CPU (RLIMIT_CPU), with a wall-clock
# backstop, or 2 GiB of output per file. Every arm gets the same limits.
LEGACY_LIMITS = dict(cpu_seconds=None, wall_seconds=TIMEOUT, output_bytes=256 * 2**20)
LIMITS = dict(cpu_seconds=TIMEOUT, wall_seconds=1200, output_bytes=2 * 2**30)
LIMITS_NOTE = ("limits revision: a process stops after 300 s of user+system CPU (RLIMIT_CPU, "
               "with a 1200 s wall-clock backstop) or 2 GiB of output per file, without a core "
               "dump, instead of 300 s of wall clock or 256 MiB")

# Frame measurement methods; a capsule with a `frame.json` names its method,
# a capsule without one is method 1.
METHOD = 2
ORDERS = ["ABP", "BPA", "PAB", "PBA", "APB", "BAP"]  # A Hex, B msolve, P previous frame's Hex
COVERAGE_ORDERS = ["AB", "BA"]
JOBS = 14
METHODS = {
    1: "one campaign per family on one leased CPU; Hex and msolve adjacent per input in two "
       "blocks, AB then BA",
    2: "one campaign per input on its own leased CPU (14 at a time); Hex, the previous frame's "
       "Hex and msolve adjacent in all six orders, trial-major; executables and their shared "
       "libraries read before the schedule, untimed; inputs the previous frame's Hex did not "
       "solve run Hex and msolve in two orders only",
}
# Frames whose `frame.json` records no `host` (a description, never a host name).
UNRECORDED_HOST = "not recorded; shared development hosts under varying load"
BRIEF = {1: "Hex and msolve in two blocks, AB then BA",
         2: "Hex, previous Hex and msolve in six orders, executables warmed"}

# Fixed categorical order (the reference palette's first six slots, validated
# for adjacent-pair colour-vision separation); colour follows the solver, never
# its rank. Every curve is also named in the legend.
SOLVERS = {
    "hex": ("Hex (HexGroebner)", "#257de0"),
    "msolve": ("msolve default", "#f47230"),
    "msolve-f4": ("msolve plain F4", "#00b894"),
    "groebnerjl": ("Groebner.jl", "#f2a600"),
    "giac": ("Giac", "#ee7fac"),
    "singular": ("Singular", "#008a17"),
    "magma": ("Magma", "#6a4ce2"),
    "maple-fgb": ("Maple FGb", "#ec4647"),
    # The palette has eight slots; the ninth curve is a neutral grey, named in the legend.
    "mathicgb": ("mathicgb", "#6b6b6b"),
}
TRANSLATED = ["magma", "maple-fgb"]  # drawn dashed: measured elsewhere, extrapolated (groebner_translated.py)
STATIC = ["msolve-f4", "groebnerjl", "giac", "singular", "mathicgb"]
# campaign identity: harness comparator name and msolve signature policy
IDENTITY = {"msolve": ("msolve", None), "msolve-f4": ("msolve", 0), "groebnerjl": ("groebnerjl", None),
            "giac": ("giac", None), "singular": ("singular", None), "mathicgb": ("mathicgb", None)}

# animation timeline (seconds): each frame holds, then tweens to the next
HOLD = 0.45
TWEEN = 0.25
HOLD_FIRST = 1.0
HOLD_LAST = 3.0

SVG_W = 940
ML, MR, MT, PH = 72, 196, 70, 492


# --------------------------------------------------------------------------
# records

def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def geomean(values):
    values = list(values)
    return math.exp(sum(math.log(v) for v in values) / len(values))


def identifying_strings() -> list[str]:
    """Strings that identify the machine running this: its home directory, and on the
    measuring host also its login and node name. On GitHub Actions the login and node
    name are generic ("runner"), and an ordinary word in a frame note must not match
    them, so only the home directory is checked there."""
    home = Path.home()
    names = [str(home), str(home.resolve())]
    if os.environ.get("GITHUB_ACTIONS") != "true":
        names += [getpass.getuser(), os.uname().nodename]
    return sorted({s for s in names if s and len(s) > 2})


def leaks(text: str) -> list[str]:
    return [s for s in identifying_strings() if s in text]


class Capsule:
    """Read-only view of a committed comparator-sweep capsule."""

    def __init__(self, path: Path, digest: str | None = None):
        data = fetch_raw.resolve(path).read_bytes()
        if digest is not None and sha256(data) != digest:
            raise ValueError(f"{path.name}: capsule SHA-256 differs from the record")
        self.path, self.digest = path, sha256(data)
        self.files = {}
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as tar:
            for member in tar.getmembers():
                if member.isfile() and member.name.endswith((".json", ".manifest")):
                    self.files[member.name] = tar.extractfile(member).read()
        tops = {name.split("/", 1)[0] for name in self.files}
        if len(tops) != 1:
            raise ValueError(f"{path.name}: capsule must have one top directory")
        self.top = tops.pop()

    def json(self, relative: str):
        return json.loads(self.files[f"{self.top}/{relative}"])

    def has(self, relative: str) -> bool:
        return f"{self.top}/{relative}" in self.files


def capped(sample: dict) -> bool:
    """A process stopped by the per-file output limit while writing a computed basis.

    The harness labels it `output_limit`; captures older than that label record
    `failed` with GNU time's 128 + SIGXFSZ exit status."""
    return sample["status"] == "output_limit" or (
        sample["status"] == "failed" and sample.get("returncode") in (128 + signal.SIGXFSZ, -signal.SIGXFSZ))


def note_capped(entry: dict, sample: dict, reps: int):
    if capped(sample):
        entry.setdefault("capped", {}).setdefault(sample["arm"], [None] * reps)[sample["block"]] = (
            sample["wall_nanos"] / 1e9)
        if entry.get("cpu") is not None:
            entry.setdefault("capped_cpu", {}).setdefault(sample["arm"], [None] * reps)[sample["block"]] = (
                (sample["user_nanos"] + sample["system_nanos"]) / 1e9)


def relax(cases: dict) -> dict:
    """The cases with every output-limited run counted as completed at its elapsed
    time (a lower bound). Solved still means completed in every repetition, and
    ratios still pair repetitions in which both arms completed. The strict view
    is what each campaign's own analysis.json and basis checks cover."""
    out = {}
    for case, e in cases.items():
        stopped = e.get("capped") or {}
        if not stopped:
            out[case] = e
            continue
        e = dict(e)
        for arm, times in stopped.items():
            e[arm] = [t if t is not None else c for t, c in zip(e[arm], times)]
        if e.get("cpu") is not None:
            e["cpu"] = dict(e["cpu"])
            for arm, times in (e.get("capped_cpu") or {}).items():
                e["cpu"][arm] = [t if t is not None else c for t, c in zip(e["cpu"][arm], times)]
        out[case] = e
    return out


def cpu_view(cases: dict) -> dict | None:
    """The cases with every arm's times replaced by its user+system CPU times,
    or None when the frame did not record CPU time (method 1)."""
    if any(e.get("cpu") is None for e in cases.values()):
        return None
    return {case: dict(e, **{arm: e["cpu"][arm] if e[arm] is not None else None for arm in "ABP"})
            for case, e in cases.items()}


def capped_runs(cases: dict) -> list[tuple]:
    """(arm, case, repetitions stopped, repetitions, seconds of each stopped one) of every output-limited run."""
    return sorted((arm, case, sum(t is not None for t in times), len(times), tuple(t for t in times if t is not None))
                  for case, e in cases.items() for arm, times in (e.get("capped") or {}).items())


def corpora() -> dict:
    """Known corpora: archive, top directory, suite SHA-256 and primary size."""
    return {"v2": dict(archive=CORPUS, directory="f4-fixed-corpus-v2", suite_sha256=SUITE_SHA256, cases=CASES),
            "v3": dict(archive=CORPUS_V3, directory="f4-fixed-corpus-v3", suite_sha256=SUITE_V3_SHA256,
                       cases=CASES_V3)}


def corpus_of(suite_sha256: str) -> str | None:
    return next((k for k, v in corpora().items() if v["suite_sha256"] == suite_sha256), None)


def meta_limits(meta: dict) -> dict:
    """The process limits a campaign ran under (legacy captures record no CPU
    limit and may omit the output cap, which was then the protocol's 256 MiB)."""
    return dict(cpu_seconds=meta.get("cpu_seconds"), wall_seconds=meta.get("timeout_seconds"),
                output_bytes=meta.get("output_bytes_per_file", LEGACY_LIMITS["output_bytes"]))


def check_meta(meta: dict, where: str, label: str, solver: str):
    """A completed, unchanged single-thread fixed-corpus campaign of the frozen executables."""
    expected = IDENTITY[solver]
    if meta.get("campaign_status") != "completed" or not meta.get("source_unchanged"):
        raise ValueError(f"{where}: {label} is not a completed, unchanged campaign")
    if (corpus_of(meta["suite_sha256"]) is None or meta["threads"] != 1
            or meta_limits(meta) not in (LEGACY_LIMITS, LIMITS)
            or meta.get("corpus_split", "primary") != "primary"):
        raise ValueError(f"{where}: {label} is not the single-thread fixed-corpus protocol")
    identity = (meta["comparator"], (meta.get("comparator_options") or {}).get("msolve_signature_f4"))
    if identity != expected:
        raise ValueError(f"{where}: {label} measured {identity}, not {solver}")
    if (meta.get("sampled") or meta["binary_sha256"] != meta.get("binary_sha256_after")
            or meta["binary_sha256"]["A"] != meta["manifest_binary_sha256"]["compute"]
            or (expected[0] == "msolve" and meta.get("msolve_mode") != 2)):
        raise ValueError(f"{where}: {label} does not time the frozen deterministic executables")


def campaign(capsule: Capsule, name: str, solver: str) -> dict:
    """Per-case observations of one campaign: method 2 if the capsule has a
    `frame.json`, else method 1 (one campaign per family, two blocks).

    `solver` is the expected arm-B solver (an IDENTITY key). Returns
    {cases: {case: {family, A: [seconds or None per repetition], B: [...],
    P: [...] or None, cpu: {arm: [...]} or None}}, ...}. A process that did not
    finish with status `ok` is unsolved (timeouts, failures and output-limit
    stops alike) and gets no time."""
    if capsule.has("frame.json"):
        return frame_campaign(capsule, name, solver, capsule.json("frame.json"))
    where = capsule.path.name
    cases, metas, analyses = {}, {}, {}
    for family in FAMILIES:
        relative = f"{family}/{name}/metadata.json"
        if not capsule.has(relative):
            raise ValueError(f"{where}: missing campaign {relative}")
        meta = capsule.json(relative)
        check_meta(meta, where, f"{family}/{name}", solver)
        if meta["suite_sha256"] != SUITE_SHA256:
            raise ValueError(f"{where}: a method-1 campaign {family}/{name} is not on corpus v2")
        suite = f"{family}/{name}/inputs/suite.json"
        if not capsule.has(suite) or sha256(capsule.files[f"{capsule.top}/{suite}"]) != SUITE_SHA256:
            raise ValueError(f"{where}: {family}/{name} does not carry the pinned corpus suite")
        planned = {c["name"]: c for c in capsule.json(suite)["cases"]
                   if c["split"] == "primary" and c["family"] == family}
        metas[family] = meta
        analyses[family] = capsule.json(f"{family}/{name}/analysis.json")
        for sample in meta["samples"]:
            case = planned.get(sample["case"])
            if case is None or sample["family"] != family or sample["p"] != case["p"]:
                raise ValueError(f"{where}: {sample['case']} is not a {family} input of the corpus")
            entry = cases.setdefault(sample["case"], dict(family=family, A=[None, None], B=[None, None], P=None,
                                                         cpu=None, equal=[False, False], slots=set()))
            slot = (sample["arm"], sample["block"])
            if slot in entry["slots"]:
                raise ValueError(f"{where}: duplicate sample {sample['case']} {slot}")
            entry["slots"].add(slot)
            entry[sample["arm"]][sample["block"]] = sample["wall_nanos"] / 1e9 if sample["status"] == "ok" else None
            note_capped(entry, sample, 2)
            if sample["arm"] == "B":
                entry["equal"][sample["block"]] = bool(sample.get("complete_basis_equal"))
        if {c for c, e in cases.items() if e["family"] == family} != set(planned):
            raise ValueError(f"{where}: {family}/{name} does not cover the family's {len(planned)} inputs")
    counts = {family: sum(e["family"] == family for e in cases.values()) for family in FAMILIES}
    if len(cases) != CASES or set(counts.values()) != {PER_FAMILY}:
        raise ValueError(f"{where}: {name} covers {len(cases)} of {CASES} cases")
    for case, entry in cases.items():
        if len(entry.pop("slots")) != 4:
            raise ValueError(f"{where}: {case} lacks a schedule slot")
        for block in (0, 1):
            if entry["A"][block] is not None and entry["B"][block] is not None and not entry["equal"][block]:
                raise ValueError(f"{where}: {case} block {block} bases differ")
        del entry["equal"]
    return dict(identity(capsule, metas), cases=cases, analyses=analyses, method=1, corpus="v2",
                base=set(cases))


def identity(capsule: Capsule, metas: dict) -> dict:
    """The one Hex and one comparator executable every campaign of a capsule measured."""
    hexes = {(m["source_fingerprint"], m["manifest_binary_sha256"]["compute"], m["binary_sha256"]["A"])
             for m in metas.values()}
    builds = {build_id(m) for m in metas.values()}
    if len(hexes) != 1 or len(builds) != 1:
        raise ValueError(f"{capsule.path.name}: campaigns measured different executables")
    fingerprint, compute, _ = hexes.pop()
    return dict(metas=metas, fingerprint=fingerprint, compute_sha256=compute, build=builds.pop())


def frame_campaign(capsule: Capsule, name: str, solver: str, frame: dict) -> dict:
    """Method 2: one campaign per input under `<family>/<case>/<name>/`.

    An input runs arms A (Hex), B (msolve) and P (the previous frame's Hex) in
    the six orders of `ORDERS`, or, if the previous frame's Hex did not solve
    it (`frame["coverage"]`), arms A and B in `COVERAGE_ORDERS`. Every
    jointly completed pair must return the same complete basis."""
    where = capsule.path.name
    if frame.get("method") != 2 or solver != "msolve" or name != "msolve":
        raise ValueError(f"{where}: frame.json is not a method-2 default-msolve frame")
    if frame.get("orders") != ORDERS or frame.get("coverage_orders") != COVERAGE_ORDERS:
        raise ValueError(f"{where}: frame.json does not use the method-2 schedule")
    previous = frame.get("previous_compute_sha256")
    coverage = set(frame.get("coverage", []))
    limits = frame.get("limits", LEGACY_LIMITS)
    revision = frame.get("revision")
    if limits not in (LEGACY_LIMITS, LIMITS) or (revision and limits != LIMITS):
        raise ValueError(f"{where}: frame.json records unknown process limits")
    suites = [key for key in capsule.files if key.endswith(f"/{name}/inputs/suite.json")]
    digests = {sha256(capsule.files[key]) for key in suites}
    corpus = corpus_of(digests.pop()) if len(digests) == 1 else None
    if corpus is None or frame.get("corpus", "v2") != corpus:
        raise ValueError(f"{where}: its campaigns do not carry the pinned suite of its corpus")
    plan = json.loads(capsule.files[suites[0]])
    size = corpora()[corpus]["cases"]
    planned = [c for c in plan["cases"] if c["split"] == "primary"]
    if len(planned) != size or not coverage <= {c["name"] for c in planned}:
        raise ValueError(f"{where}: frame.json does not describe the {size}-input corpus {corpus}")
    # The v2 inputs of a later corpus: every primary input it did not add.
    added = set((plan.get("protocol") or {}).get("added", []))
    base = {c["name"] for c in planned} - added
    if len(base) != CASES:
        raise ValueError(f"{where}: corpus {corpus} does not contain the {CASES} v2 inputs")
    if revision:
        # A revision re-measures some inputs of a frame: each in its frame's schedule.
        if not revision.get("cases") or not set(revision["cases"]) <= {c["name"] for c in planned}:
            raise ValueError(f"{where}: frame.json lists no revised inputs of the corpus")
        planned = [c for c in planned if c["name"] in revision["cases"]]
    cases, metas = {}, {}
    for case in planned:
        unit = f"{case['family']}/{case['name']}/{name}"
        if not capsule.has(f"{unit}/metadata.json"):
            raise ValueError(f"{where}: missing campaign {unit}")
        meta = capsule.json(f"{unit}/metadata.json")
        check_meta(meta, where, unit, solver)
        if corpus_of(meta["suite_sha256"]) != corpus:
            raise ValueError(f"{where}: {unit} did not measure corpus {corpus}")
        if meta_limits(meta) != limits:
            raise ValueError(f"{where}: {unit} did not run under the frame's process limits")
        full = case["name"] not in coverage
        arms, orders = ("ABP", ORDERS) if full else ("AB", COVERAGE_ORDERS)
        if (meta.get("selected_cases") != [case["name"]] or meta.get("arms") != arms
                or meta.get("orders") != orders or not meta.get("warmed")):
            raise ValueError(f"{where}: {unit} does not follow the method-2 schedule")
        if full and meta["binary_sha256"]["P"] != previous:
            raise ValueError(f"{where}: {unit} did not time the previous frame's Hex")
        reps = len(orders)
        entry = dict(family=case["family"], A=[None] * reps, B=[None] * reps, P=[None] * reps if full else None,
                     cpu={arm: [None] * reps for arm in arms})
        digests, slots = {}, set()
        for sample in meta["samples"]:
            slot = (sample["arm"], sample["block"])
            if (sample["case"] != case["name"] or sample["family"] != case["family"] or sample["p"] != case["p"]
                    or sample["arm"] not in arms or not 0 <= sample["block"] < reps or slot in slots):
                raise ValueError(f"{where}: unexpected sample {sample['case']} {slot} in {unit}")
            slots.add(slot)
            note_capped(entry, sample, reps)
            if sample["status"] == "ok":
                entry[sample["arm"]][sample["block"]] = sample["wall_nanos"] / 1e9
                entry["cpu"][sample["arm"]][sample["block"]] = (sample["user_nanos"] + sample["system_nanos"]) / 1e9
                digests[slot] = sample.get("canonical_basis_sha256")
        if len(slots) != reps * len(arms):
            raise ValueError(f"{where}: {case['name']} lacks a schedule slot")
        for block in range(reps):
            for other in arms[1:]:
                a, b = digests.get(("A", block), False), digests.get((other, block), False)
                if a is not False and b is not False and (a is None or a != b):
                    raise ValueError(f"{where}: {case['name']} repetition {block} bases of A and {other} differ")
        analysis = capsule.json(f"{unit}/analysis.json")
        values = [entry["A"][k] / entry["B"][k] for k in range(reps)
                  if entry["A"][k] is not None and entry["B"][k] is not None]
        theirs = analysis["per_family"].get(case["family"])
        if (theirs is None) != (not values) or (values and not math.isclose(geomean(values), theirs, rel_tol=1e-9)):
            raise ValueError(f"{where}: recomputed {case['name']} ratio differs from its analysis")
        if analysis.get("solved_cases") != {arm: int(solved(entry, arm)) for arm in arms}:
            raise ValueError(f"{where}: recomputed {case['name']} solved counts differ from its analysis")
        cases[case["name"]] = entry
        metas[unit] = meta
    return dict(identity(capsule, metas), cases=cases, analyses={}, method=2,
                previous=frame.get("previous_commit"), previous_compute_sha256=previous,
                previous_rebuilt=bool(frame.get("previous_rebuilt")),
                limits=limits, coverage=coverage, host=frame.get("host"), corpus=corpus, base=base)


def revise(data: dict, revision: dict, where: str) -> dict:
    """A frame's observations with its revised inputs replaced by the revision's.

    The revision must time the frame's own executables (Hex, previous Hex and
    msolve, by binary hash) with each input in the schedule the frame gave it.
    Its source fingerprint differs from the frame's, because it covers the
    revised harness. The original observations stay in the frame's capsule."""
    if (revision["compute_sha256"], revision["build"], revision.get("previous_compute_sha256")) != (
            data["compute_sha256"], data["build"], data.get("previous_compute_sha256")):
        raise ValueError(f"{where}: the revision does not time the frame's executables")
    if revision["corpus"] != data["corpus"]:
        raise ValueError(f"{where}: the revision measures another corpus than its frame")
    if data["method"] != 2 or revision["coverage"] != data["coverage"] & set(revision["cases"]):
        raise ValueError(f"{where}: a revision re-measures inputs of a method-2 frame in their schedule")
    for case, entry in revision["cases"].items():
        if (entry["P"] is None) != (data["cases"][case]["P"] is None):
            raise ValueError(f"{where}: the revision changes {case}'s schedule")
    return dict(data, cases={**data["cases"], **revision["cases"]}, revised=sorted(revision["cases"]))


def build_id(meta: dict) -> str:
    """Identity of the comparator executable: binary plus loaded engine libraries."""
    provenance = meta.get("comparator_provenance") or {}
    libraries = provenance.get("shared_libraries") or {}
    value = dict(binary=meta["binary_sha256"]["B"], engine=meta.get("msolve_engine_sha256"),
                 libraries=sorted(libraries.values()), **{k: provenance.get(k) for k in
                                                          ["manifest_sha256", "sysimage_sha256", "driver_sha256"]})
    return sha256(json.dumps(value, sort_keys=True).encode())[:12]


def solved(entry: dict, arm: str) -> bool:
    """Completed in every repetition (both blocks under method 1)."""
    return all(t is not None for t in entry[arm])


def solved_times(cases: dict, arm: str) -> list[float]:
    """Median time over the repetitions of every solved input, fastest first."""
    return sorted(statistics.median(e[arm]) for e in cases.values() if solved(e, arm))


def ratios(cases: dict) -> dict:
    """Family-balanced Hex/comparator geometric mean over jointly solved pairs."""
    per_family = {}
    for family in FAMILIES:
        members = {case: e for case, e in cases.items() if e["family"] == family}
        values = [e["A"][block] / e["B"][block] for e in members.values() for block in range(len(e["A"]))
                  if e["A"][block] is not None and e["B"][block] is not None]
        per_family[family] = dict(
            ratio=geomean(values) if values else None, pairs=len(values),
            solved=[sum(solved(e, arm) for e in members.values()) for arm in "AB"],
            lost=sorted(case for case, e in members.items() if solved(e, "B") and not solved(e, "A")))
    present = [v["ratio"] for v in per_family.values() if v["ratio"] is not None]
    return dict(per_family=per_family,
                balanced=geomean(present) if len(present) == len(FAMILIES) else None)


def slow_ratios(cases: dict) -> dict:
    """The second headline: `ratios` over the inputs on which default msolve
    solved and took at least SLOW seconds (its median over its repetitions),
    balanced over the families that have such an input."""
    slow = {case: e for case, e in cases.items() if solved(e, "B") and statistics.median(e["B"]) >= SLOW}
    result = ratios(slow)
    present = {fam: v for fam, v in result["per_family"].items() if v["ratio"] is not None}
    result["inputs"] = {fam: sum(e["family"] == fam for e in slow.values()) for fam in FAMILIES}
    result["families"] = len(present)
    result["balanced"] = geomean([v["ratio"] for v in present.values()]) if present else None
    return result


def pair_ratios(cases: dict, num: str, den: str, cpu: bool = False) -> dict:
    """Family-balanced geometric mean of arm `num` over arm `den` on the
    repetitions where both completed: wall time, or user+system CPU time."""
    per_family = {}
    for family in FAMILIES:
        values = []
        for e in cases.values():
            source = e["cpu"] if cpu else e
            if e["family"] != family or not source or source.get(num) is None or source.get(den) is None:
                continue
            values += [a / b for a, b in zip(source[num], source[den]) if a and b]
        per_family[family] = geomean(values) if values else None
    present = [v for v in per_family.values() if v is not None]
    return dict(per_family=per_family, balanced=geomean(present) if len(present) == len(FAMILIES) else None)


def check_analysis(data: dict, result: dict, where: str):
    for family, analysis in data["analyses"].items():
        mine, theirs = result["per_family"][family]["ratio"], analysis["per_family"].get(family)
        if (mine is None) != (theirs is None) or (mine is not None and not math.isclose(mine, theirs, rel_tol=1e-9)):
            raise ValueError(f"{where}: recomputed {family} ratio {mine} differs from analysis {theirs}")
        counts = analysis.get("solved_cases")
        if counts is not None and [counts["A"], counts["B"]] != result["per_family"][family]["solved"]:
            raise ValueError(f"{where}: recomputed {family} solved counts differ from analysis")


def chain(prior: dict, step: dict) -> dict:
    """The previous frame's Hex/msolve times this frame's Hex/previous, per family."""
    per_family = {fam: prior["per_family"][fam]["ratio"] * step["per_family"][fam]
                  if prior["per_family"][fam]["ratio"] is not None and step["per_family"][fam] is not None else None
                  for fam in FAMILIES}
    present = [v for v in per_family.values() if v is not None]
    return dict(per_family=per_family, balanced=geomean(present) if len(present) == len(FAMILIES) else None)


def load(records_path: Path = RECORDS) -> dict:
    """Read the record index and every capsule it names into plot data."""
    records = json.loads(records_path.read_text())
    base = records_path.parent
    cache = {}

    def open_capsule(entry):
        key = entry["capsule"]
        if key not in cache:
            cache[key] = Capsule(base / key, entry["capsule_sha256"])
        elif cache[key].digest != entry["capsule_sha256"]:
            raise ValueError(f"{key}: capsule SHA-256 differs from the record")
        return cache[key]

    def series(entry, solver):
        data = campaign(open_capsule(entry), entry["campaign"], solver)
        check_analysis(data, ratios(data["cases"]), entry["capsule"])
        data["revised"] = []
        if entry.get("revision"):
            data = revise(data, campaign(open_capsule(entry["revision"]), entry["campaign"], solver),
                          entry["revision"]["capsule"])
        data["capped"] = capped_runs(data["cases"])
        data["strict"] = data["cases"]
        data["cases"] = relax(data["cases"])
        return data, ratios(data["cases"])

    frames = []
    for entry in records["frames"]:
        data, result = series(entry, "msolve")
        cases = data["cases"]
        # The figure draws every frame on the v2 inputs, which every corpus contains.
        common = {c: e for c, e in cases.items() if c in data["base"]}
        wall = dict(result=result, v2=result if len(common) == len(cases) else ratios(common),
                    slow=slow_ratios(cases), step=pair_ratios(cases, "A", "P") if data["method"] == 2 else None)
        timed = cpu_view(cases)
        if timed is not None:
            # The measure is process CPU time; wall clock is kept as a secondary view.
            cpu_common = {c: e for c, e in timed.items() if c in data["base"]}
            cpu_result = ratios(timed)
            primary = dict(result=cpu_result,
                           v2=cpu_result if len(cpu_common) == len(timed) else ratios(cpu_common),
                           slow=slow_ratios(timed), step=pair_ratios(timed, "A", "P") if data["method"] == 2 else None)
        else:
            primary = wall
        frames.append(dict(entry, hex=solved_times(common, "A"), msolve=solved_times(common, "B"),
                           corpus=data["corpus"], cases_total=len(cases),
                           solved=[sum(solved(e, arm) for e in cases.values()) for arm in "AB"],
                           **primary, wall=wall, clock="cpu" if timed is not None else "wall",
                           fingerprint=data["fingerprint"], compute_sha256=data["compute_sha256"],
                           msolve_build=data["build"], method=data["method"], previous=data.get("previous"),
                           previous_compute_sha256=data.get("previous_compute_sha256"),
                           previous_rebuilt=data.get("previous_rebuilt", False),
                           unsolved=sorted(c for c, e in cases.items() if not solved(e, "A")),
                           capped=data["capped"], revised=data["revised"],
                           host=data.get("host"),
                           limits=data.get("limits", LEGACY_LIMITS),
                           seconds={c: [statistics.median(e[arm]) if solved(e, arm) else None for arm in "AB"]
                                    for c, e in cases.items()}))
    if not frames:
        raise ValueError("no frames recorded")
    frames.sort(key=lambda f: f["order"])
    if len({f["order"] for f in frames}) != len(frames):
        raise ValueError("two frames share a first-parent position")
    for f in frames:
        f["chained"] = None
        f["wall"]["chained"] = None
        if f["method"] < 2:
            continue
        before = [g for g in frames if g["commit"] == f["previous"] and g["order"] < f["order"]]
        earlier = [g for g in frames if g["order"] < f["order"]]
        if before and f["previous_rebuilt"]:
            # A rebuild of the previous frame's commit on another host: its
            # executable differs from the recorded one, so the chain restarts.
            if before[0]["compute_sha256"] == f["previous_compute_sha256"]:
                raise ValueError(f"{f['commit'][:9]}: its previous arm is marked rebuilt but is the recorded executable")
            continue
        if before:
            if before[0]["compute_sha256"] != f["previous_compute_sha256"]:
                raise ValueError(f"{f['commit'][:9]}: its previous arm is not the Hex of an earlier frame")
        elif not (earlier and earlier[-1]["order"] < f.get("previous_order", -1) < f["order"]):
            raise ValueError(f"{f['commit'][:9]}: its previous arm is neither an earlier frame "
                             "nor a commit after the last one")
        else:
            # The previous arm is the commit before this frame's PR. The chain
            # continues through it only if it is the last frame's executable.
            before = [g for g in earlier[-1:] if g["compute_sha256"] == f["previous_compute_sha256"]]
            if not before:
                continue
        if before[0]["corpus"] != f["corpus"]:
            continue  # the chain does not cross a corpus change
        f["wall"]["chained"] = chain(before[0]["wall"]["result"], f["wall"]["step"])
        if before[0]["clock"] == f["clock"]:
            f["chained"] = chain(before[0]["result"], f["step"])
    for f in frames:
        if "excluded" in f and not (isinstance(f["excluded"], str) and f["excluded"].strip()):
            raise ValueError(f"{f['commit'][:9]}: an excluded frame needs a reason")
    if frames[-1].get("excluded"):
        raise ValueError("the latest frame cannot be excluded from the animation")
    statics = {}
    # A static comparator is drawn once `add-comparator` has recorded its curve.
    for key in [k for k in STATIC if k in records["comparators"]]:
        entry = records["comparators"][key]
        data, result = series(entry, key)
        statics[key] = dict(entry, times=solved_times(data["cases"], "B"), result=result,
                            fingerprint=data["fingerprint"], build=data["build"], cases=data["strict"],
                            capped=data["capped"])
    translated = None
    if records.get("translated"):
        from scripts.bench import groebner_translated
        translated = groebner_translated.load(records["translated"], open_capsule, statics)
        for f in frames:
            f["translated"] = groebner_translated.frame_ratios(f, translated)
    for s in statics.values():
        del s["cases"]
    return dict(frames=frames, statics=statics, translated=translated,
                capsules={k: c.digest for k, c in sorted(cache.items())})


# --------------------------------------------------------------------------
# rendering

def ticker(frame, index, count):
    def shown(ratio):
        return f"{ratio:.2f}×" if ratio is not None else "n/a"
    pr = f"#{frame['pr']}" if frame.get("pr") else "no PR"
    if frame["corpus"] == "v2":
        return (f"{frame['date']} · {frame['commit'][:9]} · {pr} · frame {index + 1}/{count} · "
                f"Hex/msolve {shown(frame['result']['balanced'])} · solved {len(frame['hex'])}/{CASES} · "
                f"method {frame['method']}")
    # A later corpus: the curve and the first ratio are its v2 inputs.
    return (f"{frame['date']} · {frame['commit'][:9]} · {pr} · frame {index + 1}/{count} · "
            f"Hex/msolve v2 inputs {shown(frame['v2']['balanced'])}, {frame['corpus']} "
            f"{shown(frame['result']['balanced'])}, msolve ≥{SLOW:g} s {shown(frame['slow']['balanced'])} · "
            f"solved {len(frame['hex'])}/{CASES}")


def method_note(frames: list[dict]) -> str:
    """Where the measurement method changes among `frames` (oldest first)."""
    changes = [f for i, f in enumerate(frames) if i == 0 or f["method"] != frames[i - 1]["method"]]
    if len(changes) == 1:
        return f"Measurement method {frames[0]['method']}: {BRIEF[frames[0]['method']]} per input."
    return "Measurement method " + "; ".join(
        f"{f['method']} ({BRIEF[f['method']]}) from {f['commit'][:9]}" for f in changes) + "."


def wrap(prefix: str, items: list[str], width: int = 160) -> list[str]:
    lines, line = [], prefix
    for item in items:
        if len(line) + len(item) + 1 > width and line.strip():
            lines.append(line.rstrip())
            line = "    "
        line += item + " "
    lines.append(line.rstrip())
    return lines


def provenance(data, frames) -> list[str]:
    fps = [f"{f['commit'][:9]}:{f['fingerprint']}" for f in frames]
    statics = [f"{k}:{v['fingerprint']}" for k, v in data["statics"].items()]
    return (wrap("Hex commit:source fingerprint, oldest first: ", fps)
            + wrap("static curves (paired Hex fingerprint): ", statics)
            + wrap("records: ", [Path(k).name for k in used(data, frames)]))


def used(data, frames) -> dict[str, str]:
    """Capsules (and digests) a figure showing `frames` is drawn from."""
    names = {f["capsule"] for f in frames} | {data["frames"][-1]["capsule"]}
    names |= {f["revision"]["capsule"] for f in [*frames, data["frames"][-1]] if f.get("revision")}
    names |= {s["capsule"] for s in data["statics"].values()}
    if data.get("translated"):
        t = data["translated"]
        names |= {t["capsule"]} | {a["capsule"] for a in t["anchors"].values() if "capsule" in a}
    return {k: v for k, v in data["capsules"].items() if k in names}


def metadata(data, frames) -> str:
    value = dict(
        frames=[dict(commit=f["commit"], pr=f.get("pr"), fingerprint=f["fingerprint"],
                     compute_sha256=f["compute_sha256"], capsule=f["capsule"], campaign=f["campaign"],
                     family_balanced=f["result"]["balanced"], clock=f["clock"], solved=len(f["hex"]),
                     method=f["method"],
                     **({"corpus": f["corpus"], "family_balanced_v2_inputs": f["v2"]["balanced"],
                         "family_balanced_msolve_slow": f["slow"]["balanced"],
                         "solved_corpus": f["solved"][0]} if f["corpus"] != "v2" else {}),
                     **({"previous": f["previous"]} if f["method"] >= 2 else {}))
                for f in frames],
        target=dict(solver="msolve", capsule=data["frames"][-1]["capsule"], campaign="msolve",
                    build=data["frames"][-1]["msolve_build"]),
        comparators={k: dict(capsule=v["capsule"], campaign=v["campaign"], build=v["build"],
                             paired_fingerprint=v["fingerprint"]) for k, v in data["statics"].items()},
        capsule_sha256=used(data, frames), suite_sha256=SUITE_SHA256)
    if data.get("translated"):
        t = data["translated"]
        value["magma_maple"] = dict(capsule=t["capsule"], model=t["model"], anchors=t["anchors"],
                                   systems={k: v["version"] for k, v in t["systems"].items()},
                                   measured_here=False, caption=t["caption"],
                                   frames={f["commit"]: {k: f["translated"][k]["balanced"] for k in t["systems"]}
                                           for f in frames})
    return escape(json.dumps(value, sort_keys=True))


def schedule(n: int):
    """Arrival time of each frame and the loop length."""
    arrivals, t = [], 0.0
    for i in range(n):
        arrivals.append(t)
        t += (HOLD_FIRST if i == 0 else HOLD) + TWEEN
    total = arrivals[-1] + HOLD_LAST if n > 1 else HOLD_LAST
    return arrivals, total


def held_keys(n: int):
    """keyTimes holding each frame's value, then tweening to the next."""
    arrivals, total = schedule(n)
    keys = []
    for i, a in enumerate(arrivals):
        keys.append(a)
        keys.append(arrivals[i + 1] - TWEEN if i + 1 < n else total)
    return [k / total for k in keys], total


def label_switch(n: int):
    """Times (fractions) at which frame i's labels appear: mid-tween into it."""
    arrivals, total = schedule(n)
    return [0.0] + [(a - TWEEN / 2) / total for a in arrivals[1:]], total


def timeline(i, n):
    """Discrete opacity showing frame i's labels from its switch until the next."""
    switches, _ = label_switch(n)
    s0 = switches[i]
    s1 = switches[i + 1] if i + 1 < n else None
    if i == 0:
        return "1;0", f"0;{s1:.5f}"
    if s1 is None:
        return "0;1", f"0;{s0:.5f}"
    return "0;1;0", f"0;{s0:.5f};{s1:.5f}"


def snaps(limit):
    """The 1-2-5 ticks of the decade containing `limit`."""
    decade = 10 ** math.floor(math.log10(limit))
    return [decade * m for m in (1, 2, 5)]


def build_svg(data, frames) -> str:
    """frames: the Hex frames to show; one frame renders a static figure."""
    N = len(frames)
    keytimes, T = held_keys(N)
    latest = data["frames"][-1]
    curves = {key: s["times"] for key, s in data["statics"].items()}
    curves["msolve"] = latest["msolve"]
    translated = data.get("translated")
    if translated:
        curves.update({key: translated["systems"][key]["times"] for key in TRANSLATED})
    every = [t for c in curves.values() for t in c] + [t for f in frames for t in f["hex"]]
    floor = min(every, default=0.01)
    lo = max(t for t in snaps(floor) if t <= floor)
    hi = 2 * TIMEOUT
    lines = provenance(data, frames)
    pw, ph = SVG_W - ML - MR, PH
    bottom = MT + ph
    H = bottom + 100 + (28 if translated else 0) + 11 * len(lines)

    def sx(k):
        return ML + k / CASES * pw

    def sy(t):
        return MT + ph - (math.log10(t) - math.log10(lo)) / (math.log10(hi) - math.log10(lo)) * ph

    def path(times, width=None):
        width = width or len(times)
        pts = [(sx(k + 1), sy(t)) for k, t in enumerate(times)] or [(sx(0), sy(hi))]
        pts += [pts[-1]] * (width - len(pts))  # fixed vertex count so `d` can tween
        return "M" + "L".join(f"{x:.1f},{y:.1f}" for x, y in pts)

    def anim(attr, values):
        seq = [v for v in values for _ in (0, 1)]
        return (f'<animate attributeName="{attr}" values="{";".join(seq)}" '
                f'keyTimes="{";".join(f"{k:.5f}" for k in keytimes)}" calcMode="linear" '
                f'dur="{T:.2f}s" repeatCount="indefinite"/>')

    def discrete(vals, keys):
        return (f'<animate attributeName="opacity" values="{vals}" keyTimes="{keys}" calcMode="discrete" '
                f'dur="{T:.2f}s" repeatCount="indefinite"/>')

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {SVG_W} {H}" '
           f'font-family="Helvetica, Arial, sans-serif">',
           f'<metadata>{metadata(data, frames)}</metadata>',
           f'<rect width="{SVG_W}" height="{H}" fill="#ffffff"/>']
    title = ("HexGroebner F4 history: fixed 90-system corpus, one thread" if N > 1
             else "HexGroebner F4: fixed 90-system corpus, one thread")
    out.append(f'<text x="{SVG_W/2:.0f}" y="26" text-anchor="middle" font-size="19" '
               f'font-weight="bold" fill="#191919">{escape(title)}</text>')
    mono = 'font-family="Menlo, Consolas, monospace"'
    grid, labels = ['<g stroke="#e3e3e3" stroke-width="0.9">'], [f'<g font-size="13" fill="#666666" {mono}>']
    decade = 10 ** math.floor(math.log10(lo))
    while decade <= hi * 1.0001:
        for m in (1, 2, 5):
            t = decade * m
            if t < lo * 0.9999 or t > hi * 1.0001:
                continue
            y = sy(t)
            dash = "" if m == 1 else ' stroke-dasharray="2 3"'
            grid.append(f'<line x1="{ML}" x2="{ML+pw}" y1="{y:.1f}" y2="{y:.1f}"{dash}/>')
            text = f"{t:g}" if t >= 1 else f"{t:.3g}"
            labels.append(f'<text x="{ML-8}" y="{y+4.5:.1f}" text-anchor="end">{text}</text>')
        decade *= 10
    for k in range(0, CASES + 1, 10):
        x = sx(k)
        grid.append(f'<line x1="{x:.1f}" x2="{x:.1f}" y1="{MT}" y2="{bottom}"/>')
        labels.append(f'<text x="{x:.1f}" y="{bottom+20}" text-anchor="middle">{k}</text>')
    out += grid + ["</g>"] + labels + ["</g>"]
    out.append(f'<rect x="{ML}" y="{MT}" width="{pw}" height="{ph}" fill="none" stroke="#bbbbbb"/>')
    out.append(f'<line x1="{ML}" x2="{ML+pw}" y1="{sy(TIMEOUT):.1f}" y2="{sy(TIMEOUT):.1f}" '
               f'stroke="#888888" stroke-width="1.2" stroke-dasharray="6 4"/>')
    out.append(f'<text x="{ML+pw/2:.0f}" y="{sy(TIMEOUT)-6:.1f}" text-anchor="middle" font-size="11.5" '
               f'fill="#666666">{TIMEOUT:g} s per-process limit</text>')
    out.append(f'<text x="{ML+pw/2:.0f}" y="{bottom+40}" text-anchor="middle" font-size="15" fill="#191919">'
               f'inputs solved (of {CASES}; every repetition within {TIMEOUT:g} s)</text>')
    out.append(f'<text transform="translate(20 {MT+ph/2:.0f}) rotate(-90)" text-anchor="middle" '
               f'font-size="15" fill="#191919">per-input wall time (s, log; median over repetitions)</text>')
    out.append(f'<text x="{ML+12}" y="{MT+60}" font-size="14" fill="#666666">'
               f'→ further right and lower is better</text>')

    def endpoint(times, colour, r=4):
        if not times:
            return ""
        return (f'<circle cx="{sx(len(times)):.1f}" cy="{sy(times[-1]):.1f}" r="{r}" fill="{colour}" '
                f'stroke="#ffffff" stroke-width="2"/>')

    for key in data["statics"]:
        if curves[key]:
            out.append(f'<path d="{path(curves[key])}" fill="none" stroke="{SOLVERS[key][1]}" '
                       f'stroke-width="2" stroke-linejoin="round" opacity="0.9"/>')
        out.append(endpoint(curves[key], SOLVERS[key][1]))
    for key in TRANSLATED if translated else []:
        out.append(f'<path d="{path(curves[key])}" fill="none" stroke="{SOLVERS[key][1]}" '
                   f'stroke-width="2" stroke-dasharray="7 4" stroke-linejoin="round" opacity="0.9"/>')
        out.append(endpoint(curves[key], SOLVERS[key][1]))
    out.append(f'<path d="{path(curves["msolve"])}" fill="none" '
               f'stroke="{SOLVERS["msolve"][1]}" stroke-width="4.5" stroke-linejoin="round"/>')
    out.append(endpoint(curves["msolve"], SOLVERS["msolve"][1]))

    hex_colour = SOLVERS["hex"][1]
    switches, _ = label_switch(N)
    # Static attributes show the latest frame, so a viewer without SMIL still
    # sees the current state; the animations override them while playing.
    if N > 1:
        # trail: each earlier frame stays as a faint ghost once the next one shows
        for i, f in enumerate(frames[:-1]):
            if f["hex"]:
                out.append(f'<path d="{path(f["hex"])}" fill="none" stroke="{hex_colour}" '
                           f'stroke-width="1.2" opacity="0.22">{discrete("0;0.22", f"0;{switches[i+1]:.5f}")}</path>')
        out.append(f'<path d="{path(frames[-1]["hex"], CASES)}" fill="none" stroke="{hex_colour}" '
                   f'stroke-width="3" stroke-linejoin="round">')
        out.append(anim("d", [path(f["hex"], CASES) for f in frames]))
        out.append("</path>")
        xs = [f"{sx(len(f['hex'])):.1f}" for f in frames]
        ys = [f"{sy(f['hex'][-1] if f['hex'] else hi):.1f}" for f in frames]
        out.append(f'<circle cx="{xs[-1]}" cy="{ys[-1]}" r="5" fill="{hex_colour}" stroke="#ffffff" stroke-width="2">')
        out.append(anim("cx", xs))
        out.append(anim("cy", ys))
        if any(not f["hex"] for f in frames):
            out.append(anim("opacity", ["1" if f["hex"] else "0" for f in frames]))
        out.append("</circle>")
    elif frames[0]["hex"]:
        out.append(f'<path d="{path(frames[0]["hex"])}" fill="none" stroke="{hex_colour}" '
                   f'stroke-width="3" stroke-linejoin="round"/>')
        out.append(endpoint(frames[0]["hex"], hex_colour, 5))

    # legend in the right margin, fixed order; each solver's solved count shown
    # (the Hex count follows the frame)
    lx, ly = ML + pw + 18, MT + 16
    out.append('<g font-size="13" fill="#191919">')
    statics = list(data["statics"])
    keys = ["hex", "msolve"] + statics + (TRANSLATED if translated else [])
    for j, key in enumerate(keys):
        label, colour = SOLVERS[key]
        y = ly + j * 40 + (8 * (j - len(statics) - 2) if j > len(statics) + 2 else 0)
        width = {"hex": 3, "msolve": 4.5}.get(key, 2)
        dash = ' stroke-dasharray="7 4"' if key in TRANSLATED else ""
        out.append(f'<line x1="{lx}" x2="{lx+22}" y1="{y-4}" y2="{y-4}" stroke="{colour}" '
                   f'stroke-width="{width}"{dash}/>')
        bold = ' font-weight="bold"' if key in ("hex", "msolve") else ""
        out.append(f'<text x="{lx+28}" y="{y}"{bold}>{escape(label)}</text>')
        if key != "hex":
            extra = "sig. F4 · " if key == "msolve" else ""
            out.append(f'<text x="{lx+28}" y="{y+16}" fill="#666666" font-size="12">'
                       f'{extra}solved {len(curves[key])}/{CASES}</text>')
        if key in TRANSLATED:
            name = SOLVERS[key][0].split(" ")[0]
            for i, f in enumerate(frames):
                ratio = f["translated"][key]["balanced"]
                text = f"Hex/{name} {ratio:.2f}×" if ratio is not None else f"Hex/{name} n/a"
                if N == 1:
                    out.append(f'<text x="{lx+28}" y="{y+31}" fill="#666666" font-size="12">{text}</text>')
                else:
                    out.append(f'<text x="{lx+28}" y="{y+31}" fill="#666666" font-size="12" '
                               f'opacity="{int(i == N - 1)}">{text}{discrete(*timeline(i, N))}</text>')
    out.append("</g>")
    for i, f in enumerate(frames):
        text = f"solved {len(f['hex'])}/{CASES}"
        if N == 1:
            out.append(f'<text x="{lx+28}" y="{ly+16}" fill="#666666" font-size="12">{text}</text>')
        else:
            out.append(f'<text x="{lx+28}" y="{ly+16}" fill="#666666" font-size="12" opacity="{int(i == N - 1)}">{text}'
                       f'{discrete(*timeline(i, N))}</text>')
    if N > 1:
        below = ly + len(keys) * 40 + (16 if translated else 0)
        out.append(f'<text x="{lx}" y="{below}" font-size="11.5" fill="#666666">faint blue: earlier</text>')
        out.append(f'<text x="{lx}" y="{below+15}" font-size="11.5" fill="#666666">Hex frames</text>')

    # frame ticker: commit, PR, ratio (discrete visibility per frame)
    out.append(f'<g font-size="13" fill="#191919" {mono}>')
    for i, f in enumerate(frames):
        text = escape(ticker(f, i, N))
        if N == 1:
            out.append(f'<text x="{ML}" y="52">{text}</text>')
        else:
            out.append(f'<text x="{ML}" y="52" opacity="{int(i == N - 1)}">{text}{discrete(*timeline(i, N))}</text>')
    out.append("</g>")
    notes = ["Whole-process times include startup: Groebner.jl's ~0.8 s floor is Julia (with sysimage).",
             "Hex/msolve: family-balanced geometric mean of matched Hex/default-msolve process CPU-time "
             "ratios on jointly solved pairs (>1: Hex slower; wall time for frames without CPU times).",
             method_note(frames)]
    if any(f["corpus"] != "v2" for f in frames):
        notes.append("Frames on corpus v3 are drawn on its 90 v2 inputs; their ticker also gives the v3 and "
                     f"msolve-≥{SLOW:g}-s family-balanced ratios.")
    if any(f["capped"] for f in frames) or any(v["capped"] for v in data["statics"].values()) or (
            translated and any(v["extrapolated"] for v in translated["systems"].values())):
        notes.append("Runs stopped by the 256 MiB output-file limit after computing the basis count as completed "
                     "at their elapsed time (a lower bound).")
    if translated:
        m = translated["model"]
        capped = sum(len(v["extrapolated"]) for v in translated["systems"].values())
        notes.append(translated["caption"])
        notes.append(f"Dashed: Magma {translated['systems']['magma']['version']}, "
                     f"{translated['systems']['maple-fgb']['version'].split(',')[0]} FGb; "
                     f"t_here = (t_there − {m['d'] * 1000:g} ms) / {m['k']:g}"
                     + (f"; {capped} of their inputs were stopped by the output-file limit." if capped else "."))
    for j, note in enumerate(notes):
        out.append(f'<text x="{ML}" y="{bottom+58+14*j}" font-size="10.5" fill="#666666">{escape(note)}</text>')
    for j, line in enumerate(lines):
        out.append(f'<text x="{ML}" y="{bottom+104+(28 if translated else 0)+11*j}" font-size="9" '
                   f'fill="#777777">{escape(line)}</text>')
    out.append("</svg>")
    return "\n".join(x for x in out if x) + "\n"


def fmt(value, digits=2):
    return "—" if value is None else f"{value:.{digits}f}"


def status(r) -> str:
    if r["lost"]:
        return "loses coverage: " + ", ".join(r["lost"])
    if r["ratio"] is None:
        return "no jointly solved pair"
    return "slower" if r["ratio"] > 1 else "faster" if r["ratio"] < 1 else "level"


def spans(frames: list[dict]) -> list[tuple[int, int, int]]:
    """(method, first frame, last frame) over runs of consecutive frames, numbered from 1."""
    out = []
    for i, f in enumerate(frames, 1):
        if out and out[-1][0] == f["method"]:
            out[-1] = (f["method"], out[-1][1], i)
        else:
            out.append((f["method"], i, i))
    return out


def corpus_spans(frames: list[dict]) -> list[tuple[str, int, int]]:
    """(corpus, first frame, last frame) over runs of consecutive frames."""
    out = []
    for i, f in enumerate(frames, 1):
        if out and out[-1][0] == f["corpus"]:
            out[-1] = (f["corpus"], out[-1][1], i)
        else:
            out.append((f["corpus"], i, i))
    return out


def host_spans(frames: list[dict]) -> list[tuple[str, int, int]]:
    """(host description, first frame, last frame) over runs of consecutive frames."""
    out = []
    for i, f in enumerate(frames, 1):
        host = f.get("host") or UNRECORDED_HOST
        if out and out[-1][0] == host:
            out[-1] = (host, out[-1][1], i)
        else:
            out.append((host, i, i))
    return out


def animated(frames: list[dict]) -> list[dict]:
    """The frames the history animates: every frame not marked `excluded`."""
    return [f for f in frames if not f.get("excluded")]


def ranges(values: list[int]) -> list[tuple[int, int]]:
    """Maximal runs of consecutive integers in a sorted list, as (first, last)."""
    runs = []
    for v in values:
        if runs and runs[-1][1] == v - 1:
            runs[-1] = (runs[-1][0], v)
        else:
            runs.append((v, v))
    return runs


def build_table(data) -> str:
    frames, latest = data["frames"], data["frames"][-1]
    shown = {id(f): k + 1 for k, f in enumerate(animated(frames))}
    lines = ["# HexGroebner F4 cactus plot: per-family ratios", "",
             "Generated by `scripts/bench/groebner_cactus.py render` from "
             "[`hexgroebner-cactus.json`](hexgroebner-cactus.json); do not edit by hand.", "",
             "![HexGroebner F4 cactus history](hexgroebner-cactus-history.svg)", "",
             "Each frame measures Hex at a `main` commit against default msolve (signature-based "
             f"F4) on the {CASES}-system primary split of `f4-fixed-corpus-v2`, one thread, {TIMEOUT} s "
             "per process, every completed process retained. Ratios are Hex/msolve process CPU time "
             "(user+system of the whole process) on jointly solved pairs measured in the frame's own campaign: "
             "the geometric "
             "mean within each family across fields, then over the ten families with equal weight. "
             "Above 1 means Hex is slower. Solved counts are inputs solved in every repetition. A run "
             "stopped by the 256 MiB output-file limit while writing a basis it had computed counts as "
             "completed at its elapsed time, a lower bound (see [Output-file limit](#output-file-limit)); a "
             "jointly solved ratio does not offset a coverage loss, so a family where msolve solves "
             "an input that Hex does not loses whatever its ratio. Frames measured under method 1 did not "
             "record CPU time; their ratios are wall time. The wall-time ratios of every frame are kept as "
             "secondary columns: on the shared host a stalled run inflates its wall time but not its CPU time.",
             "",
             f"Second headline: the same family-balanced ratio over only the inputs on which default msolve "
             f"took at least {SLOW:g} s (the median of its repetitions in the frame), balanced over the families "
             "that have such an input (their number is given when it is not all ten). It is reported beside the "
             "headline and does not replace it.", "",
             "## Corpora", ""]
    for name, first, last in corpus_spans(frames):
        where = f"frame {first}" if first == last else f"frames {first}–{last}"
        lines.append(f"- `f4-fixed-corpus-{name}` ({where}): {corpora()[name]['cases']} primary inputs.")
    lines += ["", "Corpus v3 contains every v2 input unchanged and adds larger instances of the noon, minrank, "
              "dense-quadratic, triangular and positive-dimensional families (see "
              "[hexgroebner-corpus-v3.md](hexgroebner-corpus-v3.md)). Headline ratios of frames on different "
              "corpora are not comparable; the chained cross-check does not cross a corpus change. Every frame "
              "is drawn in the figures on the 90 v2 inputs, where the static comparator curves were measured, "
              "and the history gives each frame's balanced ratio on those inputs as well.", "",
             "## Measurement methods", "",
             "Each capsule records its method (a capsule without `frame.json` is method 1).", ""]
    for method, first, last in spans(frames):
        where = f"frame {first}" if first == last else f"frames {first}–{last}"
        lines.append(f"- Method {method} ({where}): {METHODS[method]}.")
    for host, first, last in host_spans(frames):
        where = f"frame {first}" if first == last else f"frames {first}–{last}"
        lines.append(f"- Host ({where}): {host}.")
    current = [i + 1 for i, f in enumerate(frames) if f["limits"] == LIMITS]
    revised = [(i + 1, f) for i, f in enumerate(frames) if f["revised"]]
    legacy = [i + 1 for i, f in enumerate(frames) if f["limits"] != LIMITS and not f["revised"]]
    legacy_spans = [(a, b) for a, b in ranges(legacy)]
    old_limits = ("Every frame" if len(legacy) == len(frames) else
                  ("Frame " if len(legacy) == 1 else "Frames ")
                  + ", ".join(f"{a}" if a == b else f"{a}–{b}" for a, b in legacy_spans)) if legacy else ""
    lines.append(
        f"- Process limits. The {LIMITS_NOTE}, for every arm (Hex, previous Hex and msolve). Under the "
        "old limits a timed-out process's CPU time was not recorded; under the new limits a process "
        "stopped by the wall-clock backstop has its group's CPU time read from /proc before the kill. "
        + (f"Frames measured under the new limits: {', '.join(map(str, current))}. " if current else "")
        + ("Frames whose limit-stopped inputs were re-measured under the new limits (method `2r` in the "
           "history; every arm of each such "
           "input in its own schedule; the original runs stay in the frame's capsule): "
           + "; ".join(f"frame {i} ({len(f['revised'])} inputs)" for i, f in revised) + ". " if revised else "")
        + (f"{old_limits} use the old limits (300 s of wall clock, 256 MiB of output per file); their "
           "timeouts include stalls from host load." if old_limits else ""))
    lines += ["",
              "Under method 2 each frame also reports, as cross-checks of its headline, Hex/previous "
              "(this frame's Hex over the previous frame's Hex, adjacent in the same campaign) and "
              "chained (the previous frame's Hex/msolve times Hex/previous, per family; it is given only "
              "when both frames are on the same clock), with their wall-time values beside them.", "",
              f"## Latest frame: `{latest['commit'][:9]}`"
              + (f" (#{latest['pr']})" if latest.get("pr") else ""), "",
              f"Corpus `f4-fixed-corpus-{latest['corpus']}`, {latest['cases_total']} inputs. Headline "
              f"family-balanced Hex/msolve **{fmt(latest['result']['balanced'], 3)}**; on the inputs where msolve "
              f"takes at least {SLOW:g} s **{fmt(latest['slow']['balanced'], 3)}**"
              + (f" ({latest['slow']['families']} families)" if latest["slow"]["families"] != len(FAMILIES) else "")
              + (f"; on the 90 v2 inputs **{fmt(latest['v2']['balanced'], 3)}**" if latest["corpus"] != "v2" else "")
              + f" ({'CPU' if latest['clock'] == 'cpu' else 'wall'} time"
              + (f"; wall time {fmt(latest['wall']['result']['balanced'], 3)}, "
                 f"{fmt(latest['wall']['slow']['balanced'], 3)}"
                 + (f", {fmt(latest['wall']['v2']['balanced'], 3)}" if latest["corpus"] != "v2" else "")
                 if latest["clock"] != "wall" else "")
              + ").", "",
              "![HexGroebner F4 cactus plot, latest frame](hexgroebner-cactus.svg)", ""]
    checks = latest["method"] >= 2
    slow = latest["slow"]
    lines += ["| Family | Hex/msolve | Pairs | Solved Hex/msolve | Status |"
              + (" Hex/previous | Chained | Wall Hex/msolve | Wall Hex/previous |" if checks else "")
              + f" msolve ≥{SLOW:g} s: Hex/msolve | Inputs |",
              "|---|---:|---:|---|---|" + ("---:|---:|---:|---:|" if checks else "") + "---:|---:|"]
    for family in FAMILIES:
        r = latest["result"]["per_family"][family]
        a, b = r["solved"]
        extra = (f" {fmt(latest['step']['per_family'][family], 3)} | {fmt((latest['chained'] or {}).get('per_family', {}).get(family), 3)} | "
                 f"{fmt(latest['wall']['result']['per_family'][family]['ratio'], 3)} | "
                 f"{fmt(latest['wall']['step']['per_family'][family], 3)} |" if checks else "")
        lines.append(f"| {family} | {fmt(r['ratio'], 3)} | {r['pairs']} | {a}/{b} | {status(r)} |" + extra
                     + f" {fmt(slow['per_family'][family]['ratio'], 3)} | {slow['inputs'][family]} |")
    extra = (f" **{fmt(latest['step']['balanced'], 3)}** | **{fmt((latest['chained'] or {}).get('balanced'), 3)}** | "
             f"**{fmt(latest['wall']['result']['balanced'], 3)}** | **{fmt(latest['wall']['step']['balanced'], 3)}** |"
             if checks else "")
    a, b = latest["solved"]
    lines += [f"| **family-balanced** | **{fmt(latest['result']['balanced'], 3)}** | | "
              f"**{a}/{b}** | |" + extra + f" **{fmt(slow['balanced'], 3)}** | {sum(slow['inputs'].values())} |", ""]
    translated = data.get("translated")
    if translated:
        lines += translated_section(translated, latest)
    tcols = TRANSLATED if translated else []
    lines += ["## History", "",
              "Hex/msolve by family; each frame's msolve arm is its own adjacent campaign. "
              "Animation gives the frame's position in the animated history; an excluded frame "
              "keeps its records and row here, and the reason is under Notes. Hex/previous and "
              "chained are family-balanced method-2 cross-checks. Balanced is the headline on the frame's own "
              f"corpus, msolve ≥{SLOW:g} s the second headline (with its number of families when not all ten) "
              "and v2 inputs the headline on the 90 v2 inputs, the one ratio comparable across corpora; a bold "
              "row marks each corpus change. Clock says whether a frame's ratios are CPU or wall time; the "
              "Wall columns repeat the balanced ratios on wall time for every frame."
              + (" Hex/Magma and Hex/Maple are this frame's Hex against the extrapolated Magma and Maple "
                 "times (estimates; see above)." if translated else "")
              + (" Method `2r` marks a frame whose limit-stopped inputs were re-measured under the new "
                 "process limits." if revised else "")
              + (f" {old_limits} ran under the old limits, 300 s of wall clock and 256 MiB of output per "
                 "file, whose timeouts include stalls from host load." if old_limits else ""), "",
              "| Frame | Animation | Commit | PR | Date | Fingerprint | Method | Corpus | Solved | Clock | Balanced | "
              f"msolve ≥{SLOW:g} s | v2 inputs | "
              "Hex/previous | Chained | Wall balanced | Wall ≥1 s | Wall v2 | Wall Hex/previous | Wall chained | "
              + "".join(f"Hex/{SOLVERS[k][0].split(' ')[0]} (est.) | " for k in tcols)
              + " | ".join(FAMILIES) + " |",
              "|---:|---:|---|---|---|---|---:|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
              + "---:|" * (len(tcols) + len(FAMILIES))]
    for i, f in enumerate(frames):
        cells = [fmt(f["result"]["per_family"][fam]["ratio"]) for fam in FAMILIES]
        pr = f"#{f['pr']}" if f.get("pr") else ""
        step = fmt(f["step"]["balanced"], 3) if f["step"] else "—"
        chained = fmt(f["chained"]["balanced"], 3) if f["chained"] else "—"
        if i and f["corpus"] != frames[i - 1]["corpus"]:
            lines.append(f"| **corpus {f['corpus']}** | | | | | | | | | | | | | | | | | | | |"
                         + " |" * (len(tcols) + len(FAMILIES)))

        def second(view):
            return fmt(view["balanced"], 3) + (f" ({view['families']})" if view["families"] != len(FAMILIES)
                                               and view["balanced"] is not None else "")
        slow, w = second(f["slow"]), f["wall"]
        walls = (f"{fmt(w['result']['balanced'], 3)} | {second(w['slow'])} | {fmt(w['v2']['balanced'], 3)} | "
                 f"{fmt(w['step']['balanced'], 3) if w['step'] else '—'} | "
                 f"{fmt(w['chained']['balanced'], 3) if w['chained'] else '—'} | ")
        lines.append(f"| {i + 1} | {shown.get(id(f), 'excluded')} | `{f['commit'][:9]}` | {pr} | {f['date']} | "
                     f"`{f['fingerprint']}` | {f['method']}{'r' if f['revised'] else ''} | {f['corpus']} | "
                     f"{f['solved'][0]}/{f['cases_total']} | {f['clock']} | {fmt(f['result']['balanced'], 3)} | "
                     f"{slow} | {fmt(f['v2']['balanced'], 3)} | "
                     f"{step} | {chained} | {walls}" + "".join(f"{fmt(f['translated'][k]['balanced'], 3)} | " for k in tcols)
                     + " | ".join(cells) + " |")
    lines += ["", "## Output-file limit", "",
              "Every process may write at most 256 MiB per output file under the old limits, 2 GiB under the "
              "limits revision (see [Measurement methods](#measurement-methods)). A run that reaches the limit while "
              "writing its basis (`output_limit`, or `failed` with GNU time's 128 + SIGXFSZ exit status in "
              "older captures) had already computed the basis. It counts as completed at its elapsed time, "
              "a lower bound on the time to write the whole basis; its basis is not checked, because it was "
              "never written in full. The solved rule is unchanged: completed in every repetition. A mix of "
              "stopped and timed-out repetitions is therefore not solved, though each stopped repetition "
              "still pairs with a completed repetition of the other arm. Each campaign's own analysis.json "
              "and basis checks are verified on the strict view, in which these runs are unsolved."
              + ("" if any(c[0] in ("A", "P") for f in frames for c in f["capped"])
                 else " No Hex run has reached the limit."), "",
              "| Curve | Arm | Input | Repetitions stopped | Seconds (lower bound) | Solved |",
              "|---|---|---|---:|---|---|"]
    arm_name = {"A": "Hex", "B": "msolve", "P": "previous Hex"}
    for i, f in enumerate(frames):
        for arm, case, stopped, reps, secs in f["capped"]:
            lines.append(f"| frame {i + 1} `{f['commit'][:9]}` | {arm_name[arm]} | {case} | {stopped}/{reps} | "
                         f"{', '.join(f'{t:.1f}' for t in secs)} | {'yes' if stopped == reps else 'no'} |")
    for key in data["statics"]:
        for arm, case, stopped, reps, secs in data["statics"][key]["capped"]:
            lines.append(f"| {SOLVERS[key][0]} | {SOLVERS[key][0] if arm == 'B' else arm_name[arm]} | {case} | "
                         f"{stopped}/{reps} | {', '.join(f'{t:.1f}' for t in secs)} | "
                         f"{'yes' if stopped == reps else 'no'} |")
    lines += ["", "## Curves", "",
              "| Solver | Campaign | Solved | Executable id | Capsule | Paired Hex fingerprint |",
              "|---|---|---:|---|---|---|",
              f"| {SOLVERS['msolve'][0]} (target) | `msolve`, latest frame | {len(latest['msolve'])} | "
              f"`{latest['msolve_build']}` | [`{Path(latest['capsule']).name}`]({latest['capsule']}) | "
              f"`{latest['fingerprint']}` |"]
    for key, s in data["statics"].items():
        lines.append(f"| {SOLVERS[key][0]} | `{s['campaign']}` | {len(s['times'])} | `{s['build']}` | "
                     f"[`{Path(s['capsule']).name}`]({s['capsule']}) | `{s['fingerprint']}` |")
    lines += ["", "The executable id hashes the comparator binary and its loaded engine libraries.",
              "", "## Records", "", "| Capsule | SHA-256 |", "|---|---|"]
    for name, digest in data["capsules"].items():
        lines.append(f"| [`{Path(name).name}`]({name}) | `{digest}` |")
    notes = [(f["commit"][:9], text) for f in frames
             for text in [f.get("note"), f.get("excluded") and "Excluded from the animation: " + f["excluded"]] if text]
    notes += [(key, s["note"]) for key, s in data["statics"].items() if s.get("note")]
    if notes:
        lines += ["", "## Notes", ""] + [f"- `{who}`: {note}" for who, note in notes]
    lines += ["", "Add a frame after a merged performance PR with "
              "`python3 scripts/bench/groebner_cactus.py add-frame`; see the script's docstring."]
    return "\n".join(lines) + "\n"


def translated_section(t: dict, latest: dict) -> list[str]:
    """The Magma/Maple section: source, host model, fit quality and the latest frame's ratios."""
    d, m, host = t["derivation"], t["model"], t["host"]
    names = {k: SOLVERS[k][0] for k in TRANSLATED}
    pct = lambda x: f"{(math.exp(x) - 1) * 100:+.0f}%"  # noqa: E731
    size = lambda x: f"{(math.exp(x) - 1) * 100:.0f}%"  # noqa: E731
    maple = t["systems"]["maple-fgb"]["version"].split(",")[0]
    ks = [r["k"] for r in d["loso"].values()]
    fam_err = [e for v in d["validation"].values() for e in v["per_family_error"].values()]
    lines = ["## Magma and Maple", "", t["caption"], "",
             "Magma and Maple are proprietary and are not installed on this host. A collaborator's machine "
             "with Magma and Maple licences ran `kim-em/groebner-bench-kit`: Magma "
             f"{t['systems']['magma']['version']} (`GroebnerBasis`) and {maple} "
             "(`Groebner:-Basis(..., method=fgb)`), together with the kit's pinned open-source solvers, on the same "
             f"{CASES}-input corpus under the same protocol (one thread, {TIMEOUT} s, whole-process wall time, "
             "two blocks in reversed arm order, every completed process retained, every basis checked against "
             f"the reference hash). Host: {host['cpu']}, {host['logical_cpus']} logical CPUs, "
             f"{host['memtotal_kib'] / 2**20:.0f} GiB RAM, {host['os']}.", "",
             "Default msolve, plain-F4 msolve, Giac and Groebner.jl ran on both hosts, in the same versions. "
             "Their times calibrate the host model t_there = k · t_here + d by least squares in log space "
             f"over {d['points']} solver–input pairs: **k = {m['k']:g}, d = {m['d'] * 1000:g} ms** per native "
             f"process (Groebner.jl: {m['d_own'].get('groebnerjl', 0) * 1000:g} ms). Compute runs at the same "
             "speed on both hosts, but every process on the other host pays a fixed start-up excess. A "
             "multiplicative factor alone would push that excess onto every short input. Magma and Maple times "
             "are extrapolated as (t_there − d) / k. The fit, its anchors and the raw per-process times are in "
             f"[`{Path(t['capsule']).name}`]({t['capsule']}) (`groebner_translated.py`).", "",
             "| Anchor | Pairs | Bias | RMS residual | Left-out RMS | Extrapolated / measured X/msolve here |",
             "|---|---:|---:|---:|---:|---:|"]
    for solver, r in d["per_solver"].items():
        loso = d["loso"].get(solver)
        val = d["validation"].get(solver)
        lines.append(f"| {solver} | {r['n']} | {pct(r['bias'])} | {size(r['rms'])} | "
                     f"{size(loso['rms']) if loso else '—'} | {fmt(val['error'], 3) if val else '—'} |")
    lines += ["", f"Overall RMS residual {size(d['rms'])}. Left-out RMS predicts each native solver from a fit to the "
              "others, which is the error to expect for a further native solver. The last column extrapolates each "
              "shared solver as if it were new and compares its family-balanced ratio to default msolve with the "
              f"ratio measured here. Per family it is larger ({min(fam_err):.2f}–{max(fam_err):.2f}), and Magma's and Maple's own "
              f"compute-speed ratio between the two microarchitectures is not measurable here: refitting without "
              f"one native anchor moves k over {min(ks):g}–{max(ks):g}.", "",
              f"Latest frame `{latest['commit'][:9]}`: Hex over the extrapolated times, per-input medians, on "
              "inputs both solve (below 1 means Hex is faster).", "",
              "| Family | " + " | ".join(f"Hex/{names[k]} (est.)" for k in TRANSLATED) + " |",
              "|---|" + "---:|" * len(TRANSLATED)]
    for family in FAMILIES:
        lines.append(f"| {family} | " + " | ".join(fmt(latest["translated"][k]["per_family"][family], 3)
                                                   for k in TRANSLATED) + " |")
    lines.append("| **family-balanced** | " + " | ".join(f"**{fmt(latest['translated'][k]['balanced'], 3)}**"
                                                         for k in TRANSLATED) + " |")
    status_text = "; ".join(f"{names[k]} " + ", ".join(f"{n} {s}" for s, n in d["statuses"][k].items())
                            for k in TRANSLATED)
    lines += ["", f"Solved there (every block with the reference basis, or stopped by the output-file limit "
              f"after computing it): " + ", ".join(f"{names[k]} {d['solved'][k]}/{CASES}" for k in TRANSLATED)
              + f". Process statuses: {status_text}.", ""]
    if d["extrapolated"]:
        lines += ["The kit caps each output file at 256 MiB. These runs had computed the basis and were stopped "
                  "while writing it (Magma `output_limit`; Maple `solver_error` \"file I/O error\"). They count as "
                  "solved, at their elapsed time when stopped: a lower bound, since the rest of the basis was "
                  "never written.", "",
                  "| System | Input | Blocks stopped | Elapsed there (s, lower bound) | Extrapolated here (s) |",
                  "|---|---|---:|---:|---:|"]
        for e in d["extrapolated"]:
            here = t["systems"][e["arm"]]["seconds"][e["case"]]
            lines.append(f"| {names[e['arm']]} | {e['case']} | {e['blocks_stopped']}/{e['blocks']} | "
                         f"{e['seconds_there']:.1f} | {here:.1f} |")
        lines.append("")
    return lines


def outputs(records: Path = RECORDS) -> dict[Path, str]:
    data = load(records)
    texts = {"history": build_svg(data, animated(data["frames"])), "latest": build_svg(data, data["frames"][-1:]),
             "table": build_table(data)}
    result = {records.parent / OUTPUTS[k]: v for k, v in texts.items()}
    for path, text in [(records, records.read_text()), *result.items()]:
        if leaks(text):
            raise ValueError(f"{path.name} contains an identifying string of this host")
    return result


def render(check=False, records: Path = RECORDS) -> int:
    stale = []
    for path, text in outputs(records).items():
        if check:
            if not path.exists() or path.read_text() != text:
                stale.append(path.name)
        else:
            path.write_text(text)
            print(f"wrote {path.name} ({len(text)} bytes)", file=sys.stderr)
    if stale:
        print("stale outputs: " + ", ".join(stale) + "; run groebner_cactus.py render", file=sys.stderr)
        return 1
    return 0


# --------------------------------------------------------------------------
# measuring

def git(*args, cwd=ROOT) -> str:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def pr_number(subject: str) -> int | None:
    match = re.search(r"\(#(\d+)\)\s*$", subject) or re.match(r"Merge pull request #(\d+)", subject)
    return int(match.group(1)) if match else None


def last_change(commit: str) -> tuple[str, str]:
    """The first-parent commit at or before `commit` that last changed Hex's
    measured sources (the F4 source family minus the harness), with its subject."""
    sys.path.insert(0, str(ROOT))
    from scripts.bench.groebner_measure import FAMILY
    paths = [p for p in FAMILY.include if not any(p == h or p.startswith(h + "/") for h in HARNESS)]
    line = git("log", "--first-parent", "-1", "--format=%H%x00%s", commit, "--", *paths)
    sha, subject = line.split("\0", 1)
    return sha, subject


def on_main(commit: str, main: str) -> bool:
    return commit in git("rev-list", "--first-parent", main).split()


def family_cases(suite: Path) -> dict[str, list[str]]:
    plan = json.loads(suite.read_text())
    out = {}
    for case in plan["cases"]:
        if case["split"] == "primary":
            out.setdefault(case["family"], []).append(case["name"])
    name = corpus_of(sha256(suite.read_bytes()))
    if (name is None or sorted(out) != sorted(FAMILIES)
            or sum(map(len, out.values())) != corpora()[name]["cases"]):
        raise ValueError("suite is not the primary split of a known fixed corpus")
    return out


def corpus(work: Path, name: str = "v2") -> Path:
    known = corpora()[name]
    suite = work / f"corpus/{known['directory']}/suite.json"
    if not suite.exists():
        (work / "corpus").mkdir(parents=True, exist_ok=True)
        subprocess.run(["tar", "-xJf", str(fetch_raw.resolve(known["archive"])), "-C", str(work / "corpus")],
                       check=True)
    if sha256(suite.read_bytes()) != known["suite_sha256"]:
        raise ValueError("corpus suite hash differs")
    return suite


def comparator_env(path: Path | None = None) -> dict:
    """Parse the shell assignments of `groebner_comparators_install.sh`'s comparators.env."""
    path = Path(path or os.environ.get("HEX_CMP_ENV", Path.home() / "opt/hex-comparators/comparators.env"))
    env = {"HEX_CMP_ENV": str(path.resolve())}
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.removeprefix("export ").split("=", 1)
        words = shlex.split(value)
        env[key.strip()] = words[0] if words else ""
    return env


def measure_env(work: Path) -> dict:
    cmp = comparator_env()
    (work / "tmp").mkdir(exist_ok=True)
    return dict(os.environ, TMPDIR=str(work / "tmp"), PATH=cmp["HEX_CMP_CCWRAP"] + os.pathsep + os.environ["PATH"],
                HEX_CMP_ENV=cmp["HEX_CMP_ENV"], THREADS="1", SPLIT="primary", CONCURRENT="0")


def checkout(commit: str, tree: Path) -> Path:
    """A detached worktree at `commit` carrying this checkout's harness."""
    head = git("rev-parse", "HEAD")
    git("worktree", "add", "--detach", str(tree), commit)
    if commit != head:
        git("checkout", "--no-overlay", head, "--", *HARNESS, cwd=tree)
    packages = ROOT / ".lake/packages"
    if packages.is_dir() and all((ROOT / f).read_bytes() == (tree / f).read_bytes()
                                 for f in ["lake-manifest.json", "lean-toolchain"]):
        (tree / ".lake").mkdir(exist_ok=True)
        (tree / ".lake/packages").symlink_to(packages.resolve(), target_is_directory=True)
    return tree


def freeze_at(tree: Path, freeze: Path, log: Path, env: dict) -> Path:
    """Build and freeze `hexgroebner_compute` in `tree`."""
    with log.open("w") as stream:
        # Fetch packages before the frozen build. Trees with the same manifest
        # share one package store; the first build of a new store materializes
        # it alone, since concurrent first fetches race on its git checkouts.
        packages = (tree / ".lake/packages").resolve()
        packages.mkdir(parents=True, exist_ok=True)
        with (packages.parent / f"{packages.name}.lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if (packages.parent / f"{packages.name}.materialized").exists():
                fcntl.flock(lock, fcntl.LOCK_UN)
            subprocess.run(["lake", "build", "hexgroebner_compute"], cwd=tree, env=env, check=True,
                           stdout=stream, stderr=subprocess.STDOUT)
            (packages.parent / f"{packages.name}.materialized").touch()
        subprocess.run([sys.executable, "scripts/bench/groebner_freeze.py", str(freeze),
                        "--compiler-input", str(Path(comparator_env()["HEX_CMP_CCWRAP"]) / "cc")],
                       cwd=tree, env=env, check=True, stdout=stream, stderr=subprocess.STDOUT)
    return freeze


def measure(commit: str, work: Path, solver: str, jobs: int) -> tuple[Path, Path, Path]:
    """Method 1, used for static comparator curves: freeze Hex at `commit` and
    run one campaign per family; return (sweep, freeze, worktree)."""
    tree = checkout(commit, work / "wt")
    env = measure_env(work)
    suite = corpus(work)
    freeze = freeze_at(tree, work / "freeze", work / "freeze.log", env)
    sweep = work / "sweep"
    sweep.mkdir()
    families = family_cases(suite)

    def run(family):
        with (sweep / f"{family}.out").open("w") as log:
            result = subprocess.run(["scripts/bench/groebner_comparator_sweep.sh", str(freeze), str(suite),
                                     str(sweep / family), solver], cwd=tree,
                                    env=dict(env, CASES=",".join(families[family]), OMIT_OUTPUTS="1"), stdout=log,
                                    stderr=subprocess.STDOUT)
        omit_outputs(sweep, sweep / family)
        return result

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for family, result in zip(families, pool.map(run, families)):
            # A complete campaign exits nonzero after timeouts; completeness is
            # judged from its metadata when the capsule is validated.
            print(f"{family}: exit {result.returncode}", file=sys.stderr)
    return sweep, freeze, tree


def previous_frame(commit: str, records_path: Path = RECORDS) -> dict:
    """The latest recorded frame strictly before `commit` on the first-parent history."""
    order = int(git("rev-list", "--count", "--first-parent", commit))
    earlier = [f for f in load(records_path)["frames"] if f["order"] < order]
    if not earlier:
        raise SystemExit(f"no frame precedes {commit[:9]}; method 2 needs a previous frame")
    return earlier[-1]


def unit_cost(seconds: list | None, full: bool) -> float:
    """Expected process seconds of one input's campaign from the previous frame's medians
    (an input the previous frame did not measure, on a new corpus, is scheduled first)."""
    hex_time, msolve_time = [TIMEOUT if t is None else t for t in (seconds or [None, None])]
    return 6 * (2 * hex_time + msolve_time) if full else 2 * (hex_time + msolve_time)


def measure_frame(commit: str, work: Path, previous: dict, jobs: int = JOBS,
                  previous_freeze: Path | None = None, base: str | None = None,
                  freeze: Path | None = None, tree: Path | None = None,
                  host: str | None = None, corpus_name: str = DEFAULT_CORPUS,
                  rebuilt_previous: bool = False) -> tuple[Path, Path, Path]:
    """Method 2: freeze Hex at `commit` and at `base` (default the previous
    frame's commit), then run one three-arm campaign per input, longest
    expected first, `jobs` at a time, each on its own leased CPU. `freeze`
    (with the harness `tree` it was built in) and `previous_freeze` reuse
    builds. `host` describes the measuring machine, never by its name.
    `corpus_name` selects the corpus; inputs the previous frame did not
    measure run the full three-arm schedule. `rebuilt_previous` accepts a
    build of the previous frame's commit that is not its recorded executable
    (a host change) and records it. Returns (sweep, freeze, previous freeze)."""
    base = base or previous["commit"]
    if rebuilt_previous and base != previous["commit"]:
        raise SystemExit("--rebuilt-previous applies only to the previous frame's commit")
    env = measure_env(work)
    suite = corpus(work, corpus_name)
    builds = {}
    if freeze is None:
        builds["freeze"] = (commit, work / "wt")
    if previous_freeze is None:
        builds["freeze-previous"] = (base, work / "wt-previous")
    trees = {name: checkout(c, t) for name, (c, t) in builds.items()}  # git worktree add is not concurrent
    with ThreadPoolExecutor(max_workers=max(len(trees), 1)) as pool:
        done = {name: pool.submit(freeze_at, tree, work / name, work / f"{name}.log", env)
                for name, tree in trees.items()}
        freezes = {name: future.result() for name, future in done.items()}
    freeze = freeze or freezes["freeze"]
    tree = tree or trees["freeze"]
    previous_freeze = previous_freeze or freezes["freeze-previous"]
    if json.loads((freeze / "manifest.json").read_text())["commit"] != commit:
        raise SystemExit(f"{freeze} is not a build of {commit[:9]}")
    built = json.loads((previous_freeze / "manifest.json").read_text())
    rebuilt = base == previous["commit"] and built["binary_sha256"]["compute"] != previous["compute_sha256"]
    if built["commit"] != base or (rebuilt and not rebuilt_previous):
        raise SystemExit(f"the previous arm's build is not the Hex of {base[:9]}"
                         + ("; pass --rebuilt-previous if its executable is gone" if built["commit"] == base else ""))
    planned = {case for names in family_cases(suite).values() for case in names}
    coverage = sorted(set(previous["unsolved"]) & planned)
    sweep = work / "sweep"
    sweep.mkdir()
    (sweep / "frame.json").write_text(json.dumps(dict(
        method=2, description=METHODS[2], previous_commit=base,
        previous_compute_sha256=built["binary_sha256"]["compute"], **({"previous_rebuilt": True} if rebuilt else {}),
        orders=ORDERS,
        coverage_orders=COVERAGE_ORDERS, coverage=coverage, jobs=jobs, limits=LIMITS,
        **({"host": host} if host else {}), **({"corpus": corpus_name} if corpus_name != "v2" else {})),
        indent=2) + "\n")
    units = [(family, case) for family, names in family_cases(suite).items() for case in names]
    units.sort(key=lambda u: -unit_cost(previous["seconds"].get(u[1]), u[1] not in coverage))

    def run(unit):
        family, case = unit
        full = case not in coverage
        return run_unit(sweep, family, case, full, freeze, previous_freeze, suite, tree, env)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(run, units))
    return sweep, freeze, previous_freeze


def limit_env(limits: dict = LIMITS) -> dict:
    return dict(CPU_SECONDS=str(limits["cpu_seconds"]), WALL_SECONDS=str(limits["wall_seconds"]),
                OUTPUT_BYTES=str(limits["output_bytes"]))


def run_unit(sweep: Path, family: str, case: str, full: bool, freeze: Path, previous_freeze: Path | None,
             suite: Path, tree: Path, env: dict) -> int:
    """One input's method-2 campaign under the current process limits."""
    out = sweep / family / case
    out.parent.mkdir(exist_ok=True)
    extra = dict(CASES=case, WARM="1", ORDERS=",".join(ORDERS if full else COVERAGE_ORDERS), OMIT_OUTPUTS="1",
                 **limit_env())
    if full:
        extra["PREVIOUS"] = str(previous_freeze)
    with (sweep / family / f"{case}.out").open("w") as log:
        result = subprocess.run(["scripts/bench/groebner_comparator_sweep.sh", str(freeze), str(suite),
                                 str(out), "msolve"], cwd=tree, env=dict(env, **extra),
                                stdout=log, stderr=subprocess.STDOUT)
    omit_outputs(sweep, out)
    print(f"{case}: exit {result.returncode}", file=sys.stderr, flush=True)
    return result.returncode


OMITTED = packer.OMITTED


def omit_outputs(sweep: Path, unit: Path) -> None:
    """Drop the outputs under the finished campaign `unit` that the capsule
    omits and that its runs did not already drop (`--omit-outputs`), keeping
    their digests for the packer (`packer.omit`)."""
    packer.omit(unit, (p for p in unit.rglob("*") if p.is_file()))


def limited_cases(capsule: Capsule) -> list[str]:
    """Inputs of a frame with a run (any arm) stopped by a process limit: the
    wall-clock timeout or the output cap."""
    found = set()
    for key, blob in capsule.files.items():
        if key.endswith("/metadata.json") and "/inputs/" not in key:
            for sample in json.loads(blob).get("samples", []):
                if sample["status"] == "timeout" or capped(sample):
                    found.add(sample["case"])
    return sorted(found)


def measure_revision(frame: dict, work: Path, cases: list[str], freeze: Path, previous_freeze: Path | None,
                     tree: Path, jobs: int = JOBS) -> Path:
    """Re-measure `cases` of a recorded method-2 frame under the current
    process limits, every arm in each input's own schedule. Returns the sweep."""
    original = Capsule(RECORDS.parent / frame["capsule"]).json("frame.json")
    coverage = set(original["coverage"])
    built = json.loads((freeze / "manifest.json").read_text())
    if (built["commit"], built["binary_sha256"]["compute"]) != (frame["commit"], frame["compute_sha256"]):
        raise SystemExit(f"{freeze} is not the frame's Hex")
    if any(c not in coverage for c in cases):
        before = json.loads((previous_freeze / "manifest.json").read_text())
        if (before["commit"], before["binary_sha256"]["compute"]) != (
                original["previous_commit"], original["previous_compute_sha256"]):
            raise SystemExit(f"{previous_freeze} is not the frame's previous Hex")
    env = measure_env(work)
    suite = corpus(work, frame["corpus"])
    families = {case: family for family, names in family_cases(suite).items() for case in names}
    sweep = work / "sweep"
    sweep.mkdir()
    (sweep / "frame.json").write_text(json.dumps(dict(
        original, limits=LIMITS, coverage=sorted(coverage & set(cases)), jobs=jobs,
        revision=dict(of=frame["capsule"], cases=sorted(cases), reason=LIMITS_NOTE)), indent=2) + "\n")
    units = sorted(cases, key=lambda c: -unit_cost(frame["seconds"][c], c not in coverage))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda c: run_unit(sweep, families[c], c, c not in coverage, freeze, previous_freeze,
                                         suite, tree, env), units))
    return sweep


def register_revision(sweep: Path, freeze: Path, previous_freeze: Path | None, commit: str,
                      records_path: Path = RECORDS) -> dict:
    """Pack a frame revision and attach it to the frame's record entry. The
    frame's own capsule and every run in it stay as recorded."""
    commit = git("rev-parse", commit)
    manifest = json.loads((freeze / "manifest.json").read_text())
    lock = (Path(git("rev-parse", "--path-format=absolute", "--git-common-dir")) / "hex-cactus.lock").open("w")
    fcntl.flock(lock, fcntl.LOCK_EX)
    stage = Path(tempfile.mkdtemp(prefix="staging-", dir=sweep.parent))
    try:
        records = json.loads(records_path.read_text())
        entry = next((f for f in records["frames"] if f["commit"] == commit), None)
        if entry is None or entry.get("revision"):
            raise SystemExit(f"{commit[:9]} has no frame, or already has a revision")
        name = Path(entry["capsule"]).name.removesuffix(".tar.xz") + "-limits"
        capsule = records_path.parent / "raw" / f"{name}.tar.xz"
        if capsule.exists() or fetch_raw.listed(capsule):
            raise SystemExit(f"{capsule.name} exists; records are never overwritten")
        staged = stage / name
        stage_sweep(sweep, staged)
        shutil.copy2(freeze / "manifest.json", staged / "hex-freeze-manifest.json")
        if previous_freeze is not None:
            shutil.copy2(previous_freeze / "manifest.json", staged / "hex-previous-freeze-manifest.json")
        (staged / "source.manifest").write_text(manifest["source_manifest"])
        packed = stage / capsule.name
        subprocess.run([sys.executable, str(ROOT / "scripts/bench/groebner_comparator_capsule.py"),
                        str(staged), str(packed)], check=True)
        found = capsule_leaks(packed)
        if found:
            raise ValueError(f"{capsule.name} contains identifying strings: {found}")
        cases = json.loads((sweep / "frame.json").read_text())["revision"]["cases"]
        entry["revision"] = dict(capsule=f"raw/{capsule.name}", capsule_sha256=sha256(packed.read_bytes()),
                                 cases=cases)
        proposed = stage / records_path.name
        proposed.write_text(json.dumps(records, indent=2) + "\n")
        (stage / "raw").mkdir()
        translated = records.get("translated") or {}
        for value in [*records["frames"], *records["comparators"].values(),
                      *(f["revision"] for f in records["frames"] if f.get("revision")),
                      *([translated] if translated else []),
                      *(a for a in (translated.get("anchors") or {}).values() if "capsule" in a)]:
            source = packed if value is entry["revision"] else records_path.parent / value["capsule"]
            target = stage / value["capsule"]
            if not target.exists():
                target.symlink_to(fetch_raw.resolve(source).resolve())
        texts = outputs(proposed)  # validates every capsule, the revision included
        os.replace(packed, capsule)
        os.replace(proposed, records_path)
        for path, text in texts.items():
            (records_path.parent / path.name).write_text(text)
    finally:
        shutil.rmtree(stage, ignore_errors=True)
        lock.close()
    return entry


def stored_freeze(previous: dict, store: Path = FREEZES) -> Path | None:
    """The kept freeze of the previous frame's commit, if it is that frame's
    recorded executable."""
    freeze = store / previous["commit"][:9]
    try:
        manifest = json.loads((freeze / "manifest.json").read_text())
    except (OSError, ValueError):
        return None
    if manifest.get("commit") != previous["commit"] or \
            manifest.get("binary_sha256", {}).get("compute") != previous["compute_sha256"]:
        return None
    return freeze


def keep_freeze(freeze: Path, commit: str, store: Path = FREEZES, keep: int = KEEP_FREEZES) -> Path:
    """Copy a registered frame's Hex freeze to `store`, keeping the `keep` most
    recently stored freezes."""
    store.mkdir(parents=True, exist_ok=True)
    target = store / commit[:9]
    staged = Path(tempfile.mkdtemp(prefix=".staging-", dir=store))
    shutil.copytree(freeze, staged / "freeze", symlinks=True)
    if target.exists():
        shutil.rmtree(target)
    (staged / "freeze").rename(target)
    staged.rmdir()
    os.utime(target)
    others = sorted((d for d in store.iterdir() if d.is_dir() and not d.name.startswith(".") and d != target),
                    key=lambda d: d.stat().st_mtime, reverse=True)
    for old in others[keep - 1:]:
        shutil.rmtree(old)
    return target


def stage_sweep(sweep: Path, staged: Path) -> None:
    """Copy `sweep` to `staged` for packing, hard-linking the process outputs
    the capsule packer omits. The packer only hashes and unlinks those, so the
    sweep keeps them unchanged; every file it may rewrite is a real copy,
    including the sidecars of outputs already dropped, which it folds in."""
    def copy(source, target):
        if Path(source).suffix in packer.OUTPUTS and os.stat(source).st_size > packer.MAX_OUTPUT:
            try:
                os.link(source, target)
                return target
            except OSError:
                pass  # another file system, or no hard links: copy instead
        return shutil.copy2(source, target)
    shutil.copytree(sweep, staged, copy_function=copy)


def register(sweep: Path, freeze: Path, commit: str, pr: int | None, comparator: str | None, harness: str,
             note: str | None = None, replace: list[str] = (), main: str = "origin/main",
             records_path: Path = RECORDS, previous_freeze: Path | None = None, supersede: bool = False) -> dict:
    """Pack a measured sweep as a capsule and enter it in the record index.

    The sweep directory is left untouched (a staging copy is packed). Nothing
    is published unless the capsule validates, is bound to `freeze` (and, for
    a method-2 frame, to `previous_freeze`), and the proposed index renders;
    publication holds a lock on the index. `supersede` replaces the frame
    already recorded at `commit`, deleting its capsule."""
    commit = git("rev-parse", commit)
    harness = git("rev-parse", harness)
    manifest = json.loads((freeze / "manifest.json").read_text())
    solver = comparator or "msolve"
    pairs = [tuple(item.split("=", 1)) for item in replace]
    if any(len(pair) != 2 or not pair[0] for pair in pairs):
        raise SystemExit("--replace takes OLD=NEW")
    if any(path.is_symlink() for path in sweep.rglob("*")):
        raise SystemExit(f"{sweep} contains symbolic links; pack a plain copy")
    check_freeze(manifest, commit if comparator is None else None, harness)
    method2 = (sweep / "frame.json").exists()
    if method2 and (comparator is not None or previous_freeze is None):
        raise SystemExit("a method-2 sweep is a frame and needs the previous arm's freeze")
    units = sorted(sweep.glob(f"*/*/{solver}/metadata.json")) if method2 else \
        [sweep / family / solver / "metadata.json" for family in FAMILIES]
    if method2:
        sizes = {corpus_of(json.loads(path.read_text())["suite_sha256"]) for path in units}
        size = corpora()[sizes.pop()]["cases"] if len(sizes) == 1 and None not in sizes else None
        if len(units) != size:
            raise SystemExit(f"{sweep} does not hold one campaign per input of one known corpus")
    for path in units:
        meta = json.loads(path.read_text())
        if (meta["source_fingerprint"] != manifest["source_fingerprint"]
                or meta["manifest_binary_sha256"] != manifest["binary_sha256"]):
            raise SystemExit(f"{path.parent.relative_to(sweep)} was not measured with {freeze}")
    if method2:
        frame = json.loads((sweep / "frame.json").read_text())
        before = json.loads((previous_freeze / "manifest.json").read_text())
        if (before["commit"], before["binary_sha256"]["compute"]) != (frame["previous_commit"],
                                                                        frame["previous_compute_sha256"]):
            raise SystemExit(f"{previous_freeze} is not the previous arm of {sweep}")

    def redact(text):
        for old, new in pairs:
            text = text.replace(old, new)
        return text

    lock = (Path(git("rev-parse", "--path-format=absolute", "--git-common-dir")) / "hex-cactus.lock").open("w")
    fcntl.flock(lock, fcntl.LOCK_EX)
    stage = Path(tempfile.mkdtemp(prefix="staging-", dir=sweep.parent))
    try:
        records = json.loads(records_path.read_text())
        entry = dict(campaign=solver, harness=harness)
        if note:
            entry["note"] = redact(note)
        if comparator is None:
            if not on_main(commit, main):
                raise SystemExit(f"{commit[:9]} is not on the first-parent history of {main}")
            replaced = [f for f in records["frames"] if f["commit"] == commit]
            if replaced and not supersede:
                raise SystemExit(f"{commit[:9]} already has a frame")
            records["frames"] = [f for f in records["frames"] if f["commit"] != commit]
            source, subject = last_change(commit)
            subject = redact(subject)
            pr = pr or pr_number(subject)
            if pr is None:
                raise SystemExit(f"no PR number in {subject!r}; pass --pr")
            entry.update(commit=commit, pr=pr, pr_commit=source, subject=subject,
                         date=git("log", "-1", "--format=%cs", commit),
                         order=int(git("rev-list", "--count", "--first-parent", commit)))
            if method2:
                base = frame["previous_commit"]
                if not any(f["commit"] == base for f in records["frames"]):
                    if not on_main(base, main):
                        raise SystemExit(f"the previous arm {base[:9]} is not on the first-parent history of {main}")
                    entry["previous_order"] = int(git("rev-list", "--count", "--first-parent", base))
            name = f"f4-cactus-{commit[:9]}-{manifest['source_fingerprint']}"
        else:
            meta = json.loads((sweep / FAMILIES[0] / solver / "metadata.json").read_text())
            name = f"f4-cactus-{comparator}-{build_id(meta)}-{manifest['source_fingerprint']}"
        capsule = records_path.parent / "raw" / f"{name}.tar.xz"
        retired = [records_path.parent / f["capsule"] for f in (replaced if comparator is None else [])]
        if (capsule.exists() or fetch_raw.listed(capsule)) and capsule not in retired:
            raise SystemExit(f"{capsule.name} exists; records are never overwritten")
        staged = stage / name
        stage_sweep(sweep, staged)
        shutil.copy2(freeze / "manifest.json", staged / "hex-freeze-manifest.json")
        if method2:
            shutil.copy2(previous_freeze / "manifest.json", staged / "hex-previous-freeze-manifest.json")
        (staged / "source.manifest").write_text(manifest["source_manifest"])
        packed = stage / capsule.name
        subprocess.run([sys.executable, str(ROOT / "scripts/bench/groebner_comparator_capsule.py"),
                        str(staged), str(packed), *[f"--replace={r}" for r in replace]], check=True)
        found = capsule_leaks(packed, [old for old, _ in pairs])
        if found:
            raise ValueError(f"{capsule.name} contains identifying strings: {found}")
        entry.update(capsule=f"raw/{capsule.name}", capsule_sha256=sha256(packed.read_bytes()))
        if comparator is None:
            records["frames"].append(entry)
            records["frames"].sort(key=lambda f: f["order"])
        else:
            records["comparators"][comparator] = entry
        proposed = stage / records_path.name
        proposed.write_text(json.dumps(records, indent=2) + "\n")
        (stage / "raw").mkdir()
        translated = records.get("translated") or {}
        # The translated record and its calibration anchors read capsules too.
        for value in [*records["frames"], *records["comparators"].values(),
                      *(f["revision"] for f in records["frames"] if f.get("revision")),
                      *([translated] if translated else []),
                      *(a for a in (translated.get("anchors") or {}).values() if "capsule" in a)]:
            source = packed if value is entry else records_path.parent / value["capsule"]
            target = stage / value["capsule"]
            if not target.exists():
                target.symlink_to(fetch_raw.resolve(source).resolve())
        texts = outputs(proposed)  # validates every capsule, the new one included
        if any(old in text for old, _ in pairs for text in [proposed.read_text(), *texts.values()]):
            raise ValueError("a redacted string remains in the published index or figures")
        os.replace(packed, capsule)
        os.replace(proposed, records_path)
        referenced = {value["capsule"] for value in [*records["frames"], *records["comparators"].values()]}
        for old in retired:
            if old != capsule and old.relative_to(records_path.parent).as_posix() not in referenced:
                old.unlink(missing_ok=True)
        for path, text in texts.items():
            (records_path.parent / path.name).write_text(text)
    finally:
        shutil.rmtree(stage, ignore_errors=True)
        lock.close()
    return entry


def check_freeze(manifest: dict, commit: str | None, harness: str):
    """The freeze is `commit`'s measured sources with `harness`'s harness files."""
    if commit is None:
        return
    if manifest["commit"] != commit:
        raise SystemExit(f"the freeze was built at {manifest['commit'][:9]}, not {commit[:9]}")
    for line in manifest["source_manifest"].splitlines():
        meta, path = line.split("\t", 1)
        blob = meta.split()[1]
        owner = harness if any(path == h or path.startswith(h + "/") for h in HARNESS) else commit
        listed = git("ls-tree", owner, "--", path).split()
        if len(listed) < 3 or listed[2] != blob:
            raise SystemExit(f"frozen {path} is neither {commit[:9]}'s nor the harness's")


def capsule_leaks(capsule: Path, extra: list[str] = ()) -> list[str]:
    """Identifying strings anywhere in a capsule: names, link targets, contents."""
    found = set()
    with tarfile.open(capsule) as tar:
        for member in tar.getmembers():
            texts = [member.name, member.linkname, member.uname, member.gname]
            if member.isfile():
                texts.append(tar.extractfile(member).read().decode("utf-8", errors="replace"))
            for text in texts:
                found.update(leaks(text) + [s for s in extra if s in text])
    return sorted(found)


def revise_frame(commit: str, cases: list[str] | None, jobs: int, work: Path, keep: bool) -> int:
    """Freeze a recorded frame's Hex (and, if any input runs its full
    schedule, its previous Hex) with the current harness, re-measure the
    frame's limit-stopped inputs and attach them as the frame's revision."""
    frame = next((f for f in load()["frames"] if f["commit"] == commit), None)
    if frame is None:
        raise SystemExit(f"{commit[:9]} has no frame")
    capsule = Capsule(RECORDS.parent / frame["capsule"])
    original = capsule.json("frame.json")
    cases = sorted(cases or limited_cases(capsule))
    if not cases:
        raise SystemExit(f"{commit[:9]} has no limit-stopped input")
    work = work / f"revision-{commit[:12]}"
    if work.parts[:2] == ("/", "tmp"):
        raise SystemExit("keep measurement work out of /tmp")
    work.mkdir(parents=True, exist_ok=False)
    env = measure_env(work)
    builds = {"freeze": (commit, work / "wt")}
    if any(c not in set(original["coverage"]) for c in cases):
        builds["freeze-previous"] = (original["previous_commit"], work / "wt-previous")
    try:
        trees = {name: checkout(c, t) for name, (c, t) in builds.items()}
        with ThreadPoolExecutor(max_workers=len(trees)) as pool:
            done = {name: pool.submit(freeze_at, tree, work / name, work / f"{name}.log", env)
                    for name, tree in trees.items()}
            freezes = {name: future.result() for name, future in done.items()}
        previous = freezes.get("freeze-previous")
        sweep = measure_revision(frame, work, cases, freezes["freeze"], previous, trees["freeze"], jobs)
        register_revision(sweep, freezes["freeze"], previous, commit)
        render()
    except BaseException:
        print(f"failed; every completed sample is kept in {work}", file=sys.stderr)
        raise
    if not keep:
        for tree in [work / "wt", work / "wt-previous"]:
            if tree.exists() and subprocess.run(["git", "worktree", "remove", "--force", str(tree)],
                                                cwd=ROOT).returncode:
                print(f"could not remove the worktree; left {work} in place", file=sys.stderr)
                return 1
        shutil.rmtree(work)
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    r = sub.add_parser("render", help="regenerate the SVGs and the ratio table")
    r.add_argument("--check", action="store_true", help="fail if a committed output is stale")
    for name in ["add-frame", "add-comparator"]:
        a = sub.add_parser(name, help="measure and register a new frame / static comparator curve")
        if name == "add-comparator":
            a.add_argument("comparator", choices=STATIC)
        a.add_argument("--commit", default="origin/main")
        a.add_argument("--main", default="origin/main", help="branch whose first-parent history frames follow")
        a.add_argument("--pr", type=int)
        a.add_argument("--jobs", type=int, default=JOBS if name == "add-frame" else 10,
                       help="concurrent campaigns, each on its own leased CPU (per input for a frame, "
                            "per family for a comparator)")
        a.add_argument("--work", type=Path, default=WORK)
        a.add_argument("--keep", action="store_true", help="keep the worktrees and work directory")
        if name == "add-frame":
            a.add_argument("--previous-freeze", type=Path,
                           help="reuse a freeze of the previous frame's commit (checked against its record)")
            a.add_argument("--supersede", action="store_true", help="replace the frame already recorded here")
            a.add_argument("--note", help="note shown with the frame in the ratio table")
            a.add_argument("--parent", action="store_true",
                           help="time the commit's first parent as the previous arm, isolating one PR")
            a.add_argument("--rebuilt-previous", action="store_true",
                           help="accept a rebuild of the previous frame's commit whose recorded executable is gone "
                                "(a host change); the chained ratio restarts from this frame")
            a.add_argument("--host", help="describe the measuring machine in frame.json, never by its name")
            a.add_argument("--corpus", choices=sorted(corpora()), default=DEFAULT_CORPUS,
                           help=f"fixed corpus to measure (default {DEFAULT_CORPUS})")
    g = sub.add_parser("register", help="pack an already-measured sweep directory")
    g.add_argument("sweep", type=Path)
    g.add_argument("freeze", type=Path)
    g.add_argument("--commit", required=True)
    g.add_argument("--main", default="origin/main")
    g.add_argument("--pr", type=int)
    g.add_argument("--comparator", choices=STATIC)
    g.add_argument("--harness", help="commit whose harness measured the sweep (default HEAD)")
    g.add_argument("--note")
    g.add_argument("--replace", action="append", default=[], metavar="OLD=NEW",
                   help="redact an identifying string of the measuring host")
    g.add_argument("--previous-freeze", type=Path, help="freeze of a method-2 frame's previous arm")
    g.add_argument("--supersede", action="store_true", help="replace the frame already recorded here")
    v = sub.add_parser("revise-frame", help="re-measure a frame's limit-stopped inputs under the current limits")
    v.add_argument("commit")
    v.add_argument("--cases", nargs="+", help="inputs to re-measure (default: every limit-stopped input)")
    v.add_argument("--jobs", type=int, default=JOBS)
    v.add_argument("--work", type=Path, default=WORK)
    v.add_argument("--keep", action="store_true", help="keep the worktrees and work directory")
    args = parser.parse_args(argv)
    if args.command == "render":
        return render(args.check)
    if args.command == "revise-frame":
        return revise_frame(git("rev-parse", args.commit), args.cases, args.jobs, args.work.resolve(), args.keep)
    if args.command == "register":
        register(args.sweep.resolve(), args.freeze.resolve(), args.commit, args.pr, args.comparator,
                 args.harness or git("rev-parse", "HEAD"), args.note, args.replace, args.main,
                 previous_freeze=args.previous_freeze and args.previous_freeze.resolve(), supersede=args.supersede)
        return render()
    commit = git("rev-parse", args.commit)
    comparator = getattr(args, "comparator", None)
    if comparator is None:
        if not on_main(commit, args.main):
            raise SystemExit(f"{commit[:9]} is not on the first-parent history of {args.main}")
        if any(f["commit"] == commit for f in json.loads(RECORDS.read_text())["frames"]) and not args.supersede:
            raise SystemExit(f"{commit[:9]} already has a frame")
        if (args.pr or pr_number(last_change(commit)[1])) is None:
            raise SystemExit("no PR number in the commit subject; pass --pr")
        if args.rebuilt_previous and args.parent:
            raise SystemExit("--rebuilt-previous and --parent exclude each other")
        previous = previous_frame(commit)
        if args.previous_freeze is None and not args.parent and (found := stored_freeze(previous)):
            print(f"previous arm: the kept freeze {found}", file=sys.stderr)
            args.previous_freeze = found
    work = args.work.resolve() / f"{comparator or 'frame'}-{commit[:12]}"
    if work.parts[:2] == ("/", "tmp"):
        raise SystemExit("keep measurement work out of /tmp")
    work.mkdir(parents=True, exist_ok=False)
    try:
        if comparator is None:
            sweep, freeze, before = measure_frame(commit, work, previous, args.jobs,
                                                  args.previous_freeze and args.previous_freeze.resolve(),
                                                  base=git("rev-parse", f"{commit}^1") if args.parent else None,
                                                  host=args.host, corpus_name=args.corpus,
                                                  rebuilt_previous=args.rebuilt_previous)
            register(sweep, freeze, commit, args.pr, None, git("rev-parse", "HEAD"), args.note, main=args.main,
                     previous_freeze=before, supersede=args.supersede)
            keep_freeze(freeze, commit)
        else:
            sweep, freeze, _ = measure(commit, work, comparator, args.jobs)
            register(sweep, freeze, commit, args.pr, comparator, git("rev-parse", "HEAD"), main=args.main)
        render()
    except BaseException:
        print(f"failed; every completed sample is kept in {work}", file=sys.stderr)
        raise
    if not args.keep:
        for tree in [work / "wt", work / "wt-previous"]:
            if not tree.exists():
                continue
            removed = subprocess.run(["git", "worktree", "remove", "--force", str(tree)], cwd=ROOT)
            if removed.returncode:
                print(f"could not remove the worktree; left {work} in place", file=sys.stderr)
                return 1
        shutil.rmtree(work)
    return 0


if __name__ == "__main__":
    sys.exit(main())
