#!/usr/bin/env python3
"""Animated cactus plot of HexGroebner F4 against its comparators.

The figure is the F4 progress view of `GOAL.md` ("Progress reporting"). It
plots, for every solver, the number of fixed-corpus inputs solved (x) against
the per-input whole-process time (y, log scale): the k-th point of a curve is
the solver's k-th fastest solved input. Default msolve (signature-based F4)
is the bold target. Plain-F4 msolve, Groebner.jl, Giac and Singular are
static. Hex's curve animates through `main`'s history, one frame per merged
performance PR. Each frame is labelled with its commit, PR number and the
family-balanced Hex/default-msolve ratio. The animation is one
self-contained SVG animated with SMIL (no JavaScript), built the same way as
`kim-em/lean-zip-benchmark`'s `pareto_history.py`.

Outputs, all regenerated from the committed records:

    reports/bench-results/hexgroebner-cactus-history.svg  animated history
    reports/bench-results/hexgroebner-cactus.svg          latest frame, static
    reports/bench-results/hexgroebner-cactus.md           per-family ratio tables

Records. `reports/bench-results/hexgroebner-cactus.json` lists the committed
comparator-sweep capsules (`groebner_comparator_capsule.py` output under
`reports/bench-results/raw/`) that the figure is drawn from, with each
capsule's SHA-256. A frame is one whole-corpus campaign of Hex at one `main`
commit against default msolve, run by `groebner_comparator_sweep.sh` under the
corpus protocol (single thread, adjacent AB/BA, 300 s, every completed run
retained), one campaign per corpus family. Its ratio uses only that
campaign's matched pairs. The static curves are the comparator arms of their
own campaigns; the target curve is the default-msolve arm of the latest
frame. Every figure carries, visibly and in its `<metadata>` element, the
capsules and the Hex source fingerprints (`groebner_measure.FAMILY`) it was
rendered from (SPEC/benchmarking.md §Figure freshness). Rendering verifies
each capsule's SHA-256, the corpus suite hash, the complete two-block
schedule of every case, the solver identity and executables, and
cross-checks every recomputed per-family ratio and solved count against the
campaign's own `analysis.json`. It refuses to write output containing this
host's name, home path or login name.

Adding a frame after a merged performance PR (run from an up-to-date checkout
of `main`, on the measurement host, with the comparators of
`groebner_comparators_install.sh` installed):

    git fetch origin && python3 scripts/bench/groebner_cactus.py add-frame

This measures `origin/main` (or `--commit REV`, which must be on its
first-parent history): it creates a worktree under `~/hex-cactus-work/`
(never /tmp), freezes Hex with `groebner_freeze.py`, runs one default-msolve
campaign per corpus family concurrently (`--jobs`, default 10), packs the
capsule, appends the frame (its PR is the one that last changed Hex's measured
sources at or before REV, read from that commit's subject; else `--pr N` is
required), re-renders the figures and removes the worktree. If anything
fails, the work directory and every completed sample are kept and the record
index is left untouched. Commit the new capsule, `hexgroebner-cactus.json` and
the regenerated outputs. When a comparator version changes, rerun its static
curve the same way (it is paired with the Hex of `--commit`):

    python3 scripts/bench/groebner_cactus.py add-comparator giac

Excluding a frame from the animation. A frame entry may carry
`"excluded": "<reason>"`: its capsule stays committed and validated, its row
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
import subprocess
import sys
import tarfile
import tempfile
from concurrent.futures import ThreadPoolExecutor
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "reports/bench-results"
RECORDS = RESULTS / "hexgroebner-cactus.json"
OUTPUTS = {"history": "hexgroebner-cactus-history.svg", "latest": "hexgroebner-cactus.svg",
           "table": "hexgroebner-cactus.md"}
CORPUS = RESULTS / "raw/f4-fixed-corpus-v2.tar.xz"
SUITE_SHA256 = "6c31fbb932b207c8ed965d12ab7c8b352adda94ccda40d7601f7c9870f689463"
WORK = Path.home() / "hex-cactus-work"
HARNESS = ["scripts/bench", "scripts/oracle", "scripts/ci/check_groebner_initialization.py"]

FAMILIES = ["cyclic", "kat", "eco", "noon", "reimer", "minrank", "sparse-structured",
            "dense-quadratic", "triangular", "positive-dimensional"]
CASES = 90
PER_FAMILY = 9
TIMEOUT = 300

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
}
STATIC = ["msolve-f4", "groebnerjl", "giac", "singular"]
# campaign identity: harness comparator name and msolve signature policy
IDENTITY = {"msolve": ("msolve", None), "msolve-f4": ("msolve", 0), "groebnerjl": ("groebnerjl", None),
            "giac": ("giac", None), "singular": ("singular", None)}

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
    home = Path.home()
    return sorted({s for s in [str(home), str(home.resolve()), getpass.getuser(), os.uname().nodename]
                   if s and len(s) > 2})


def leaks(text: str) -> list[str]:
    return [s for s in identifying_strings() if s in text]


class Capsule:
    """Read-only view of a committed comparator-sweep capsule."""

    def __init__(self, path: Path, digest: str | None = None):
        data = path.read_bytes()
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


def campaign(capsule: Capsule, name: str, solver: str) -> dict:
    """Per-case observations of one campaign spread over the family directories.

    `solver` is the expected arm-B solver (an IDENTITY key). Returns
    {cases: {case: {family, A: [seconds or None per block], B: [...]}}, ...}.
    Every case must have all four schedule slots. A process that did not
    finish with status `ok` is unsolved (timeouts, failures and output-limit
    stops alike) and gets no time."""
    where = capsule.path.name
    cases, metas, analyses = {}, {}, {}
    expected = IDENTITY[solver]
    for family in FAMILIES:
        relative = f"{family}/{name}/metadata.json"
        if not capsule.has(relative):
            raise ValueError(f"{where}: missing campaign {relative}")
        meta = capsule.json(relative)
        if meta.get("campaign_status") != "completed" or not meta.get("source_unchanged"):
            raise ValueError(f"{where}: {family}/{name} is not a completed, unchanged campaign")
        if (meta["suite_sha256"] != SUITE_SHA256 or meta["threads"] != 1
                or meta.get("timeout_seconds") != TIMEOUT or meta.get("corpus_split", "primary") != "primary"):
            raise ValueError(f"{where}: {family}/{name} is not the single-thread fixed-corpus protocol")
        identity = (meta["comparator"], (meta.get("comparator_options") or {}).get("msolve_signature_f4"))
        if identity != expected:
            raise ValueError(f"{where}: {family}/{name} measured {identity}, not {solver}")
        if (meta.get("sampled") or meta["binary_sha256"] != meta.get("binary_sha256_after")
                or meta["binary_sha256"]["A"] != meta["manifest_binary_sha256"]["compute"]
                or (expected[0] == "msolve" and meta.get("msolve_mode") != 2)):
            raise ValueError(f"{where}: {family}/{name} does not time the frozen deterministic executables")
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
            entry = cases.setdefault(sample["case"], dict(family=family, A=[None, None], B=[None, None],
                                                         equal=[False, False], slots=set()))
            slot = (sample["arm"], sample["block"])
            if slot in entry["slots"]:
                raise ValueError(f"{where}: duplicate sample {sample['case']} {slot}")
            entry["slots"].add(slot)
            entry[sample["arm"]][sample["block"]] = sample["wall_nanos"] / 1e9 if sample["status"] == "ok" else None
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
    hexes = {(m["source_fingerprint"], m["manifest_binary_sha256"]["compute"], m["binary_sha256"]["A"])
             for m in metas.values()}
    builds = {build_id(m) for m in metas.values()}
    if len(hexes) != 1 or len(builds) != 1:
        raise ValueError(f"{where}: families of {name} measured different executables")
    fingerprint, compute, _ = hexes.pop()
    return dict(cases=cases, metas=metas, analyses=analyses, fingerprint=fingerprint,
                compute_sha256=compute, build=builds.pop())


def build_id(meta: dict) -> str:
    """Identity of the comparator executable: binary plus loaded engine libraries."""
    provenance = meta.get("comparator_provenance") or {}
    libraries = provenance.get("shared_libraries") or {}
    value = dict(binary=meta["binary_sha256"]["B"], engine=meta.get("msolve_engine_sha256"),
                 libraries=sorted(libraries.values()), **{k: provenance.get(k) for k in
                                                          ["manifest_sha256", "sysimage_sha256", "driver_sha256"]})
    return sha256(json.dumps(value, sort_keys=True).encode())[:12]


def solved(entry: dict, arm: str) -> bool:
    return all(t is not None for t in entry[arm])


def solved_times(cases: dict, arm: str) -> list[float]:
    """Median time of every input solved in both blocks, fastest first."""
    return sorted(sum(e[arm]) / 2 for e in cases.values() if solved(e, arm))


def ratios(cases: dict) -> dict:
    """Family-balanced Hex/comparator geometric mean over jointly solved pairs."""
    per_family = {}
    for family in FAMILIES:
        members = {case: e for case, e in cases.items() if e["family"] == family}
        values = [e["A"][block] / e["B"][block] for e in members.values() for block in (0, 1)
                  if e["A"][block] is not None and e["B"][block] is not None]
        per_family[family] = dict(
            ratio=geomean(values) if values else None, pairs=len(values),
            solved=[sum(solved(e, arm) for e in members.values()) for arm in "AB"],
            lost=sorted(case for case, e in members.items() if solved(e, "B") and not solved(e, "A")))
    present = [v["ratio"] for v in per_family.values() if v["ratio"] is not None]
    return dict(per_family=per_family,
                balanced=geomean(present) if len(present) == len(FAMILIES) else None)


def check_analysis(data: dict, result: dict, where: str):
    for family, analysis in data["analyses"].items():
        mine, theirs = result["per_family"][family]["ratio"], analysis["per_family"].get(family)
        if (mine is None) != (theirs is None) or (mine is not None and not math.isclose(mine, theirs, rel_tol=1e-9)):
            raise ValueError(f"{where}: recomputed {family} ratio {mine} differs from analysis {theirs}")
        counts = analysis.get("solved_cases")
        if counts is not None and [counts["A"], counts["B"]] != result["per_family"][family]["solved"]:
            raise ValueError(f"{where}: recomputed {family} solved counts differ from analysis")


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
        result = ratios(data["cases"])
        check_analysis(data, result, entry["capsule"])
        return data, result

    frames = []
    for entry in records["frames"]:
        data, result = series(entry, "msolve")
        frames.append(dict(entry, hex=solved_times(data["cases"], "A"), msolve=solved_times(data["cases"], "B"),
                           result=result, fingerprint=data["fingerprint"], compute_sha256=data["compute_sha256"],
                           msolve_build=data["build"]))
    if not frames:
        raise ValueError("no frames recorded")
    frames.sort(key=lambda f: f["order"])
    if len({f["order"] for f in frames}) != len(frames):
        raise ValueError("two frames share a first-parent position")
    for f in frames:
        if "excluded" in f and not (isinstance(f["excluded"], str) and f["excluded"].strip()):
            raise ValueError(f"{f['commit'][:9]}: an excluded frame needs a reason")
    if frames[-1].get("excluded"):
        raise ValueError("the latest frame cannot be excluded from the animation")
    statics = {}
    for key in STATIC:
        entry = records["comparators"][key]
        data, result = series(entry, key)
        statics[key] = dict(entry, times=solved_times(data["cases"], "B"), result=result,
                            fingerprint=data["fingerprint"], build=data["build"])
    return dict(frames=frames, statics=statics, capsules={k: c.digest for k, c in sorted(cache.items())})


# --------------------------------------------------------------------------
# rendering

def ticker(frame, index, count):
    ratio = frame["result"]["balanced"]
    shown = f"{ratio:.2f}×" if ratio is not None else "n/a"
    pr = f"#{frame['pr']}" if frame.get("pr") else "no PR"
    return (f"{frame['date']} · {frame['commit'][:9]} · {pr} · frame {index + 1}/{count} · "
            f"Hex/msolve {shown} · solved {len(frame['hex'])}/{CASES}")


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
    names |= {s["capsule"] for s in data["statics"].values()}
    return {k: v for k, v in data["capsules"].items() if k in names}


def metadata(data, frames) -> str:
    value = dict(
        frames=[dict(commit=f["commit"], pr=f.get("pr"), fingerprint=f["fingerprint"],
                     compute_sha256=f["compute_sha256"], capsule=f["capsule"], campaign=f["campaign"],
                     family_balanced=f["result"]["balanced"], solved=len(f["hex"]))
                for f in frames],
        target=dict(solver="msolve", capsule=data["frames"][-1]["capsule"], campaign="msolve",
                    build=data["frames"][-1]["msolve_build"]),
        comparators={k: dict(capsule=v["capsule"], campaign=v["campaign"], build=v["build"],
                             paired_fingerprint=v["fingerprint"]) for k, v in data["statics"].items()},
        capsule_sha256=used(data, frames), suite_sha256=SUITE_SHA256)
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
    every = [t for c in curves.values() for t in c] + [t for f in frames for t in f["hex"]]
    floor = min(every, default=0.01)
    lo = max(t for t in snaps(floor) if t <= floor)
    hi = 2 * TIMEOUT
    lines = provenance(data, frames)
    pw, ph = SVG_W - ML - MR, PH
    bottom = MT + ph
    H = bottom + 86 + 11 * len(lines)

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
               f'inputs solved (of {CASES}; both AB/BA blocks within {TIMEOUT:g} s)</text>')
    out.append(f'<text transform="translate(20 {MT+ph/2:.0f}) rotate(-90)" text-anchor="middle" '
               f'font-size="15" fill="#191919">per-input wall time (s, log; mean of the two blocks)</text>')
    out.append(f'<text x="{ML+12}" y="{MT+60}" font-size="14" fill="#666666">'
               f'→ further right and lower is better</text>')

    def endpoint(times, colour, r=4):
        if not times:
            return ""
        return (f'<circle cx="{sx(len(times)):.1f}" cy="{sy(times[-1]):.1f}" r="{r}" fill="{colour}" '
                f'stroke="#ffffff" stroke-width="2"/>')

    for key in STATIC:
        if curves[key]:
            out.append(f'<path d="{path(curves[key])}" fill="none" stroke="{SOLVERS[key][1]}" '
                       f'stroke-width="2" stroke-linejoin="round" opacity="0.9"/>')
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
    for j, key in enumerate(["hex", "msolve"] + STATIC):
        label, colour = SOLVERS[key]
        y = ly + j * 40
        width = {"hex": 3, "msolve": 4.5}.get(key, 2)
        out.append(f'<line x1="{lx}" x2="{lx+22}" y1="{y-4}" y2="{y-4}" stroke="{colour}" stroke-width="{width}"/>')
        bold = ' font-weight="bold"' if key in ("hex", "msolve") else ""
        out.append(f'<text x="{lx+28}" y="{y}"{bold}>{escape(label)}</text>')
        if key != "hex":
            extra = "sig. F4 · " if key == "msolve" else ""
            out.append(f'<text x="{lx+28}" y="{y+16}" fill="#666666" font-size="12">'
                       f'{extra}solved {len(curves[key])}/{CASES}</text>')
    out.append("</g>")
    for i, f in enumerate(frames):
        text = f"solved {len(f['hex'])}/{CASES}"
        if N == 1:
            out.append(f'<text x="{lx+28}" y="{ly+16}" fill="#666666" font-size="12">{text}</text>')
        else:
            out.append(f'<text x="{lx+28}" y="{ly+16}" fill="#666666" font-size="12" opacity="{int(i == N - 1)}">{text}'
                       f'{discrete(*timeline(i, N))}</text>')
    if N > 1:
        out.append(f'<text x="{lx}" y="{ly+6*40}" font-size="11.5" fill="#666666">faint blue: earlier</text>')
        out.append(f'<text x="{lx}" y="{ly+6*40+15}" font-size="11.5" fill="#666666">Hex frames</text>')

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
             "Hex/msolve: family-balanced geometric mean of matched Hex/default-msolve whole-process "
             "ratios on jointly solved pairs (>1: Hex slower)."]
    for j, note in enumerate(notes):
        out.append(f'<text x="{ML}" y="{bottom+58+14*j}" font-size="10.5" fill="#666666">{escape(note)}</text>')
    for j, line in enumerate(lines):
        out.append(f'<text x="{ML}" y="{bottom+90+11*j}" font-size="9" fill="#777777">{escape(line)}</text>')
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


def animated(frames: list[dict]) -> list[dict]:
    """The frames the history animates: every frame not marked `excluded`."""
    return [f for f in frames if not f.get("excluded")]


def build_table(data) -> str:
    frames, latest = data["frames"], data["frames"][-1]
    shown = {id(f): k + 1 for k, f in enumerate(animated(frames))}
    lines = ["# HexGroebner F4 cactus plot: per-family ratios", "",
             "Generated by `scripts/bench/groebner_cactus.py render` from "
             "[`hexgroebner-cactus.json`](hexgroebner-cactus.json); do not edit by hand.", "",
             "![HexGroebner F4 cactus history](hexgroebner-cactus-history.svg)", "",
             "Each frame is one whole-corpus campaign of Hex at a `main` commit, paired "
             "adjacently (AB then BA) with default msolve (signature-based F4) on the "
             f"{CASES}-system primary split of `f4-fixed-corpus-v2`, one thread, {TIMEOUT} s per "
             "process. Ratios are Hex/msolve whole-process wall time on jointly solved "
             "pairs: the geometric mean within each family across fields, then over the "
             "ten families with equal weight. Above 1 means Hex is slower. Solved counts "
             "are inputs solved in both blocks; a jointly solved ratio does not offset a "
             "coverage loss, so a family where msolve solves an input that Hex does not "
             "loses whatever its ratio.", "",
             f"## Latest frame: `{latest['commit'][:9]}`"
             + (f" (#{latest['pr']})" if latest.get("pr") else ""), "",
             "![HexGroebner F4 cactus plot, latest frame](hexgroebner-cactus.svg)", "",
             "| Family | Hex/msolve | Pairs | Solved Hex/msolve | Status |",
             "|---|---:|---:|---|---|"]
    for family in FAMILIES:
        r = latest["result"]["per_family"][family]
        a, b = r["solved"]
        lines.append(f"| {family} | {fmt(r['ratio'], 3)} | {r['pairs']} | {a}/{b} | {status(r)} |")
    lines += [f"| **family-balanced** | **{fmt(latest['result']['balanced'], 3)}** | | "
              f"**{len(latest['hex'])}/{len(latest['msolve'])}** | |", "",
              "## History", "",
              "Hex/msolve by family; each frame's msolve arm is its own adjacent campaign. "
              "Animation gives the frame's position in the animated history; an excluded frame "
              "keeps its records and row here, and the reason is under Notes.", "",
              "| Frame | Animation | Commit | PR | Date | Fingerprint | Solved | Balanced | "
              + " | ".join(FAMILIES) + " |",
              "|---:|---:|---|---|---|---|---:|---:|" + "---:|" * len(FAMILIES)]
    for i, f in enumerate(frames):
        cells = [fmt(f["result"]["per_family"][fam]["ratio"]) for fam in FAMILIES]
        pr = f"#{f['pr']}" if f.get("pr") else ""
        lines.append(f"| {i + 1} | {shown.get(id(f), 'excluded')} | `{f['commit'][:9]}` | {pr} | {f['date']} | `{f['fingerprint']}` | "
                     f"{len(f['hex'])} | {fmt(f['result']['balanced'], 3)} | " + " | ".join(cells) + " |")
    lines += ["", "## Curves", "",
              "| Solver | Campaign | Solved | Executable id | Capsule | Paired Hex fingerprint |",
              "|---|---|---:|---|---|---|",
              f"| {SOLVERS['msolve'][0]} (target) | `msolve`, latest frame | {len(latest['msolve'])} | "
              f"`{latest['msolve_build']}` | [`{Path(latest['capsule']).name}`]({latest['capsule']}) | "
              f"`{latest['fingerprint']}` |"]
    for key in STATIC:
        s = data["statics"][key]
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
    if sorted(out) != sorted(FAMILIES) or sum(map(len, out.values())) != CASES:
        raise ValueError("suite is not the fixed 90-system primary split")
    return out


def corpus(work: Path) -> Path:
    suite = work / "corpus/f4-fixed-corpus-v2/suite.json"
    if not suite.exists():
        (work / "corpus").mkdir(parents=True, exist_ok=True)
        subprocess.run(["tar", "-xJf", str(CORPUS), "-C", str(work / "corpus")], check=True)
    if sha256(suite.read_bytes()) != SUITE_SHA256:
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


def measure(commit: str, work: Path, solver: str, jobs: int) -> tuple[Path, Path, Path]:
    """Freeze Hex at `commit` and run one campaign per family; return (sweep, freeze, worktree)."""
    head = git("rev-parse", "HEAD")
    tree = work / "wt"
    git("worktree", "add", "--detach", str(tree), commit)
    if commit != head:
        git("checkout", "--no-overlay", head, "--", *HARNESS, cwd=tree)
    packages = ROOT / ".lake/packages"
    if packages.is_dir() and all((ROOT / f).read_bytes() == (tree / f).read_bytes()
                                 for f in ["lake-manifest.json", "lean-toolchain"]):
        (tree / ".lake").mkdir(exist_ok=True)
        (tree / ".lake/packages").symlink_to(packages.resolve(), target_is_directory=True)
    cmp = comparator_env()
    (work / "tmp").mkdir(exist_ok=True)
    env = dict(os.environ, TMPDIR=str(work / "tmp"), PATH=cmp["HEX_CMP_CCWRAP"] + os.pathsep + os.environ["PATH"],
               HEX_CMP_ENV=cmp["HEX_CMP_ENV"], THREADS="1", SPLIT="primary", CONCURRENT="0")
    suite = corpus(work)
    freeze = work / "freeze"
    with (work / "freeze.log").open("w") as log:
        subprocess.run(["lake", "build", "hexgroebner_compute"], cwd=tree, env=env, check=True,
                       stdout=log, stderr=subprocess.STDOUT)  # fetch packages before the frozen build
        subprocess.run([sys.executable, "scripts/bench/groebner_freeze.py", str(freeze),
                        "--compiler-input", str(Path(cmp["HEX_CMP_CCWRAP"]) / "cc")],
                       cwd=tree, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
    sweep = work / "sweep"
    sweep.mkdir()
    families = family_cases(suite)

    def run(family):
        with (sweep / f"{family}.out").open("w") as log:
            return subprocess.run(["scripts/bench/groebner_comparator_sweep.sh", str(freeze), str(suite),
                                   str(sweep / family), solver], cwd=tree,
                                  env=dict(env, CASES=",".join(families[family])), stdout=log, stderr=subprocess.STDOUT)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for family, result in zip(families, pool.map(run, families)):
            # A complete campaign exits nonzero after timeouts; completeness is
            # judged from its metadata when the capsule is validated.
            print(f"{family}: exit {result.returncode}", file=sys.stderr)
    return sweep, freeze, tree


def register(sweep: Path, freeze: Path, commit: str, pr: int | None, comparator: str | None, harness: str,
             note: str | None = None, replace: list[str] = (), main: str = "origin/main",
             records_path: Path = RECORDS) -> dict:
    """Pack a measured sweep as a capsule and enter it in the record index.

    The sweep directory is left untouched (a staging copy is packed). Nothing
    is published unless the capsule validates, is bound to `freeze`, and the
    proposed index renders; publication holds a lock on the index."""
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
    for family in FAMILIES:
        meta = json.loads((sweep / family / solver / "metadata.json").read_text())
        if (meta["source_fingerprint"] != manifest["source_fingerprint"]
                or meta["manifest_binary_sha256"] != manifest["binary_sha256"]):
            raise SystemExit(f"{family}/{solver} was not measured with {freeze}")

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
            if any(f["commit"] == commit for f in records["frames"]):
                raise SystemExit(f"{commit[:9]} already has a frame")
            source, subject = last_change(commit)
            subject = redact(subject)
            pr = pr or pr_number(subject)
            if pr is None:
                raise SystemExit(f"no PR number in {subject!r}; pass --pr")
            entry.update(commit=commit, pr=pr, pr_commit=source, subject=subject,
                         date=git("log", "-1", "--format=%cs", commit),
                         order=int(git("rev-list", "--count", "--first-parent", commit)))
            name = f"f4-cactus-{commit[:9]}-{manifest['source_fingerprint']}"
        else:
            meta = json.loads((sweep / FAMILIES[0] / solver / "metadata.json").read_text())
            name = f"f4-cactus-{comparator}-{build_id(meta)}-{manifest['source_fingerprint']}"
        capsule = records_path.parent / "raw" / f"{name}.tar.xz"
        if capsule.exists():
            raise SystemExit(f"{capsule.name} exists; records are never overwritten")
        staged = stage / name
        shutil.copytree(sweep, staged)
        shutil.copy2(freeze / "manifest.json", staged / "hex-freeze-manifest.json")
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
        for value in [*records["frames"], *records["comparators"].values()]:
            source = packed if value is entry else records_path.parent / value["capsule"]
            target = stage / value["capsule"]
            if not target.exists():
                target.symlink_to(source.resolve())
        texts = outputs(proposed)  # validates every capsule, the new one included
        if any(old in text for old, _ in pairs for text in [proposed.read_text(), *texts.values()]):
            raise ValueError("a redacted string remains in the published index or figures")
        os.replace(packed, capsule)
        os.replace(proposed, records_path)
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
        a.add_argument("--jobs", type=int, default=10, help="concurrent family campaigns")
        a.add_argument("--work", type=Path, default=WORK)
        a.add_argument("--keep", action="store_true", help="keep the worktree and work directory")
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
    args = parser.parse_args(argv)
    if args.command == "render":
        return render(args.check)
    if args.command == "register":
        register(args.sweep.resolve(), args.freeze.resolve(), args.commit, args.pr, args.comparator,
                 args.harness or git("rev-parse", "HEAD"), args.note, args.replace, args.main)
        return render()
    commit = git("rev-parse", args.commit)
    comparator = getattr(args, "comparator", None)
    if comparator is None:
        if not on_main(commit, args.main):
            raise SystemExit(f"{commit[:9]} is not on the first-parent history of {args.main}")
        if any(f["commit"] == commit for f in json.loads(RECORDS.read_text())["frames"]):
            raise SystemExit(f"{commit[:9]} already has a frame")
        if (args.pr or pr_number(last_change(commit)[1])) is None:
            raise SystemExit("no PR number in the commit subject; pass --pr")
    work = args.work.resolve() / f"{comparator or 'frame'}-{commit[:12]}"
    if work.parts[:2] == ("/", "tmp"):
        raise SystemExit("keep measurement work out of /tmp")
    work.mkdir(parents=True, exist_ok=False)
    try:
        sweep, freeze, _ = measure(commit, work, comparator or "msolve", args.jobs)
        register(sweep, freeze, commit, args.pr, comparator, git("rev-parse", "HEAD"), main=args.main)
        render()
    except BaseException:
        print(f"failed; every completed sample is kept in {work}", file=sys.stderr)
        raise
    if not args.keep:
        removed = subprocess.run(["git", "worktree", "remove", "--force", str(work / "wt")], cwd=ROOT)
        if removed.returncode:
            print(f"could not remove the worktree; left {work} in place", file=sys.stderr)
            return 1
        shutil.rmtree(work)
    return 0


if __name__ == "__main__":
    sys.exit(main())
