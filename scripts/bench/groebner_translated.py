#!/usr/bin/env python3
"""Magma and Maple on the cactus: times measured elsewhere, extrapolated to this host.

CAPTION states how the figures and the table describe these numbers.

Magma and Maple are proprietary and are not installed on the measurement host.
A collaborator ran `kim-em/groebner-bench-kit` on his own machine: Magma,
Maple and the kit's pinned open-source solvers on the fixed 90-system corpus,
using the corpus protocol (one thread, 300 s, two blocks with the arm order
reversed, every completed process retained, each basis checked against the
reference hash). Four of the kit's solvers also run here, with the same
versions: default msolve, plain-F4 msolve, Giac and Groebner.jl. Comparing
their times on the two hosts calibrates a host model, and that model
extrapolates the Magma and Maple times to comparable times on this host. The
curves are estimates.

Inputs stopped by the kit's output-file limit. The kit caps every output file
at 256 MiB. On a few large inputs Magma or Maple had already returned the
basis when that limit stopped the process while it was writing the basis
(Magma: SIGXFSZ, status `output_limit`; Maple: `fprintf` fails with "file I/O
error", status `solver_error`). Such an input counts as solved. Its time is
the process's elapsed time when it was stopped, a lower bound on the time to
write the whole basis (median over blocks). `derivation.json` lists every
such value under `extrapolated`, with its rule.

Host model (affine, fitted by least squares in log space):

    t_there = k * t_here + d

`k` is the relative compute speed, and `d` is a fixed per-process start-up
excess of the other machine. Native solvers share `d`; Groebner.jl, whose
start-up loads a Julia sysimage, gets its own `d`. A purely multiplicative
factor does not fit. On the collaborator's host, compute-bound inputs ran at
k ~ 1.0, while every native process paid ~13 ms of extra start-up, so a
multiplicative factor would carry that start-up excess into every short
input. Magma and Maple are native processes, so they are extrapolated with the
native `d`: t_here = (t_there - d) / k. The fit is a fixed grid (k by 0.005,
d by 0.5 ms, the Groebner.jl d by 10 ms), so it is exactly reproducible.

Records:

- The capsule `reports/bench-results/raw/f4-magma-maple-<run>-<digest>.tar.xz`
  (owner 0/0, mtime 0) holds the collaborator's scrubbed per-process samples
  (`samples.jsonl`), the host description (`host.json`: CPU model, logical
  CPUs, RAM and OS only), the solver versions and protocol (`versions.json`),
  and the derivation (`derivation.json`: fitted model, residuals, validation).
- The `translated` entry of `hexgroebner-cactus.json` names that capsule and
  the anchors on this host: a committed campaign arm for each shared solver.

`groebner_cactus.py render` re-derives the model from the capsule and the
anchors, checks it against `derivation.json` and the record, and draws each
system as a dashed curve. Each frame's Hex/Magma and Hex/Maple ratio pairs
that frame's Hex medians with the extrapolated times, per input,
on inputs both solve, by geometric mean within each family and then with
equal weight over the ten families.

    python3 scripts/bench/groebner_translated.py build RUN_DIR [--register]

`build` packs RUN_DIR (an unpacked `runs/run-*` directory of the kit's
results) into the capsule, writes the derivation, and prints the record
entry. With `--register` it also writes the entry into the record index and
re-renders. It reads only JSON from RUN_DIR and never executes anything from it.
"""
from __future__ import annotations

import argparse
import io
import json
import math
import re
import statistics
import sys
import tarfile
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench import groebner_cactus as cactus  # noqa: E402

FORMAT = 1
SHARED = ["msolve", "msolve-f4", "giac", "groebnerjl"]
STARTUP_OWN = {"groebnerjl"}  # solvers with their own start-up excess
SYSTEMS = {"magma": "Magma", "maple-fgb": "Maple (FGb)"}
ANCHORS = {
    "msolve": dict(capsule="raw/hexgroebner-route-campaign-11844f00a-4ac7cd55ab85.tar.xz", arm="B"),
    "msolve-f4": dict(capsule="raw/hexgroebner-route-campaign-11844f00a-4ac7cd55ab85.tar.xz", arm="M"),
    "giac": dict(comparator="giac"),
    "groebnerjl": dict(comparator="groebnerjl"),
}
K_GRID = [0.8 + 0.005 * i for i in range(121)]
D_GRID = [0.0005 * j for j in range(61)]
D_OWN_GRID = [0.01 * j for j in range(41)]
SAMPLE_KEYS = ["case", "family", "p", "arm", "block", "status", "wall_nanos", "basis_check",
               "internal_real_seconds", "error"]
CAPTION = ("Maple and Magma numbers were measured on a collaborator's machine, and extrapolated to "
           "comparable numbers here, based on comparison with the other systems.")
CAPPED = "elapsed time when the kit's 256 MiB output-file limit stopped the write of a computed basis (lower bound)"


def capped(sample: dict) -> bool:
    """A Magma or Maple process stopped by the output-file limit after computing the basis."""
    return sample["status"] == "output_limit" or (
        sample["status"] == "solver_error" and "file I/O error" in (sample.get("error") or ""))


# --------------------------------------------------------------------------
# packing the collaborator's run

def scrub(run: Path) -> dict[str, bytes]:
    """The capsule's files: only timing, status and the host's CPU, cores, RAM and OS."""
    meta = json.loads((run / "run.json").read_text())
    host = meta.get("host") or json.loads((run / "host.json").read_text())
    samples = [json.loads(line) for line in (run / "samples.jsonl").read_text().splitlines() if line.strip()]
    if meta.get("corpus_suite_sha256") != cactus.SUITE_SHA256:
        raise ValueError("the run did not use the pinned corpus suite")
    prov = meta.get("provenance", {})
    versions = dict(
        kit=meta.get("kit"), run_id=meta["run_id"], corpus=meta.get("corpus"),
        corpus_suite_sha256=meta["corpus_suite_sha256"], schedule=meta.get("schedule"),
        blocks=meta["plan"]["blocks"], protocol=meta["plan"]["protocol"], arms=meta["plan"]["arms"],
        magma=(prov.get("magma") or {}).get("version"), maple=(prov.get("maple") or {}).get("version"),
        msolve=(prov.get("msolve") or {}).get("commit"), giac=(prov.get("giac") or {}).get("version"),
        groebnerjl=(prov.get("groebnerjl") or {}).get("groebner_version"),
        julia=(prov.get("groebnerjl") or {}).get("julia_version"))
    hostinfo = dict(cpu=host["cpu"]["model"], logical_cpus=host["cpu"]["logical_cpus"],
                    memtotal_kib=host["memory"]["memtotal_kib"], os=host["os"]["pretty_name"])
    rows = [{k: s.get(k) for k in SAMPLE_KEYS} for s in samples]
    for r in rows:  # keep only the output-limit message, which carries no path
        if r["error"] and not (r["status"] == "solver_error"
                               and re.fullmatch(r"[\w :.,-]*file I/O error[\w :.,-]*", r["error"])):
            r["error"] = None
    text = "".join(json.dumps(r, sort_keys=True) + "\n" for r in rows)
    return {"host.json": dump(hostinfo), "versions.json": dump(versions), "samples.jsonl": text.encode()}


def dump(value) -> bytes:
    return (json.dumps(value, indent=1, sort_keys=True) + "\n").encode()


def pack(files: dict[str, bytes], top: str) -> bytes:
    """A deterministic ustar tar.xz (no PAX headers): sorted members, owner 0/0, no names, mtime 0."""
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:xz", format=tarfile.USTAR_FORMAT) as tar:
        for name in sorted(files):
            info = tarfile.TarInfo(f"{top}/{name}")
            info.size, info.mode, info.mtime = len(files[name]), 0o644, 0
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            tar.addfile(info, io.BytesIO(files[name]))
    return buf.getvalue()


def capsule_files(capsule: cactus.Capsule) -> dict:
    """The capsule's samples and descriptions (Capsule keeps .json; samples are JSON lines)."""
    with tarfile.open(cactus.fetch_raw.resolve(capsule.path), mode="r:*") as tar:
        member = tar.getmember(f"{capsule.top}/samples.jsonl")
        if member.uid or member.gid:
            raise ValueError(f"{capsule.path.name}: members must be owned by 0/0")
        text = tar.extractfile(member).read().decode()
    samples = [json.loads(line) for line in text.splitlines() if line.strip()]
    return dict(samples=samples, host=capsule.json("host.json"), versions=capsule.json("versions.json"))


# --------------------------------------------------------------------------
# derivation

def there_medians(samples: list[dict], extrapolated: list | None = None) -> dict[str, dict[str, float]]:
    """{arm: {case: median wall seconds}} over inputs solved in every block it ran
    with the reference basis. Inputs the kit skipped for an arm are absent.

    For Magma and Maple, a block stopped by the output-file limit counts as
    solved at its elapsed time; each such input is appended to `extrapolated`."""
    rows = defaultdict(list)
    for s in samples:
        if s["status"] != "skipped_reference_unsolved":
            rows[s["arm"], s["case"]].append(s)
    out = defaultdict(dict)
    for (arm, case), group in sorted(rows.items()):
        ok = [s["status"] == "ok" and s.get("basis_check") == "match" for s in group]
        stopped = [arm in SYSTEMS and capped(s) for s in group]
        if all(a or b for a, b in zip(ok, stopped)):
            out[arm][case] = statistics.median(s["wall_nanos"] / 1e9 for s in group)
            if any(stopped) and extrapolated is not None:
                extrapolated.append(dict(arm=arm, case=case, seconds_there=out[arm][case],
                                         blocks_stopped=sum(stopped), blocks=len(group), rule=CAPPED))
    return out


def here_medians(anchor_cases: dict[str, dict]) -> dict[str, dict[str, float]]:
    """{solver: {case: median wall seconds}} over inputs solved in every repetition."""
    return {solver: {c: statistics.median(v) for c, v in cases.items() if v and all(t is not None for t in v)}
            for solver, cases in anchor_cases.items()}


def points(there, here, solvers):
    return [(s, c, here[s][c], there[s][c]) for s in solvers for c in sorted(there.get(s, {}))
            if c in here.get(s, {})]


def residuals(model, pts):
    k, d, own = model["k"], model["d"], model["d_own"]
    return [math.log(t1) - math.log(k * t0 + (own.get(s, d))) for s, _, t0, t1 in pts]


def fit(pts) -> dict:
    """Grid least squares in log space: k and the shared native d, then each own d."""
    native = [p for p in pts if p[0] not in STARTUP_OWN]
    best = None
    for k in K_GRID:
        for d in D_GRID:
            v = sum(r * r for r in residuals(dict(k=k, d=d, d_own={}), native))
            if best is None or v < best[0] - 1e-12:
                best = (v, k, d)
    _, k, d = best
    own = {}
    for s in sorted({p[0] for p in pts} & STARTUP_OWN):
        mine = [p for p in pts if p[0] == s]
        own[s] = min(D_OWN_GRID, key=lambda x: sum(r * r for r in residuals(dict(k=k, d=d, d_own={s: x}), mine)))
    return dict(k=round(k, 6), d=round(d, 6), d_own={s: round(v, 6) for s, v in own.items()})


def rms(values):
    return math.sqrt(statistics.fmean([v * v for v in values])) if values else None


def family_balanced(values: dict[str, float], family: dict[str, str]):
    """Geometric mean within each family, then over the ten families with equal weight."""
    per = {}
    for fam in cactus.FAMILIES:
        v = [x for c, x in values.items() if family[c] == fam]
        per[fam] = cactus.geomean(v) if v else None
    present = [v for v in per.values() if v is not None]
    return dict(per_family=per, balanced=cactus.geomean(present) if len(present) == len(cactus.FAMILIES) else None,
                inputs=len(values))


def translate(model, times: dict[str, float]) -> dict[str, float]:
    """Equivalent seconds here of a native process timed there."""
    return {c: max(t - model["d"], 1e-3) / model["k"] for c, t in times.items()}


def derive(samples: list[dict], here: dict[str, dict[str, float]], family: dict[str, str]) -> dict:
    extrapolated = []
    there = there_medians(samples, extrapolated)
    pts = points(there, here, SHARED)
    model = fit(pts)
    res = residuals(model, pts)
    per_solver, loso = {}, {}
    for s in SHARED:
        mine = [p for p in pts if p[0] == s]
        r = residuals(model, mine)
        per_solver[s] = dict(n=len(mine), bias=statistics.fmean(r), rms=rms(r))
        if s not in STARTUP_OWN:
            other = fit([p for p in pts if p[0] != s])
            r = residuals(other, mine)
            loso[s] = dict(k=other["k"], d=other["d"], bias=statistics.fmean(r), rms=rms(r))
    # Validation: translate each shared solver as if it were new, then compare its
    # translated X/msolve here with the X/msolve measured here.
    validation = {}
    for s in SHARED[1:]:
        m = dict(model, d=model["d_own"].get(s, model["d"]))
        eq = translate(m, there[s])
        joint = [c for c in eq if c in here[s] and c in here["msolve"]]
        pred = family_balanced({c: eq[c] / here["msolve"][c] for c in joint}, family)
        meas = family_balanced({c: here[s][c] / here["msolve"][c] for c in joint}, family)
        per = {f: pred["per_family"][f] / meas["per_family"][f] for f in cactus.FAMILIES
               if pred["per_family"][f] and meas["per_family"][f]}
        validation[s] = dict(predicted=pred["balanced"], measured=meas["balanced"],
                             error=pred["balanced"] / meas["balanced"] if pred["balanced"] and meas["balanced"] else None,
                             per_family_error=per)
    statuses = {arm: dict(sorted(Counter(s["status"] for s in samples if s["arm"] == arm).items()))
                for arm in SYSTEMS}
    return dict(format=FORMAT, model=model, points=len(pts), rms=rms(res), per_solver=per_solver, loso=loso,
                validation=validation, statuses=statuses, extrapolated=extrapolated,
                solved={arm: len(there.get(arm, {})) for arm in SYSTEMS})


# --------------------------------------------------------------------------
# loading for the cactus

def anchor_cases(entry: dict, open_capsule, statics: dict) -> dict[str, dict]:
    """{solver: {case: [seconds or None per repetition]}} of each anchor on this host."""
    from scripts.bench import groebner_route_campaign as route
    out = {}
    for solver in SHARED:
        spec = entry["anchors"][solver]
        if "comparator" in spec:
            out[solver] = {c: e["B"] for c, e in statics[spec["comparator"]]["cases"].items()}
        else:
            capsule = open_capsule(dict(capsule=spec["capsule"], capsule_sha256=spec["capsule_sha256"]))
            cases = route.observations(capsule)["cases"]
            out[solver] = {c: e["wall"][spec["arm"]] for c, e in cases.items()}
    return out


def load(entry: dict, open_capsule, statics: dict) -> dict:
    """Re-derive the translation from its capsule and anchors and check it against the record."""
    capsule = open_capsule(entry)
    data = capsule_files(capsule)
    here = here_medians(anchor_cases(entry, open_capsule, statics))
    family = {s["case"]: s["family"] for s in data["samples"]}
    if set(family.values()) != set(cactus.FAMILIES) or len(family) != cactus.CASES:
        raise ValueError(f"{entry['capsule']}: samples do not cover the {cactus.CASES}-input corpus")
    if data["versions"]["corpus_suite_sha256"] != cactus.SUITE_SHA256:
        raise ValueError(f"{entry['capsule']}: not the pinned corpus suite")
    derivation = derive(data["samples"], here, family)
    recorded = capsule.json("derivation.json")
    if derivation["model"] != recorded["model"] or derivation["model"] != entry["model"]:
        raise ValueError(f"{entry['capsule']}: re-derived host model {derivation['model']} differs from the record")
    for key in ["points", "rms"]:
        if not math.isclose(derivation[key], recorded[key], rel_tol=1e-9):
            raise ValueError(f"{entry['capsule']}: re-derived {key} differs from derivation.json")
    if derivation["extrapolated"] != recorded.get("extrapolated"):
        raise ValueError(f"{entry['capsule']}: re-derived extrapolated inputs differ from derivation.json")
    there = there_medians(data["samples"])
    systems = {}
    for arm, label in SYSTEMS.items():
        version = data["versions"]["magma" if arm == "magma" else "maple"]
        systems[arm] = dict(label=label, version=version, seconds=translate(derivation["model"], there[arm]),
                            extrapolated=sorted(e["case"] for e in derivation["extrapolated"] if e["arm"] == arm))
        systems[arm]["times"] = sorted(systems[arm]["seconds"].values())
    return dict(entry, derivation=derivation, systems=systems, caption=CAPTION, host=data["host"], versions=data["versions"],
                family=family)


def frame_ratios(frame: dict, translated: dict) -> dict:
    """{system: Hex/system family-balanced} for one frame, per-input medians, inputs both solve."""
    out = {}
    for arm, system in translated["systems"].items():
        values = {c: frame["seconds"][c][0] / t for c, t in system["seconds"].items()
                  if c in frame["seconds"] and frame["seconds"][c][0] is not None}
        out[arm] = family_balanced(values, translated["family"])
    return out


# --------------------------------------------------------------------------
# build

def build(run: Path, register: bool = False, records_path: Path | None = None) -> dict:
    records_path = records_path or cactus.RECORDS
    records = json.loads(records_path.read_text())
    files = scrub(run)
    samples = [json.loads(line) for line in files["samples.jsonl"].decode().splitlines()]
    family = {s["case"]: s["family"] for s in samples}
    base = records_path.parent
    cache = {}

    def open_capsule(entry):
        if entry["capsule"] not in cache:
            cache[entry["capsule"]] = cactus.Capsule(base / entry["capsule"], entry.get("capsule_sha256"))
        return cache[entry["capsule"]]

    statics = {}
    for key in {a["comparator"] for a in ANCHORS.values() if "comparator" in a}:
        e = records["comparators"][key]
        statics[key] = cactus.campaign(open_capsule(e), e["campaign"], key)
    anchors = {}
    for solver, spec in ANCHORS.items():
        if "capsule" in spec:
            anchors[solver] = dict(spec, capsule_sha256=open_capsule(spec).digest)
        else:
            anchors[solver] = dict(spec)
    entry = dict(anchors=anchors)
    here = here_medians(anchor_cases(entry, open_capsule, statics))
    derivation = derive(samples, here, family)
    files["derivation.json"] = dump(derivation)
    run_id = json.loads(files["versions.json"])["run_id"]
    probe = pack(files, "f4-magma-maple")
    digest = cactus.sha256(probe)[:12]
    top = f"f4-magma-maple-{run_id[:12]}-{digest}"
    data = pack(files, top)
    path = base / "raw" / f"{top}.tar.xz"
    for text in [d.decode(errors="replace") for d in files.values()]:
        if cactus.leaks(text):
            raise ValueError("the scrubbed capsule still contains an identifying string of this host")
    path.write_bytes(data)
    entry = dict(capsule=f"raw/{path.name}", capsule_sha256=cactus.sha256(data), anchors=anchors,
                 model=derivation["model"],
                 note=CAPTION)
    if register:
        records["translated"] = entry
        records_path.write_text(json.dumps(records, indent=2) + "\n")
        cactus.render(records=records_path)
    return entry


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    b = sub.add_parser("build", help="pack a collaborator's kit run and derive its translation")
    b.add_argument("run", type=Path)
    b.add_argument("--register", action="store_true", help="record it in hexgroebner-cactus.json and render")
    args = parser.parse_args(argv)
    print(json.dumps(build(args.run.resolve(), args.register), indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
