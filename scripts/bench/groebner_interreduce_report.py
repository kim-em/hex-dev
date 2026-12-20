#!/usr/bin/env python3
"""Recompute the new-pivot back-substitution report from its retained capsule.

Back-substitution among each round's new pivots changes matrix work and the
matrix counters, so pairs must have identical complete reduced bases while the
logical counters legitimately differ. Every number in the report is derived
from the per-process samples and outputs.
"""
import argparse
import hashlib
import json
import math
import tarfile
import tempfile
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.bench.fetch_raw import resolve  # noqa: E402

CAMPAIGNS = [("first", "campaign1")]
FIELDS = (2, 32003, 2147483647)


def gm(values):
    values = list(values)
    return math.exp(sum(map(math.log, values)) / len(values))


def require(condition, message):
    if not condition:
        raise SystemExit("error: " + message)


def extract(index_path, target):
    index = json.loads(resolve(index_path).read_text())
    require(index.get("format") == 1, "unsupported parts index")
    joined, total = target / "joined.tar.xz", hashlib.sha256()
    with joined.open("wb") as out:
        for part in index["parts"]:
            data = resolve(index_path.parent / part["file"]).read_bytes()
            require(len(data) == part["bytes"] and hashlib.sha256(data).hexdigest() == part["sha256"],
                    "part digest differs: " + part["file"])
            total.update(data)
            out.write(data)
    require(total.hexdigest() == index["sha256"], "archive stream digest differs")
    with tarfile.open(joined) as archive:
        archive.extractall(target, filter="data")
    root = target / "interreduce"
    for relative, digest in json.loads((root / "sha256.json").read_text()).items():
        require(hashlib.sha256((root / relative).read_bytes()).hexdigest() == digest,
                "payload digest differs: " + relative)
    return root


def campaign(directory):
    meta = json.loads((directory / "metadata.json").read_text())
    require(meta["sources_unchanged"], "frozen inputs changed during the campaign")
    index = {(s["case"], s["block"], s["arm"]): s for s in meta["samples"]}
    require(len(index) == 4 * len(meta["cases"]), "campaign is incomplete")
    rows = []
    for case in meta["cases"]:
        name = case["name"]
        for block in (0, 1):
            a, b = index[(name, block, "A")], index[(name, block, "B")]
            require(a["status"] == b["status"] == "ok", f"{name} block {block} failed")
            out = [json.loads((directory / f"{name}-b{block}-{arm}.stdout").read_text()) for arm in "AB"]
            require(out[0]["basis"] == out[1]["basis"], f"bases differ for {name}")
            require(a["bases_equal"] and b["bases_equal"], f"recorded basis comparison differs for {name}")
            rows.append(dict(case=name, p=case["p"], family=case["family"],
                             candidate=b["candidate_nanos"] / a["candidate_nanos"],
                             process=b["wall_nanos"] / a["wall_nanos"],
                             work=out[1]["statistics"]["work"] / out[0]["statistics"]["work"]))
    loads = [s[k][0] for s in meta["samples"] for k in ("load_before", "load_after")]
    return meta, rows, (min(loads), max(loads))


def balanced(rows, key):
    families = defaultdict(list)
    for r in rows:
        families[r["family"]].append(r[key])
    return gm(gm(v) for v in families.values())


def render(results):
    meta = results[0][1]
    lines = ["# Back-substitution among new pivots", "",
             "Each F4 round's new monic pivots are put into reduced echelon form among themselves before "
             "they enter the basis: they re-enter elimination as targets in descending leading column, with "
             "no known reducers. Leading columns, monic scalars and pivot order are unchanged, and the "
             "certified producer mirrors the step with provenance. Complete reduced bases are unchanged; "
             "matrix work and the matrix counters differ.", "",
             f"A is the frozen main build `{meta['baseline_commit'][:12]}` and B the frozen candidate "
             f"`{meta['candidate_commit'][:12]}`. Both arms run identical CLI options with "
             "`MIMALLOC_ALLOW_THP=0` on one leased CPU, trial-major: every case AB, then every case BA. "
             f"The {meta['host']} ({meta['cpu_count']} CPUs) runs other work concurrently. "
             + meta["selection"], ""]
    lines += ["| Campaign | Pairs | 1-min load range | Candidate B/A | Process B/A | Work B/A |",
              "|---|---:|---:|---:|---:|---:|"]
    for label, _, rows, (lo, hi) in results:
        lines.append(f"| {label} | {len(rows)} | {lo:.0f}–{hi:.0f} | {balanced(rows, 'candidate'):.4f} | "
                     f"{balanced(rows, 'process'):.4f} | {balanced(rows, 'work'):.4f} |")
    pooled = [r for _, _, rows, _ in results for r in rows]
    lines += ["", "Ratios are geometric means within each family, then over families with equal weight. "
              "Per family, pooled over campaigns:", "",
              "| Family | Cases | Pairs | Candidate B/A | Process B/A | Work B/A | Candidate pair range |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    families = defaultdict(list)
    for r in pooled:
        families[r["family"]].append(r)
    for family in sorted(families):
        rs = families[family]
        c = [r["candidate"] for r in rs]
        lines.append(f"| {family} | {len({r['case'] for r in rs})} | {len(rs)} | {gm(c):.4f} | "
                     f"{gm(r['process'] for r in rs):.4f} | {gm(r['work'] for r in rs):.4f} | "
                     f"{min(c):.3f}–{max(c):.3f} |")
    fields = " / ".join(f"{gm(r['candidate'] for r in pooled if r['p'] == p):.4f}" for p in FIELDS)
    lines += ["", f"Candidate B/A by field (2 / 32003 / 2³¹−1, pairs pooled across families): {fields}.", "",
              "Most kat, noon, triangular and positive-dimensional cases finish in milliseconds with "
              "unchanged work, so their ratios reflect fixed costs and host noise rather than the change. "
              "Cases whose candidate time exceeds one second carry the signal:", "",
              "| Case | Pairs | Candidate A, s | Candidate B/A | Work B/A |", "|---|---:|---:|---:|---:|"]
    by_case = defaultdict(list)
    for r in pooled:
        by_case[r["case"]].append(r)
    seconds = {}
    for _, m, _, _ in results:
        for s in m["samples"]:
            if s["arm"] == "A":
                seconds.setdefault(s["case"], []).append(s["candidate_nanos"] / 1e9)
    for case in sorted(by_case, key=lambda c: (by_case[c][0]["family"], c)):
        a = gm(seconds[case])
        if a >= 1:
            rs = by_case[case]
            lines.append(f"| {case} | {len(rs)} | {a:.2f} | {gm(r['candidate'] for r in rs):.4f} | "
                         f"{gm(r['work'] for r in rs):.4f} |")
    lines += ["", "Every pair has identical complete reduced bases. These are descriptive observations on a "
              "shared host with every completed sample retained. Peak RSS comes from `wait4` resource usage. "
              "The local C compiler wrapper adds `-D_GNU_SOURCE` for both arms (this host's glibc hides "
              "`RTLD_DEFAULT` otherwise). Certificate generation, independent certification and kernel "
              "checking are excluded. The fastest-open-source milestone remains open under issue #10987.", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="f4-interreduce-") as scratch:
        root = extract(args.archive, Path(scratch))
        results = [(label, *campaign(root / name)) for label, name in CAMPAIGNS]
        text = render(results)
    if args.check:
        require(args.report.read_text() == text, "report differs; regenerate it")
    else:
        args.report.write_text(text)
    print("Recomputed new-pivot back-substitution report from retained samples.")


if __name__ == "__main__":
    main()
