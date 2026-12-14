#!/usr/bin/env python3
"""mathicgb campaign: mathicgb against default msolve, with Hex `.auto` adjacent.

    python3 scripts/bench/groebner_mathicgb_campaign.py run [--commit origin/main] [--work DIR]
        [--coverage CASES] [--freeze DIR]
    python3 scripts/bench/groebner_mathicgb_campaign.py report SWEEP [--markdown OUT]

`run` freezes Hex at `--commit` as `groebner_route_campaign.py` does and runs
one `groebner_cli_measure.py` campaign per input of the fixed corpus, each on
its own leased CPU, `--jobs` (default 14) at a time, longest expected first.
Three arms per input, adjacent:

    A  Hex --route auto    B  default msolve (signature F4 first)    X  mathicgb (`mgb gb`)

mathicgb's executable is HEX_CMP_MATHICGB (written to `mathicgb.env` by
`groebner_mathicgb_install.sh`; default $HOME/comparators/mathicgb). Its
reducer is F4 below 2^16 and its default classic Buchberger reducer above
(`groebner_comparators.py`). Full inputs run all six orders of A, B and X,
trial major; inputs the latest cactus frame's Hex did not solve, and the
`--coverage` inputs (mathicgb failures of a prior survey), run ABX and XBA
only (equal mean positions). Executables and shared libraries are read once
before each schedule (untimed); every completed process is retained with its
wall and user+system CPU time. No quiet-host checks or reruns.

`report` prints, per family and family-balanced, mathicgb/default msolve
(X/B), Hex `.auto`/mathicgb (A/X) and Hex `.auto`/default msolve (A/B), by
wall and CPU time on jointly completed repetitions, the same per field
width, and coverage per arm (inputs completed in every repetition). As in the
cactus, a run stopped by the 256 MiB output-file limit after computing its
basis counts as completed at its elapsed time (a lower bound).
"""
from __future__ import annotations

import argparse
import json
import os
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench import groebner_cactus as cactus  # noqa: E402

ARMS = "ABX"
NAMES = {"A": "Hex .auto", "B": "msolve default", "X": "mathicgb"}
ORDERS = ["ABX", "BXA", "XAB", "XBA", "AXB", "BAX"]
COVERAGE_ORDERS = ["ABX", "XBA"]
RATIOS = [("X", "B", "mathicgb/default msolve"), ("A", "X", "Hex .auto/mathicgb"),
          ("A", "B", "Hex .auto/default msolve")]
FIELDS = {"2": "F_2", "32003": "F_32003", "2147483647": "F_2147483647"}


def mathicgb_binary() -> str:
    if os.environ.get("HEX_CMP_MATHICGB"):
        return os.environ["HEX_CMP_MATHICGB"]
    env = Path(os.environ.get("HEX_CMP_MATHICGB_ENV", Path.home() / "comparators/mathicgb/mathicgb.env"))
    return cactus.comparator_env(env)["HEX_CMP_MATHICGB"]


def run(commit: str, work: Path, jobs: int, extra: list[str], cases: list[str] | None = None,
        freeze: Path | None = None) -> Path:
    if work.parts[:2] == ("/", "tmp"):
        raise SystemExit("keep measurement work out of /tmp")
    work.mkdir(parents=True, exist_ok=False)
    latest = cactus.load()["frames"][-1]
    mgb = mathicgb_binary()
    env = dict(cactus.measure_env(work), WARM="1", HEX_ROUTE="auto", SECOND_COMPARATOR="mathicgb",
               SECOND_COMPARATOR_BINARY=mgb)
    suite = cactus.corpus(work)
    tree = cactus.checkout(commit, work / "wt")
    freeze = freeze or cactus.freeze_at(tree, work / "freeze", work / "freeze.log", env)
    manifest = json.loads((freeze / "manifest.json").read_text())
    if manifest["commit"] != commit:
        raise SystemExit(f"{freeze} was built at {manifest['commit'][:9]}, not {commit[:9]}")
    units = [(family, case) for family, names in cactus.family_cases(suite).items() for case in names
             if not cases or case in cases]
    coverage = sorted(c for _, c in units if c in latest["unsolved"] or c in extra)

    def cost(unit):
        seconds = [cactus.TIMEOUT if t is None else t for t in latest["seconds"][unit[1]]]
        return (len(COVERAGE_ORDERS) if unit[1] in coverage else len(ORDERS)) * sum(seconds)
    units.sort(key=lambda u: -cost(u))
    sweep = work / "sweep"
    sweep.mkdir()
    (sweep / "campaign.json").write_text(json.dumps(dict(
        commit=commit, source_fingerprint=manifest["source_fingerprint"],
        compute_sha256=manifest["binary_sha256"]["compute"], arms=NAMES, orders=ORDERS,
        coverage_orders=COVERAGE_ORDERS, coverage=coverage, coverage_source=latest["commit"],
        coverage_extra=sorted(extra), cases=[c for _, c in units], jobs=jobs), indent=2) + "\n")

    def measure(unit):
        family, case = unit
        orders = COVERAGE_ORDERS if case in coverage else ORDERS
        (sweep / family).mkdir(exist_ok=True)
        with (sweep / family / f"{case}.out").open("w") as log:
            result = subprocess.run(
                ["scripts/bench/groebner_comparator_sweep.sh", str(freeze), str(suite),
                 str(sweep / family / case), "msolve"], cwd=tree,
                env=dict(env, CASES=case, ORDERS=",".join(orders)), stdout=log, stderr=subprocess.STDOUT)
        print(f"{case}: exit {result.returncode}", file=sys.stderr, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(measure, units))
    return sweep


def observations(sweep: Path) -> dict:
    """{case: {family, p, wall: {arm: [...]}, cpu: {arm: [...]}, reps}} from every unit campaign."""
    campaign = json.loads((sweep / "campaign.json").read_text())
    out, loads, provenance = {}, [], None
    for case in campaign["cases"]:
        paths = list(sweep.glob(f"*/{case}/msolve/metadata.json"))
        if len(paths) != 1:
            raise ValueError(f"{case}: expected one campaign, found {len(paths)}")
        meta = json.loads(paths[0].read_text())
        orders = COVERAGE_ORDERS if case in campaign["coverage"] else ORDERS
        if (meta.get("campaign_status") != "completed" or not meta.get("source_unchanged")
                or meta.get("arms") != "ABX" or meta.get("orders") != orders or not meta.get("warmed")
                or meta.get("requested_route", {}).get("A") != "auto"
                or meta.get("second_comparator") != "mathicgb"
                or (meta.get("comparator_options") or {}).get("msolve_signature_f4") is not None
                or meta["binary_sha256"]["A"] != campaign["compute_sha256"]):
            raise ValueError(f"{case}: not a completed three-arm mathicgb campaign of the frozen build")
        identity = {k: meta["second_comparator_provenance"][k] for k in ("binary_sha256", "version", "commits")}
        if provenance not in (None, identity):
            raise ValueError(f"{case}: a different mathicgb executable")
        provenance = identity
        reps = len(orders)
        entry = dict(family=None, p=None, reps=reps,
                     wall={arm: [None] * reps for arm in ARMS}, cpu={arm: [None] * reps for arm in ARMS})
        digests, slots = {}, set()
        for s in meta["samples"]:
            slot = (s["arm"], s["block"])
            if s["case"] != case or slot in slots:
                raise ValueError(f"{case}: unexpected sample {slot}")
            slots.add(slot)
            entry["family"], entry["p"] = s["family"], s["p"]
            cactus.note_capped(entry, s, reps)
            if s["status"] == "ok":
                entry["wall"][s["arm"]][s["block"]] = s["wall_nanos"] / 1e9
                entry["cpu"][s["arm"]][s["block"]] = (s["user_nanos"] + s["system_nanos"]) / 1e9
                digests[slot] = s.get("canonical_basis_sha256")
        if len(slots) != reps * len(ARMS):
            raise ValueError(f"{case}: lacks a schedule slot")
        for block in range(reps):
            found = {digests[(arm, block)] for arm in ARMS if (arm, block) in digests}
            if None in found or len(found) > 1:
                raise ValueError(f"{case}: repetition {block} complete bases differ between arms")
        out[case] = entry
        loads += [meta["load_start"][0], meta["load_end"][0]]
    return dict(campaign=campaign, cases=out, loads=loads, mathicgb=provenance)


def ratios(cases: dict, num: str, den: str, key: str, group: str) -> dict:
    """Geometric means over jointly completed repetitions, per family or per field."""
    groups = cactus.FAMILIES if group == "family" else list(FIELDS)
    per = {}
    for g in groups:
        values = [x / y for e in cases.values() if (e["family"] if group == "family" else str(e["p"])) == g
                  for x, y in zip(e[key][num], e[key][den]) if x and y]
        per[g] = cactus.geomean(values) if values else None
    present = [v for v in per.values() if v is not None]
    return dict(per=per, balanced=cactus.geomean(present) if len(present) == len(groups) else None)


def solved(cases: dict, arm: str) -> set:
    return {c for c, e in cases.items() if all(t is not None for t in e["wall"][arm])}


def relaxed(cases: dict) -> dict:
    """Output-limited runs counted as completed at their elapsed time (a lower bound),
    as the cactus and the route campaign do; `observations` keeps the strict view."""
    out = {}
    for case, e in cases.items():
        if "capped" in e:
            e = dict(e, wall={arm: [t if t is not None else c for t, c in
                                    zip(e["wall"][arm], e["capped"].get(arm, [None] * e["reps"]))]
                              for arm in ARMS})
        out[case] = e
    return out


def summarize(sweep: Path) -> dict:
    data = observations(sweep)
    cases = relaxed(data["cases"])
    table = {label: {g: dict(wall=ratios(cases, n, d, "wall", g), cpu=ratios(cases, n, d, "cpu", g))
                     for g in ("family", "field")} for n, d, label in RATIOS}
    coverage = {arm: {family: sum(e["family"] == family for c, e in cases.items() if c in solved(cases, arm))
                      for family in cactus.FAMILIES} for arm in ARMS}
    by_field = {arm: {f: sum(str(e["p"]) == f for c, e in cases.items() if c in solved(cases, arm))
                      for f in FIELDS} for arm in ARMS}
    full = {c: e for c, e in cases.items() if e["reps"] == len(ORDERS)}
    spread = [ratios({c: dict(e, wall={a: [e["wall"][a][k]] for a in ARMS}) for c, e in full.items()},
                     "X", "B", "wall", "family")["balanced"] for k in range(len(ORDERS))]
    only = {arm: sorted(solved(cases, arm) - set.union(*(solved(cases, a) for a in ARMS if a != arm)))
            for arm in ARMS}
    missing = {arm: sorted(set(cases) - solved(cases, arm)) for arm in ARMS}
    return dict(campaign=data["campaign"], table=table, coverage=coverage, by_field=by_field, spread=spread,
                only=only, missing=missing, loads=data["loads"], mathicgb=data["mathicgb"],
                stopped=cactus.capped_runs(data["cases"]))


def fmt(value, digits=3):
    return "—" if value is None else f"{value:.{digits}f}"


def markdown(summary: dict) -> str:
    c = summary["campaign"]
    lines = [f"# mathicgb against default msolve, Hex `.auto` adjacent, at `{c['commit'][:9]}`", "",
             f"Arms: {', '.join(f'{k} {v}' for k, v in NAMES.items())}. Full inputs: orders "
             f"{', '.join(c['orders'])}; inputs the frame at `{c['coverage_source'][:9]}` left unsolved by Hex"
             + (f" or mathicgb failed in the survey ({', '.join(c['coverage_extra'])})" if c["coverage_extra"]
                else "") + f": {', '.join(c['coverage_orders'])}. One leased CPU per input, adjacent arms, "
             "every completed process retained. Ratios are geometric means over jointly completed "
             "repetitions, within a family then over the ten families with equal weight; CPU is "
             "user+system time.", ""]
    head = "| Family | " + " | ".join(f"{label} | CPU" for _, _, label in RATIOS) + " | " + \
        " | ".join(f"solved {NAMES[a]}" for a in ARMS) + " |"
    lines += [head, "|---|" + "---:|---:|" * len(RATIOS) + "---:|" * len(ARMS)]
    t = summary["table"]
    for family in cactus.FAMILIES:
        cells = [f"{fmt(t[label]['family']['wall']['per'][family])} | "
                 f"{fmt(t[label]['family']['cpu']['per'][family])}" for _, _, label in RATIOS]
        lines.append(f"| {family} | " + " | ".join(cells) + " | " +
                     " | ".join(str(summary["coverage"][a][family]) for a in ARMS) + " |")
    cells = [f"**{fmt(t[label]['family']['wall']['balanced'])}** | "
             f"**{fmt(t[label]['family']['cpu']['balanced'])}**" for _, _, label in RATIOS]
    lines.append("| **family-balanced** | " + " | ".join(cells) + " | " +
                 " | ".join(f"**{sum(summary['coverage'][a].values())}**" for a in ARMS) + " |")
    lines += ["", "By field (geometric mean over every jointly completed repetition of the field's inputs):", "",
              "| Field | " + " | ".join(f"{label} | CPU" for _, _, label in RATIOS) + " | " +
              " | ".join(f"solved {NAMES[a]}" for a in ARMS) + " |",
              "|---|" + "---:|---:|" * len(RATIOS) + "---:|" * len(ARMS)]
    for field, name in FIELDS.items():
        cells = [f"{fmt(t[label]['field']['wall']['per'][field])} | "
                 f"{fmt(t[label]['field']['cpu']['per'][field])}" for _, _, label in RATIOS]
        lines.append(f"| {name} | " + " | ".join(cells) + " | " +
                     " | ".join(str(summary["by_field"][a][field]) for a in ARMS) + " |")
    spread = [v for v in summary["spread"] if v is not None]
    loads = summary["loads"]
    lines += ["", "Per-repetition family-balanced mathicgb/default msolve on the full inputs: "
              + (f"{min(spread):.3f}–{max(spread):.3f}" if spread else "—") + "."]
    for arm in ARMS:
        lines.append(f"Unsolved by {NAMES[arm]}: {', '.join(summary['missing'][arm]) or 'none'}.")
    for arm in ARMS:
        if summary["only"][arm]:
            lines.append(f"Solved only by {NAMES[arm]}: {', '.join(summary['only'][arm])}.")
    if summary["stopped"]:
        lines.append("Stopped by the 256 MiB output-file limit after computing the basis, counted as completed "
                     "at their elapsed time (a lower bound; solved still needs every repetition): "
                     + "; ".join(f"{NAMES[arm]} {case} {n}/{reps}" for arm, case, n, reps, _ in summary["stopped"])
                     + ".")
    m = summary["mathicgb"]
    lines += [f"mathicgb: {m['version']}, commits "
              + ", ".join(f"{k} `{(v or '?')[:12]}`" for k, v in m["commits"].items())
              + f", `mgb` SHA-256 `{m['binary_sha256'][:12]}`.",
              f"Host 1-minute load at campaign starts and ends: {min(loads):.0f}–{max(loads):.0f} "
              f"(median {statistics.median(loads):.0f})." if loads else ""]
    return "\n".join(lines) + "\n"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    r = sub.add_parser("run", help="measure the three-arm campaign")
    r.add_argument("--commit", default="origin/main")
    r.add_argument("--work", type=Path, default=cactus.WORK)
    r.add_argument("--jobs", type=int, default=cactus.JOBS)
    r.add_argument("--cases", help="comma-separated subset (harness checks only)")
    r.add_argument("--coverage", default="", help="comma-separated inputs run in the two coverage orders")
    r.add_argument("--freeze", type=Path, help="reuse a freeze of --commit")
    p = sub.add_parser("report", help="summarize a measured campaign")
    p.add_argument("sweep", type=Path)
    p.add_argument("--markdown", type=Path)
    args = parser.parse_args(argv)
    if args.command == "run":
        commit = cactus.git("rev-parse", args.commit)
        sweep = run(commit, args.work.resolve() / f"mathicgb-{commit[:12]}", args.jobs,
                    [c for c in args.coverage.split(",") if c], args.cases.split(",") if args.cases else None,
                    args.freeze and args.freeze.resolve())
        print(markdown(summarize(sweep)))
        return 0
    text = markdown(summarize(args.sweep.resolve()))
    if args.markdown:
        args.markdown.write_text(text)
    print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
