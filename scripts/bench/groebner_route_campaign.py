#!/usr/bin/env python3
"""Default-route campaign: Hex `.f4` and `.auto` against default and plain-F4 msolve.

    python3 scripts/bench/groebner_route_campaign.py run [--commit origin/main] [--work DIR]
    python3 scripts/bench/groebner_route_campaign.py report SWEEP [--markdown OUT]

`run` freezes Hex at `--commit` (a worktree carrying this checkout's
harness, as `groebner_cactus.py` does) and runs one
`groebner_cli_measure.py` campaign per input of the fixed corpus, each on its
own leased CPU, `--jobs` (default 14) at a time, longest expected first. Four
arms per input, adjacent:

    A  Hex --route f4                 B  default msolve (signature F4 first)
    R  Hex --route auto (same build)  M  msolve --signature-f4 0 (plain F4)

Full inputs run the 4x4 Williams square ARMB, RBAM, BMRA, MABR twice, trial
major (eight repetitions): every arm takes every position twice and every
ordered pair of arms is adjacent twice. Inputs the latest cactus frame's Hex
did not solve run ARMB and its reverse BMRA only (equal mean positions), so
their timeouts cost two repetitions, not eight. Executables and shared
libraries are read once before each schedule (untimed); every completed
process is retained with its wall and user+system CPU time. No quiet-host
checks or reruns.

`report` prints, per family and family-balanced, `.auto`/`.f4` (R/A),
`.auto`/default msolve (R/B), `.auto`/plain msolve (R/M), `.f4`/default
msolve (A/B) and `.f4`/plain msolve (A/M), each by wall and by CPU time on
jointly completed repetitions, with coverage per arm (inputs completed in
every repetition), and the decision-17 test: `.auto` becomes the default if
its family-balanced ratio beats `.f4`'s both against default msolve
(R/B < A/B) and against plain msolve (R/M < A/M). It need not win every
family; a coverage loss is reported beside the ratios, never offset by them.
"""
from __future__ import annotations

import argparse
import json
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench import groebner_cactus as cactus  # noqa: E402

ARMS = "ARBM"
NAMES = {"A": "Hex .f4", "R": "Hex .auto", "B": "msolve default", "M": "msolve plain F4"}
SQUARE = ["ARMB", "RBAM", "BMRA", "MABR"]
ORDERS = SQUARE * 2
COVERAGE_ORDERS = ["ARMB", "BMRA"]
RATIOS = [("R", "A", ".auto/.f4"), ("R", "B", ".auto/default msolve"), ("R", "M", ".auto/plain msolve"),
          ("A", "B", ".f4/default msolve"), ("A", "M", ".f4/plain msolve")]
UNIT_ENV = dict(WARM="1", HEX_ROUTE="f4", SECOND_ROUTE="auto", SECOND_SIGNATURE_F4="0")


def unit_cost(seconds: list, full: bool) -> float:
    """Expected process seconds of one input from the latest frame's Hex and msolve medians."""
    hex_time, msolve_time = [cactus.TIMEOUT if t is None else t for t in seconds]
    return (len(ORDERS) if full else len(COVERAGE_ORDERS)) * 2 * (hex_time + msolve_time)


def run(commit: str, work: Path, jobs: int, cases: list[str] | None = None, freeze: Path | None = None) -> Path:
    if work.parts[:2] == ("/", "tmp"):
        raise SystemExit("keep measurement work out of /tmp")
    work.mkdir(parents=True, exist_ok=False)
    latest = cactus.load()["frames"][-1]
    env = cactus.measure_env(work)
    suite = cactus.corpus(work)
    tree = cactus.checkout(commit, work / "wt")
    freeze = freeze or cactus.freeze_at(tree, work / "freeze", work / "freeze.log", env)
    manifest = json.loads((freeze / "manifest.json").read_text())
    if manifest["commit"] != commit:
        raise SystemExit(f"{freeze} was built at {manifest['commit'][:9]}, not {commit[:9]}")
    units = [(family, case) for family, names in cactus.family_cases(suite).items() for case in names
             if not cases or case in cases]
    coverage = sorted(c for _, c in units if c in latest["unsolved"])
    units.sort(key=lambda u: -unit_cost(latest["seconds"][u[1]], u[1] not in coverage))
    sweep = work / "sweep"
    sweep.mkdir()
    (sweep / "campaign.json").write_text(json.dumps(dict(
        commit=commit, source_fingerprint=manifest["source_fingerprint"],
        compute_sha256=manifest["binary_sha256"]["compute"], arms=NAMES, orders=ORDERS,
        coverage_orders=COVERAGE_ORDERS, coverage=coverage, coverage_source=latest["commit"],
        cases=[c for _, c in units], jobs=jobs), indent=2) + "\n")

    def measure(unit):
        family, case = unit
        orders = COVERAGE_ORDERS if case in coverage else ORDERS
        (sweep / family).mkdir(exist_ok=True)
        with (sweep / family / f"{case}.out").open("w") as log:
            result = subprocess.run(
                ["scripts/bench/groebner_comparator_sweep.sh", str(freeze), str(suite),
                 str(sweep / family / case), "msolve"], cwd=tree,
                env=dict(env, CASES=case, ORDERS=",".join(orders), **UNIT_ENV),
                stdout=log, stderr=subprocess.STDOUT)
        print(f"{case}: exit {result.returncode}", file=sys.stderr, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(measure, units))
    return sweep


def observations(sweep) -> dict:
    """{case: {family, wall: {arm: [...]}, cpu: {arm: [...]}, reps}} from every unit campaign.

    `sweep` is the extracted top directory or a committed `cactus.Capsule`."""
    if hasattr(sweep, "files"):  # a Capsule (possibly of the script-run copy of the module)
        campaign = sweep.json("campaign.json")

        def metadata(case):
            return [sweep.json(k.split("/", 1)[1]) for k in sweep.files
                    if k.endswith(f"/{case}/msolve/metadata.json") and k.count("/") == 4]
    else:
        campaign = json.loads((sweep / "campaign.json").read_text())

        def metadata(case):
            return [json.loads(p.read_text()) for p in sweep.glob(f"*/{case}/msolve/metadata.json")]
    out, loads = {}, []
    for case in campaign["cases"]:
        metas = metadata(case)
        if len(metas) != 1:
            raise ValueError(f"{case}: expected one campaign, found {len(metas)}")
        meta = metas[0]
        orders = COVERAGE_ORDERS if case in campaign["coverage"] else ORDERS
        if (meta.get("campaign_status") != "completed" or not meta.get("source_unchanged")
                or meta.get("arms") != "ABRM" or meta.get("orders") != orders or not meta.get("warmed")
                or meta.get("requested_route", {}).get("R") != "auto"
                or (meta.get("second_comparator_options") or {}).get("msolve_signature_f4") != 0
                or meta["binary_sha256"]["A"] != campaign["compute_sha256"]):
            raise ValueError(f"{case}: not a completed four-arm route campaign of the frozen build")
        reps = len(orders)
        entry = dict(family=meta["samples"][0]["family"] if meta["samples"] else None, reps=reps,
                     wall={arm: [None] * reps for arm in ARMS}, cpu={arm: [None] * reps for arm in ARMS})
        digests, slots = {}, set()
        for s in meta["samples"]:
            slot = (s["arm"], s["block"])
            if s["case"] != case or slot in slots:
                raise ValueError(f"{case}: unexpected sample {slot}")
            slots.add(slot)
            if cactus.capped(s):
                entry.setdefault("capped", {arm: [None] * reps for arm in ARMS})[s["arm"]][s["block"]] = (
                    s["wall_nanos"] / 1e9)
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
    return dict(campaign=campaign, cases=out, loads=loads)


def ratio(cases: dict, num: str, den: str, key: str = "wall", reps=None) -> dict:
    per_family = {}
    for family in cactus.FAMILIES:
        values = [x / y for e in cases.values() if e["family"] == family
                  for k, (x, y) in enumerate(zip(e[key][num], e[key][den]))
                  if x and y and (reps is None or k in reps)]
        per_family[family] = cactus.geomean(values) if values else None
    present = [v for v in per_family.values() if v is not None]
    return dict(per_family=per_family,
                balanced=cactus.geomean(present) if len(present) == len(cactus.FAMILIES) else None)


def coverage(cases: dict) -> dict:
    """Inputs completed in every repetition, per arm and family."""
    return {arm: {family: sum(e["family"] == family and all(t is not None for t in e["wall"][arm])
                              for e in cases.values()) for family in cactus.FAMILIES} for arm in ARMS}


def relaxed(cases: dict) -> dict:
    """Output-limited runs counted as completed at their elapsed time (a lower bound),
    as the cactus does; `observations` keeps the strict view."""
    out = {}
    for case, e in cases.items():
        if "capped" in e:
            e = dict(e, wall={arm: [t if t is not None else c for t, c in zip(e["wall"][arm], e["capped"][arm])]
                              for arm in ARMS})
        out[case] = e
    return out


def summarize(sweep: Path) -> dict:
    data = observations(sweep)
    cases = relaxed(data["cases"])
    ratios = {label: dict(wall=ratio(cases, n, d), cpu=ratio(cases, n, d, "cpu")) for n, d, label in RATIOS}
    full = {c: e for c, e in cases.items() if e["reps"] == len(ORDERS)}
    spread = [ratio(full, "R", "A", reps={k})["balanced"] for k in range(len(ORDERS))]
    solved = coverage(cases)
    wall = {label: ratios[label]["wall"]["balanced"] for _, _, label in RATIOS}
    beats = None
    if None not in wall.values():
        beats = dict(default=wall[".auto/default msolve"] < wall[".f4/default msolve"],
                     plain=wall[".auto/plain msolve"] < wall[".f4/plain msolve"])
    lost = sorted(c for c, e in cases.items() if all(t is not None for t in e["wall"]["A"])
                  and not all(t is not None for t in e["wall"]["R"]))
    gained = sorted(c for c, e in cases.items() if all(t is not None for t in e["wall"]["R"])
                    and not all(t is not None for t in e["wall"]["A"]))
    stopped = sorted((arm, case, sum(t is not None for t in e["capped"][arm]), e["reps"])
                     for case, e in data["cases"].items() if "capped" in e
                     for arm in ARMS if any(t is not None for t in e["capped"][arm]))
    return dict(campaign=data["campaign"], ratios=ratios, spread=spread, solved=solved, beats=beats,
                lost=lost, gained=gained, loads=data["loads"], stopped=stopped)


def fmt(value, digits=3):
    return "—" if value is None else f"{value:.{digits}f}"


def markdown(summary: dict) -> str:
    c = summary["campaign"]
    lines = [f"# HexGroebner default-route campaign at `{c['commit'][:9]}`", "",
             f"Arms: {', '.join(f'{k} {v}' for k, v in NAMES.items())}. Full inputs: orders "
             f"{', '.join(c['orders'])}; inputs the frame at `{c['coverage_source'][:9]}` left unsolved by Hex: "
             f"{', '.join(c['coverage_orders'])}. One leased CPU per input, adjacent arms, every completed "
             "process retained. Ratios are geometric means over jointly completed repetitions, within a "
             "family then over the ten families with equal weight; CPU is user+system time.", ""]
    head = "| Family | " + " | ".join(f"{label} | CPU" for _, _, label in RATIOS) + " | " + \
        " | ".join(f"solved {NAMES[a]}" for a in ARMS) + " |"
    lines += [head, "|---|" + "---:|---:|" * len(RATIOS) + "---:|" * len(ARMS)]
    for family in cactus.FAMILIES:
        cells = [f"{fmt(summary['ratios'][label]['wall']['per_family'][family])} | "
                 f"{fmt(summary['ratios'][label]['cpu']['per_family'][family])}" for _, _, label in RATIOS]
        lines.append(f"| {family} | " + " | ".join(cells) + " | " +
                     " | ".join(str(summary["solved"][a][family]) for a in ARMS) + " |")
    cells = [f"**{fmt(summary['ratios'][label]['wall']['balanced'])}** | "
             f"**{fmt(summary['ratios'][label]['cpu']['balanced'])}**" for _, _, label in RATIOS]
    lines.append("| **family-balanced** | " + " | ".join(cells) + " | " +
                 " | ".join(f"**{sum(summary['solved'][a].values())}**" for a in ARMS) + " |")
    spread = [v for v in summary["spread"] if v is not None]
    beats = summary["beats"]
    loads = summary["loads"]
    lines += ["", f"Per-repetition family-balanced .auto/.f4 on the full inputs: "
              + (f"{min(spread):.3f}–{max(spread):.3f}" if spread else "—") + ".",
              f"Coverage: .auto loses {', '.join(summary['lost']) or 'nothing'} and gains "
              f"{', '.join(summary['gained']) or 'nothing'} against .f4.",
              "Decision 17 (.auto beats .f4 family-balanced against both msolve variants): "
              + ("not decidable (a family has no jointly completed pair)" if beats is None else
                 f"against default msolve {'yes' if beats['default'] else 'no'}, against plain msolve "
                 f"{'yes' if beats['plain'] else 'no'}."),
              f"Host 1-minute load at campaign starts and ends: {min(loads):.0f}–{max(loads):.0f} "
              f"(median {statistics.median(loads):.0f})." if loads else ""]
    if summary.get("stopped"):
        lines.append("Stopped by the 256 MiB output-file limit after computing the basis, counted as completed "
                     "at their elapsed time (a lower bound; solved still needs every repetition): "
                     + "; ".join(f"{NAMES[arm]} {case} {n}/{reps}" for arm, case, n, reps in summary["stopped"]) + ".")
    return "\n".join(lines) + "\n"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    r = sub.add_parser("run", help="measure the four-arm campaign")
    r.add_argument("--commit", default="origin/main")
    r.add_argument("--work", type=Path, default=cactus.WORK)
    r.add_argument("--jobs", type=int, default=cactus.JOBS)
    r.add_argument("--cases", help="comma-separated subset (harness checks only)")
    r.add_argument("--freeze", type=Path, help="reuse a freeze of --commit")
    p = sub.add_parser("report", help="summarize a measured campaign")
    p.add_argument("sweep", type=Path)
    p.add_argument("--markdown", type=Path)
    args = parser.parse_args(argv)
    if args.command == "run":
        commit = cactus.git("rev-parse", args.commit)
        sweep = run(commit, args.work.resolve() / f"route-{commit[:12]}", args.jobs,
                    args.cases.split(",") if args.cases else None, args.freeze and args.freeze.resolve())
        print(markdown(summarize(sweep)))
        return 0
    text = markdown(summarize(args.sweep.resolve()))
    if args.markdown:
        args.markdown.write_text(text)
    print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
