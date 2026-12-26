#!/usr/bin/env python3
"""The release report of the usefulness corpus: what the tactics prove, how fast,
and how they fail.

    report.py corpus.jsonl results.jsonl [--reference ref.jsonl] [--baseline base.jsonl]
              [--json summary.json]

`results.jsonl` holds the Hex arms of one run (`run_corpus.py`); `--reference`
the Mathlib arms (`nlinarith`, `positivity`), run once per baseline. Each
attempt gets one outcome:

- `proved`;
- `kernel-rejected`: an error after the tactic produced a proof (a kernel
  error, an ill-typed proof, or a method's "implementation failure");
- `proved-false`: a proof of a goal tagged `expect: false`;
- `refuted-true`: the tactic's verdict is that a goal is false whose source
  proves it (a goal with an original proof, or from miniF2F or compfiles), with
  none of its hypotheses dropped and no subterm abstracted at capture;
- `declined`: the tactic's own message (`rcf: ...`, a heartbeat or a method
  limit), by message class;
- `error`: any other error; `timeout`; `crash`.

The three bug classes are printed first: any count above zero blocks a release.
Then, per arm and family, the proved count, the median and 90th percentile time
of the proved goals and the decline classes, over the goals of the metric and
separately over the held-out goals; the goals with an expected outcome
(`expect`), kept out of those counts, row by row in three classes (false as
captured, a corpus artefact; false as stated; an expected decline); the goals of the
`--separate` groups (the Zulip existential goals by default), row by row and
out of every count; the value added over the reference arms
("Hex proves, Mathlib does not" and the reverse), per tier, over the metric
and the held-out goals; the goals where the Hex arm timed out or ran out of
heartbeats, with the methods that ran out of budget and each goal's origin;
and, with `--baseline`, the
goals gained and lost, changed decline classes and the median time ratio on
the goals both prove. A duplicate goal (`dup`) is counted once.
"""
from __future__ import annotations

import argparse
import json
import re
import statistics
from collections import Counter, defaultdict
from pathlib import Path

HEX_PREFIXES = ("rcf:", "nra:", "cad:", "psatz:", "virtual_subst:", "rcfuse_method:")
KERNEL = re.compile(r"\(kernel\)|implementation failure|has the wrong type|ill-typed"
                    r"|does not type-check|failed to type check")
# The kernel's own heartbeat stop, a line of its own, which a pinned method raises unchanged: a
# budget stop, not a rejected proof.
KERNEL_TIMEOUT = re.compile(r"^\s*\(kernel\) deterministic timeout\s*$", re.M)
# The tactic's own verdict, on the first line of its message.
REFUTED = re.compile(r"^(rcf|nra|cad|psatz|virtual_subst): .*(\bis false\b|disagrees with the elimination)")
HEARTBEATS = re.compile(r"maximum number of heartbeats|maxHeartbeats")
# Sources whose statements are theorems even where the corpus keeps no proof.
TRUE_SOURCES = {"minif2f", "compfiles"}
REFERENCE = ("nlinarith", "positivity")
BLOCKERS = ("kernel-rejected", "refuted-true", "proved-false")


def last_results(path: Path) -> dict[tuple[str, str], dict]:
    out: dict[tuple[str, str], dict] = {}
    if path.exists():
        for line in path.read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                out[(r["id"], r["arm"])] = r
    return out


def believed_true(row: dict) -> bool:
    if row.get("expect") == "false" or row.get("dropped") or "atom" in row.get("features", []):
        # A goal captured without some of its hypotheses, or with a subterm
        # abstracted to a variable, may be false as stated.
        return False
    return bool(row.get("orig")) or row.get("source") in TRUE_SOURCES


def message_class(msg: str) -> str:
    first = msg.strip().splitlines()[0] if msg.strip() else ""
    first = re.sub(r"\d+(\.\d+)?", "N", first)
    return first[:100]


def outcome(r: dict, row: dict) -> tuple[str, str]:
    """The outcome of one attempt and, for a decline or error, its message class. A missing
    attempt (`{}`) is `n/a`."""
    if not r:
        return "n/a", ""
    st = r.get("status")
    if st == "proved":
        if row.get("expect") == "false" and r["arm"] not in REFERENCE:
            return "proved-false", ""
        return "proved", ""
    if st in ("timeout", "crash", "n/a"):
        return st, ""
    errs = r.get("errors") or []
    text = "\n".join(errs)
    rest = KERNEL_TIMEOUT.sub("", text)
    if KERNEL.search(rest):
        return "kernel-rejected", message_class(rest)
    if (errs and REFUTED.search(errs[0].lstrip()) and believed_true(row)
            and r["arm"] not in REFERENCE):
        return "refuted-true", message_class(text)
    if HEARTBEATS.search(text) or KERNEL_TIMEOUT.search(text):
        return "declined", "heartbeats"
    if any(e.lstrip().startswith(HEX_PREFIXES) for e in errs) or r["arm"] in REFERENCE:
        return "declined", message_class(text)
    return "error", message_class(text)


def pct(xs: list[float], q: float) -> float | None:
    if not xs:
        return None
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]


def table(rows: list[dict], res: dict, arms: list[str], title: str) -> list[str]:
    out = [f"## {title} ({len(rows)} goals)", "",
           "| arm | family | goals | proved | declined | error | timeout | crash "
           "| median ms | p90 ms | top decline classes |",
           "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|"]
    fams = sorted({r["family"] for r in rows}) + ["all"]
    for arm in arms:
        for fam in fams:
            sel = [r for r in rows if fam == "all" or r["family"] == fam]
            c: Counter = Counter()
            dec: Counter = Counter()
            times = []
            n = 0
            for row in sel:
                r = res.get((row["id"], arm))
                if r is None or r.get("status") == "n/a":
                    continue
                n += 1
                o, cls = outcome(r, row)
                c[o] += 1
                if o == "declined":
                    dec[cls] += 1
                if o == "proved":
                    times.append(r["ms"])
            if not n:
                continue
            med = pct(times, 0.5)
            p90 = pct(times, 0.9)
            top = "; ".join(f"{k} ({v})" for k, v in dec.most_common(2))
            out.append(f"| {arm} | {fam} | {n} | {c['proved']} | {c['declined']} | {c['error']} "
                       f"| {c['timeout']} | {c['crash']} | {med and round(med)} | {p90 and round(p90)} "
                       f"| {top} |")
    return out + [""]


def value_add(rows: list[dict], res: dict, ref: dict, hex_arm: str, title: str,
              out: dict) -> list[str]:
    """Per family: the goals the Hex arm proves and no reference arm does, and the reverse."""
    lines = [f"## Value added over Mathlib's reference arms: {title}", "",
             f"`{hex_arm}` against {', '.join(REFERENCE)} (any of them).", "",
             "| family | goals | Hex proves, Mathlib does not | Mathlib proves, Hex does not | both |",
             "|---|---:|---:|---:|---:|"]
    for fam in sorted({r["family"] for r in rows}) + ["all"]:
        sel = [r for r in rows if fam == "all" or r["family"] == fam]
        h = {r["id"] for r in sel if outcome(res.get((r["id"], hex_arm), {}), r)[0] == "proved"}
        m = {r["id"] for r in sel if any(
            outcome(ref.get((r["id"], x), {}), r)[0] == "proved" for x in REFERENCE)}
        lines.append(f"| {fam} | {len(sel)} | {len(h - m)} | {len(m - h)} | {len(h & m)} |")
        out[fam] = {"hex_only": sorted(h - m), "mathlib_only": sorted(m - h), "both": len(h & m)}
    lines.append("")
    only = out.get("all", {}).get("mathlib_only", [])
    if only:
        lines += ["Mathlib proves, Hex does not:", ""] + [f"- {i}" for i in only] + [""]
    return lines


# A method line of an `rcf` decline that ran out of its budget, after a split goal's branch header
# (`branch <conditions> (i of n branches proved before it): `), whose conditions can wrap onto
# continuation lines, indented past the method column; a method line is indented by two spaces.
# The header ends at its first `(i of n branches proved before it): `, and only the reason after
# it is read: the header is matched in a lookahead and consumed by a backreference, so it is not
# given back to the reason's alternatives. A condition that quotes that text itself, as an
# identifier could, is misread.
STOPPED = re.compile(r"^  (\w+) +(?=\S)"
                     r"(?:(?=(branch (?:.*\n {4,}(?=\S))*?.*?\(\d+ of \d+ branches proved before it\): ))\2)?"
                     r"(?!branch )(stopped at\b.*|kernel check timed out at\b.*|.*exceeds max\w+.*)$", re.M)


def origin(row: dict) -> str:
    return row.get("origin") or row.get("url") or row.get("file") or row["id"].split(":", 1)[-1]


def budget(rows: list[dict], res: dict, hex_arm: str, hex_arms: list[str]) -> list[str]:
    """The goals where the Hex arm ran out of time or heartbeats, with the methods that did.

    A method is named from the decline message, which lists each method's reason,
    and from the per-method arms (`m:<method>`) of the same run where present.
    """
    methods = [x for x in hex_arms if x.startswith("m:")]
    hits: list[tuple[dict, str, list[str]]] = []
    for row in rows:
        r = res.get((row["id"], hex_arm))
        if r is None:
            continue
        o, cls = outcome(r, row)
        if o == "timeout" or (o == "declined" and cls == "heartbeats"):
            text = "\n".join(r.get("errors") or [])
            stopped = sorted({m.group(1) for m in STOPPED.finditer(text)})
            for x in methods:
                ox, cx = outcome(res.get((row["id"], x), {}), row)
                if ox == "timeout" or cx == "heartbeats":
                    stopped.append(f"{x}: {'timeout' if ox == 'timeout' else 'heartbeats'}")
            if o != "timeout" and not STOPPED.search(text):
                # A pinned method's kernel check, which raises the kernel's stop with no method
                # line; otherwise the budget ran out before or between methods, e.g. in
                # preprocessing.
                where = "a kernel check" if KERNEL_TIMEOUT.search(text) else "outside the methods"
                stopped = [where] + stopped
            hits.append((row, o if o == "timeout" else "heartbeats", stopped))
    if not hits:
        return []
    lines = [f"## Where `{hex_arm}` runs out of budget ({len(hits)} goals)", "",
             "| goal | tier | held out | family | outcome | methods out of budget | origin |",
             "|---|---|---|---|---|---|---|"]
    count: Counter = Counter()
    for row, o, stopped in sorted(hits, key=lambda h: (h[1], h[0]["id"])):
        count.update({m.split(":")[-1] if m.startswith("m:") else m for m in
                      (s.split(": ")[0] for s in stopped)})
        lines.append(f"| {row['id']} | {row.get('tier', 'realistic')} | {'yes' if row.get('heldout') else ''} "
                     f"| {row['family']} | {o} | {', '.join(stopped) or '?'} | {origin(row)} |")
    lines += ["", "Goals per method out of budget: "
              + ", ".join(f"{m} {n}" for m, n in count.most_common()), ""]
    return lines


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("results")
    ap.add_argument("--reference", default=None)
    ap.add_argument("--baseline", default=None)
    ap.add_argument("--json", default=None)
    ap.add_argument("--hex", default="rcf", help="the Hex arm the value-add column reads")
    ap.add_argument("--separate", default="zulip-exists",
                    help="groups reported row by row, apart from every count (comma-separated)")
    a = ap.parse_args()
    corpus = [json.loads(l) for l in Path(a.corpus).read_text().splitlines() if l.strip()]
    corpus = [r for r in corpus if not r.get("dup")]
    res = last_results(Path(a.results))
    ref = last_results(Path(a.reference)) if a.reference else {}
    ids = {i for i, _ in res}
    rows = [r for r in corpus if r["id"] in ids]
    by_id = {r["id"]: r for r in rows}
    hex_arms = sorted({arm for _, arm in res})
    lines: list[str] = []
    # Bug classes first.
    bugs = defaultdict(list)
    for (i, arm), r in res.items():
        if i in by_id:
            o, cls = outcome(r, by_id[i])
            if o in BLOCKERS:
                bugs[o].append(f"{i} [{arm}] {cls}")
    lines += ["# Usefulness corpus report", "",
              "Release blockers: " + ", ".join(f"{k} {len(bugs[k])}" for k in BLOCKERS), ""]
    for k in BLOCKERS:
        for b in bugs[k]:
            lines.append(f"- {k}: {b}")
    lines.append("")
    # Results reused from the shared cache (`run_corpus.py --cache`) were computed by an
    # earlier run, so their times are not adjacent to this run's: a time comparison needs
    # a run with `--no-cache`.
    reused: dict[tuple[str, str], list[str]] = defaultdict(list)
    for src in (res, ref):
        for (_, arm), r in src.items():
            if r.get("cached"):
                reused[(arm, r["cached"])].append((r.get("cached_at") or "?")[:10])
    if reused:
        lines += ["Reused from the result cache (times not adjacent to this run's):", ""]
        for (arm, rev), dates in sorted(reused.items()):
            lines.append(f"- {arm}: {len(dates)} results computed at {rev[:12]} "
                         f"on {min(dates)}{'' if min(dates) == max(dates) else ' to ' + max(dates)}")
        lines.append("")
    # A goal with an expected outcome (`expect`: false as stated or as captured, or
    # a decline outside the fragment) is reported apart and kept out of the
    # denominators.
    separate = set(a.separate.split(",")) if a.separate else set()
    watched = [r for r in rows if r.get("group") in separate]
    rows = [r for r in rows if r.get("group") not in separate]
    expected = [r for r in rows if r.get("expect")]
    rows = [r for r in rows if not r.get("expect")]
    metric = [r for r in rows if not r.get("heldout")]
    held = [r for r in rows if r.get("heldout")]
    all_res = {**res, **ref}
    arms = hex_arms + [x for x in REFERENCE if any(k[1] == x for k in ref)]
    for tier_name in sorted({r.get("tier", "realistic") for r in rows}):
        lines += table([r for r in metric if r.get("tier", "realistic") == tier_name], all_res,
                       arms, f"{tier_name}, metric goals")
        lines += table([r for r in held if r.get("tier", "realistic") == tier_name], all_res,
                       arms, f"{tier_name}, held-out goals")
    # Classes of expected outcome: a goal made false by its capture (a corpus artefact, not
    # a property of the source), a goal false as stated, and an expected decline.
    captured = [r for r in expected if r.get("expect") == "false"
                and (r.get("expect_why") or "").startswith("false as captured")]
    stated = [r for r in expected if r.get("expect") == "false" and r not in captured]
    declines = [r for r in expected if r.get("expect") != "false"]
    for title, sel in ((f"Goals false as captured ({len(captured)} goals)", captured),
                       (f"Goals false as stated ({len(stated)} goals)", stated),
                       (f"Goals with an expected decline ({len(declines)} goals)", declines),
                       *((f"Group {g}, row by row", [r for r in watched if r.get("group") == g])
                         for g in sorted(separate))):
        if not sel:
            continue
        lines += [f"## {title}", "",
                  "| goal | expect | arm | outcome | time ms | why |", "|---|---|---|---|---:|---|"]
        for row in sel:
            for arm in arms:
                r = all_res.get((row["id"], arm))
                if r is None or r.get("status") == "n/a":
                    continue
                o, cls = outcome(r, row)
                lines.append(f"| {row['id']} | {row.get('expect', '')} | {arm} | {o}{': ' + cls if cls else ''} "
                             f"| {r.get('ms') and round(r['ms'])} | {row.get('expect_why', '')} |")
        lines.append("")
    summary: dict = {"blockers": {k: len(bugs[k]) for k in BLOCKERS}}
    if ref:
        summary["value_add"] = {}
        for tier_name in sorted({r.get("tier", "realistic") for r in rows}):
            for kind, goals in (("metric", metric), ("held-out", held)):
                sel_t = [r for r in goals if r.get("tier", "realistic") == tier_name]
                if sel_t:
                    lines += value_add(sel_t, res, ref, a.hex, f"{tier_name}, {kind} goals",
                                       summary["value_add"].setdefault(tier_name, {}).setdefault(kind, {}))
    lines += budget(metric + held, res, a.hex, hex_arms)
    if a.baseline:
        base = last_results(Path(a.baseline))
        lines += ["## Against the baseline", ""]
        for arm in hex_arms:
            gained, lost, changed, ratios = [], [], [], []
            for row in metric:
                r, b = res.get((row["id"], arm)), base.get((row["id"], arm))
                if r is None or b is None:
                    continue
                (o, c), (ob, cb) = outcome(r, row), outcome(b, row)
                if o == "proved" and ob != "proved":
                    gained.append(row["id"])
                elif ob == "proved" and o != "proved":
                    lost.append(f"{row['id']} ({o}: {c})")
                elif o == ob == "declined" and c != cb:
                    changed.append(f"{row['id']}: {cb} -> {c}")
                if o == ob == "proved" and b["ms"] > 0:
                    ratios.append(r["ms"] / b["ms"])
            med = statistics.median(ratios) if ratios else None
            lines.append(f"- {arm}: gained {len(gained)}, lost {len(lost)}, decline changed "
                         f"{len(changed)}, median time ratio {med and round(med, 3)} "
                         f"over {len(ratios)} goals")
            for x in lost:
                lines.append(f"  - lost: {x}")
            for x in gained:
                lines.append(f"  - gained: {x}")
            for x in changed[:20]:
                lines.append(f"  - decline: {x}")
        lines.append("")
    print("\n".join(lines))
    if a.json:
        Path(a.json).write_text(json.dumps(summary, indent=1, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
