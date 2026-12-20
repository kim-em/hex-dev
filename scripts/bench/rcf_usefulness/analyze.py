#!/usr/bin/env python3
"""Summarise corpus results.

    analyze.py corpus.jsonl attempts.jsonl summary.json

Reads the goals of `corpus.jsonl` and the attempts of `results.jsonl`
(`run_corpus.py`), and writes per-goal outcomes plus summary tables to
`out.json`. It prints the markdown tables used in the report.

A goal's category compares `rcf` with `nlinarith` (no hints): `rcf only`,
`both`, `nlinarith only`, `neither`. `std` is the routine workflow
`first | positivity | (norm_num; done) | nlinarith`. For goals with an original
proof, the `orig` replay is a control on the standalone rendering: when it
fails and no other arm proves the rendered goal either, the rendering may have
lost a needed hypothesis (or the original call cannot be replayed out of
context), so the goal is reported as `unverified` and not counted in the
categories. Excluding them removes only `neither` goals.
"""
from __future__ import annotations

import json
import re
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path

CATS = ["rcf only", "both", "nlinarith only", "neither"]


def method_lines(errs: list[str]) -> dict[str, str]:
    """The per-method lines of the front-end's error: method -> reason."""
    out: dict[str, str] = {}
    cur = None
    for e in errs:
        for ln in e.splitlines():
            m = re.match(r"^(rcf|psatz|virtual_subst|nra|cad): (.*)$", ln)
            if m and m.group(2) != "no method proved the goal.":
                cur = m.group(1)
                out[cur] = m.group(2)
            elif cur and ln.startswith("  "):
                out[cur] += " " + ln.strip()
    return out


def failure_kind(errs: list[str], status: str) -> tuple[str, str]:
    """(group, detail) of an `rcf` failure."""
    if status == "timeout":
        return "timeout", "no result within 60 s"
    if status == "crash":
        return "crash", ""
    ms = method_lines(errs)
    text = " ".join(ms.values()) or "\n".join(errs)
    m = re.search(r"not polynomial: it contains (.*)", text)
    if "missing rcf_constant registration" in text:
        return "unsupported", "π without a user registration"
    if "undeclared real parameter" in text:
        return "unsupported", "division by a variable (reported as an undeclared real parameter)"
    m2 = re.search(r"unsupported polynomial expression\s+(\S.*?)(?: nra:| cad:|$)", text)
    if m2:
        t = m2.group(1)
        kind = ("division" if "⁻¹" in t or "/" in t else "abs" if "|" in t else
                "max/min" if t.startswith(("min", "max")) else "cast" if "↑" in t else t[:30])
        return "unsupported", f"unsupported expression: {kind}"
    if m:
        t = m.group(1)
        kind = ("Real.sqrt" if "√" in t else "real or variable exponent" if "^" in t else
                "π" if "π" in t else t[:30])
        return "unsupported", f"not polynomial: {kind}"
    raw = "\n".join(errs)
    if ("without the hypotheses it did not use" in raw
            and not raw.startswith("rcf: the goal is false")):
        # The methods decided the goal without some hypotheses and said so.
        m3 = re.search(r"Not used:\n[^\n]*\n\s+([^\n]*)", raw)
        return "dropped hypotheses", "named the unused hypotheses" + (
            f": {m3.group(1).strip()}" if m3 else "")
    if raw.startswith("rcf: the goal is false"):
        return "false verdict", "rcf reported the goal false"
    if all(v.startswith("not applicable") for v in ms.values()) and ms:
        return "unsupported", "no method applicable: " + "; ".join(sorted(set(ms.values())))[:80]
    failed = [f"{k}: {v}" for k, v in ms.items() if v.startswith("failed")]
    return "method failure", (failed[0] if failed else text)[:160]


def med(xs: list[float]) -> float | None:
    return round(statistics.median(xs), 1) if xs else None


def main() -> None:
    corpus, res, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    goals: dict[str, dict] = {}
    for l in corpus.read_text().splitlines():
        if l.strip():
            g = json.loads(l)
            goals[g["id"]] = g
    att: dict[str, dict[str, dict]] = defaultdict(dict)
    for l in res.read_text().splitlines():
        if l.strip():
            a = json.loads(l)
            if a["id"] in goals:
                att[a["id"]][a["arm"]] = a
    per = []
    for gid, g in goals.items():
        a = att.get(gid, {})
        if "rcf" not in a or "nlinarith" not in a:
            continue
        ok = {k: v.get("status") == "proved" for k, v in a.items()}
        cat = CATS[[ok["rcf"] and not ok["nlinarith"], ok["rcf"] and ok["nlinarith"],
                    not ok["rcf"] and ok["nlinarith"], True].index(True)]
        o = a.get("orig")
        if o is None or o.get("status") == "n/a":
            control = None
        elif o.get("status") == "proved":
            control = "ok"
        elif any(ok.get(k) for k in ("rcf", "nlinarith", "std")):
            control = "failed, goal proved by another arm"
        else:
            control = "failed"
        feats = g.get("features", [])
        r = {"id": gid, "source": g["source"], "group": g.get("group", g["source"]),
             "fragment": g.get("fragment"), "atoms": g.get("atoms"), "dropped": g.get("dropped"),
             "statement": g["statement"], "features": feats, "category": cat,
             "control": control, "hints": g.get("hints"), "orig_call": g.get("orig")}
        for arm, v in a.items():
            r[arm] = {k: v.get(k) for k in ("status", "ms", "errors", "axioms")}
        if not ok["rcf"]:
            r["rcf_failure"], r["rcf_failure_detail"] = failure_kind(
                a["rcf"].get("errors") or [], a["rcf"]["status"])
            if r["rcf_failure"] == "false verdict":
                other = any(ok.get(k) for k in ("nlinarith", "std", "orig"))
                nonpoly = [f for f in feats if f not in ("div_num", "atom")]
                if nonpoly and not g["statement"].lstrip().startswith(":"):
                    r["rcf_failure_detail"] = ("reported false after dropping hypotheses outside "
                                               "the polynomial fragment (" +
                                               ", ".join(sorted(nonpoly)) + ")")
                elif control == "failed" or (g.get("dropped") or 0) > 0 and not other:
                    r["rcf_failure_detail"] = "standalone rendering lost a needed hypothesis"
                elif other:
                    r["rcf_failure_detail"] = "reported false on a goal another arm proves"
                else:
                    r["rcf_failure_detail"] = "goal false as stated, or no arm proves it"
        per.append(r)
    summary = {}
    for grp in sorted({r["group"] for r in per}):
        rs = [r for r in per if r["group"] == grp and r["control"] != "failed"]
        lossy = sum(1 for r in per if r["group"] == grp and r["control"] == "failed")
        c = Counter(r["category"] for r in rs)

        def times(arm: str) -> list[float]:
            return [r[arm]["ms"] for r in rs if arm in r and r[arm]["status"] == "proved"]

        both = [r for r in rs if r["category"] == "both"]
        ratio = [r["rcf"]["ms"] / r["nlinarith"]["ms"] for r in both if r["nlinarith"]["ms"]]
        summary[grp] = {
            "goals": len(rs), "control_failed": lossy, **{k: c.get(k, 0) for k in CATS},
            "rcf_median_ms": med(times("rcf")), "nlinarith_median_ms": med(times("nlinarith")),
            "both_ratio_median": round(statistics.median(ratio), 2) if ratio else None,
            "std_proved": sum(1 for r in rs if r.get("std", {}).get("status") == "proved"),
            "rcf_not_std": sum(1 for r in rs if r["rcf"]["status"] == "proved" and
                               r.get("std", {}).get("status") != "proved"),
            "std_not_rcf": sum(1 for r in rs if r["rcf"]["status"] != "proved" and
                               r.get("std", {}).get("status") == "proved"),
            "rcf_timeouts": sum(1 for r in rs if r["rcf"]["status"] == "timeout"),
            "nlinarith_timeouts": sum(1 for r in rs if r["nlinarith"]["status"] == "timeout"),
            "orig_attempted": sum(1 for r in rs if r["control"] is not None),
            "orig_proved": sum(1 for r in rs if r["control"] == "ok"),
            "rcf_proved_by_deadline": {d: sum(1 for t in times("rcf") if t <= d * 1000)
                                       for d in (1, 10, 60)},
            "nlinarith_proved_by_deadline": {d: sum(1 for t in times("nlinarith")
                                                    if t <= d * 1000) for d in (1, 10, 60)},
            "rcf_failures": dict(Counter(r.get("rcf_failure") for r in rs
                                         if r.get("rcf_failure"))),
            "rcf_failure_details": dict(Counter(f"{r['rcf_failure']}: {r['rcf_failure_detail']}"
                                                for r in rs if r.get("rcf_failure"))),
            "fragments": dict(Counter(f"{r['fragment']} / {r['category']}" for r in rs)),
            "rcf_pi_proved": sum(1 for r in rs if r.get("rcf+pi", {}).get("status") == "proved"),
        }
    out.write_text(json.dumps({"summary": summary, "goals": per}, ensure_ascii=False, indent=1))
    def ms(x: float | None) -> str:
        return "–" if x is None else (f"{x / 1000:.1f} s" if x >= 1000 else f"{x:.0f} ms")

    print("| Source | Goals | Unverified | rcf only | both | nlinarith only | neither | "
          "rcf median | nlinarith median | rcf ÷ nlinarith (both) | std | orig |")
    print("| --- | " + "--- | " * 11)
    for grp, s in summary.items():
        orig = f"{s['orig_proved']}/{s['orig_attempted']}" if s["orig_attempted"] else "–"
        ratio = "–" if s["both_ratio_median"] is None else f"{s['both_ratio_median']}×"
        print(f"| {grp} | {s['goals']} | {s['control_failed']} | {s['rcf only']} | {s['both']} | "
              f"{s['nlinarith only']} | {s['neither']} | {ms(s['rcf_median_ms'])} | "
              f"{ms(s['nlinarith_median_ms'])} | {ratio} | {s['std_proved']} | {orig} |")

if __name__ == "__main__":
    main()
