#!/usr/bin/env python3
"""Assemble the corpus from the captured and classified goals.

    build_corpus.py <capture dir> <classified dir> <mathlib root> <out dir>

Writes `<out dir>/corpus.jsonl` and `<out dir>/scope.json`. Each goal has a
`group`:

- `mathlib-nlinarith`, `mathlib-linear_combination`: call sites whose rendered
  goal is polynomial (features at most `div_num`), deduplicated by statement.
  Real-valued subterms outside the language (`f x`, `‖v‖`, `↑n`,
  `Real.log x`, …) are generalized to fresh variables, as `nlinarith` treats
  them as atoms; a `Nat.cast` atom keeps the hypothesis `0 ≤ t`. `atoms` says
  whether a goal was generalized. `orig` is the original call; `hints` records
  whether it passed hint terms. `opens` are the file's `open` lines and the
  namespaces enclosing the call, so the original call's names resolve.
- `mathlib-routine`: a seeded sample of 100 polynomial `linarith` and
  `positivity` goals from the same files.
- `mathlib-near`: a seeded sample of 60 call sites whose goal is real
  arithmetic with `abs`, `max`/`min`, division, `Real.sqrt`, `π` or `rpow`.
- `minif2f`, `compfiles`, `archive`: statements that elaborate, keep every
  hypothesis, and are real arithmetic after `intros` (`fragment` is
  `polynomial` or `near-polynomial`).
- `zulip`, `constants`: the hand-collected sets (`<classified dir>/zulip.jsonl`
  and `constants.jsonl`, classified from the rows of the previous corpus).

A goal with a feature `other:*` or `type:*`, or with a metavariable, is out of
scope and counted in `scope.json`.
"""
from __future__ import annotations

import json
import random
import re
import sys
from collections import Counter
from pathlib import Path

NEAR = {"abs", "max", "div", "sqrt", "pi", "rpow", "decimal", "div_num", "atom"}


def fragment(feats: list[str]) -> str:
    if any(f.startswith(("other:", "type:")) or f in ("pow_var", "nonreal_exponent",
                                                      "transcendental") for f in feats):
        return "out"
    if all(f in ("div_num", "atom") for f in feats):
        return "polynomial"
    if all(f in NEAR for f in feats):
        return "near-polynomial"
    return "out"


def file_context(path: Path, line: int) -> list[str]:
    opens: list[str] = []
    ns: list[str] = []
    for k, ln in enumerate(path.read_text().splitlines(), 1):
        if k >= line:
            break
        m = re.match(r"^open (.*)$", ln)
        if m and " in" not in ln and not ln.rstrip().endswith(" in"):
            opens.append(m.group(1).strip())
        m = re.match(r"^namespace (\S+)", ln)
        if m:
            ns.append(m.group(1))
        m = re.match(r"^end (\S+)", ln)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
    full = []
    acc = ""
    for n in ns:
        acc = f"{acc}.{n}" if acc else n
        full.append(acc)
    return full + opens


def main() -> None:
    cap, cls, mroot, out = (Path(p) for p in sys.argv[1:5])
    out.mkdir(parents=True, exist_ok=True)
    corpus: list[dict] = []
    scope: Counter = Counter()
    sites = []
    for f in sorted(cap.glob("*.jsonl")):
        rel = f.name[: -len(".jsonl")].replace("__", "/")
        for l in f.read_text().splitlines():
            if l.strip():
                j = json.loads(l)
                j["rel"] = rel
                sites.append(j)
    seen: set[str] = set()
    ids: Counter = Counter()
    groups: dict[str, list[dict]] = {"mathlib": [], "routine": [], "near": []}
    for j in sites:
        r = j["rendered_atoms"]
        st = r["statement"]
        tac = j["tactic"]
        frag = fragment(r["feats"])
        if "?m" in st or "?_" in st:
            frag = "out"
        scope[(tac, frag)] += 1
        if frag == "out":
            continue
        key = st
        if key in seen:
            continue
        seen.add(key)
        base = f"mathlib:{j['rel']}:{j['line']}:{j['col']}"
        ids[base] += 1
        rid = base if ids[base] == 1 else f"{base}#{ids[base]}"
        row = {"id": rid, "source": "mathlib",
               "statement": st[len("example"):].strip(), "features": r["feats"],
               "dropped": r["dropped"], "fragment": frag, "tactic": tac,
               "atoms": "atom" in r["feats"], "goal_pp": j["goal_pp"],
               "orig": j["call"].strip(), "hints": "[" in j["call"],
               "opens": file_context(mroot / j["rel"], j["line"])}
        if tac in ("nlinarith", "linear_combination") and frag == "polynomial":
            row["group"] = f"mathlib-{tac}"
            groups["mathlib"].append(row)
        elif tac in ("linarith", "positivity") and frag == "polynomial":
            row["group"] = "mathlib-routine"
            groups["routine"].append(row)
        else:
            row["group"] = "mathlib-near"
            groups["near"].append(row)
    rng = random.Random(0)
    for name, rows, cap_n in [("mathlib", groups["mathlib"], 10**9),
                              ("mathlib-routine", groups["routine"], 100),
                              ("mathlib-near", groups["near"], 60)]:
        if len(rows) > cap_n:
            rows = sorted(rng.sample(rows, cap_n), key=lambda r: r["id"])
        corpus.extend(rows)
    comp = []
    for k in ("minif2f", "compfiles", "archive"):
        for l in (cls / f"{k}.jsonl").read_text().splitlines():
            r = json.loads(l)
            frag = fragment(r.get("features", ["other:noelab"])) if r["elaborates"] else "out"
            if r.get("dropped", 0) > 0:
                frag = "out"
            scope[(k, frag if r["elaborates"] else "does not elaborate")] += 1
            if frag == "out":
                continue
            comp.append({**r, "group": k, "fragment": frag})
    corpus.extend(comp)
    for k in ("zulip", "constants"):
        rows = []
        for l in (cls / f"{k}.jsonl").read_text().splitlines():
            r = json.loads(l)
            r["group"] = k
            r["fragment"] = fragment(r.get("features", [])) if r["elaborates"] else "out"
            if r.get("dropped", 0) > 0 and r["fragment"] != "out":
                r["fragment"] = "out"
            scope[(k, r["fragment"])] += 1
            rows.append(r)
        corpus.extend(rows)
    with (out / "corpus.jsonl").open("w") as h:
        for r in corpus:
            h.write(json.dumps(r, ensure_ascii=False) + "\n")
    (out / "scope.json").write_text(json.dumps(
        {f"{a} / {b}": n for (a, b), n in sorted(scope.items())}, indent=1))
    for k, v in sorted(scope.items()):
        print(k, v)
    print({k: len(v) for k, v in groups.items()}, "competition", len(comp))


if __name__ == "__main__":
    main()
