#!/usr/bin/env python3
"""Tag the usefulness corpus with the fields the release metric reads.

    tag_corpus.py reports/data/rcf-usefulness/corpus.jsonl

Rewrites the corpus in place, adding to every goal:

- `key`: a hash of the goal with its binder and hypothesis names replaced by
  positional ones and its hypotheses sorted, so two goals that differ only in
  names share a key (`--check` reports duplicate keys);
- `family`: the kind of goal, from its statement and its original proof:
  `qe` (a quantifier in the conclusion), `positivity` (closed by `positivity`
  in the source), `eq` (an equation), or `nra` (any other inequality);
- `tier`: `realistic` when the goal has at most 6 variables, at most 10
  hypotheses, no exponent above 6 and no numeral above 64 bits, `large`
  otherwise; a field already set to `perf` is kept;
- `heldout`: whether the key's hash falls in the held-out fifth, drawn when the
  goal is first tagged and kept after that;
- `dup`: on a goal whose key an earlier goal has, that goal's `id` (the
  report counts only the first).

The other fields are recomputed from the statement on every run, so they follow
any edit of a goal.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

IDENT = re.compile(r"[A-Za-z_\u0370-\u03ff\u1f00-\u1fff][A-Za-z0-9_'\u2080-\u2089\u0370-\u03ff]*")
BINDER = re.compile(r"\(([^():]+):([^()]*(?:\([^()]*\)[^()]*)*)\)")
KEYWORDS = {"Real", "sqrt", "pi", "exp", "log", "abs", "max", "min", "Nat", "Int", "Rat"}


def split_statement(st: str) -> tuple[list[tuple[list[str], str]], str]:
    """The binders `(names : type)` before the top-level colon, and the conclusion."""
    depth = 0
    for i, ch in enumerate(st):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            head, concl = st[:i], st[i + 1:]
            break
    else:
        return [], st
    binders = [(m.group(1).split(), m.group(2).strip()) for m in BINDER.finditer(head)]
    return binders, concl.strip()


def shape(st: str) -> tuple[int, int, str]:
    """Variables, hypotheses, and the alpha-normalized text of a statement."""
    binders, concl = split_statement(st)
    rename: dict[str, str] = {}
    nvars = nhyps = 0
    hyps: list[str] = []
    for names, ty in binders:
        is_var = bool(re.fullmatch(r"[ℝℚℤℕ]|Real|Rat|Int|Nat", ty))
        for n in names:
            if is_var:
                rename[n] = f"v{nvars}"
                nvars += 1
            else:
                rename[n] = "h"
                nhyps += 1
                hyps.append(ty)

    def norm(s: str) -> str:
        s = IDENT.sub(lambda m: rename.get(m.group(0), m.group(0)), s)
        return re.sub(r"\s+", " ", s).strip()

    text = " ; ".join(sorted(norm(h) for h in hyps)) + " ⊢ " + norm(concl)
    return nvars, nhyps, text


def family(row: dict) -> str:
    _, concl = split_statement(row["statement"])
    if "∃" in concl or "∀" in concl:
        return "qe"
    if row.get("tactic") == "positivity" or (row.get("orig") or "").startswith("positivity"):
        return "positivity"
    if re.search(r"(?<![<>≤≥≠!])=(?!=)", concl) and not re.search(r"[<>≤≥≠]", concl):
        return "eq"
    return "nra"


def tier(row: dict, nvars: int, nhyps: int) -> str:
    if row.get("tier") == "perf":
        return "perf"
    st = row["statement"]
    exps = [int(e) for e in re.findall(r"\^\s*\(?\s*(\d+)", st)]
    nums = [int(n) for n in re.findall(r"\d+", st)]
    if (nvars > 6 or nhyps > 10 or (exps and max(exps) > 6)
            or (nums and max(nums).bit_length() > 64)):
        return "large"
    return "realistic"


def tag(row: dict) -> dict:
    nvars, nhyps, text = shape(row["statement"])
    if row.get("goal_pp"):
        # A goal captured inside a proof: its local context is part of the goal.
        text += " | " + re.sub(r"\s+", " ", row["goal_pp"]).strip()
    key = hashlib.sha256(text.encode()).hexdigest()[:16]
    # Held-out membership is drawn once, when a goal enters the corpus, and kept through any
    # later edit of the goal (a capture fix, say), so no goal moves between the two sets.
    held = row["heldout"] if "heldout" in row else int(key, 16) % 5 == 0
    return {**row, "key": key, "family": family(row), "tier": tier(row, nvars, nhyps),
            "heldout": held}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("corpus")
    ap.add_argument("--check", action="store_true", help="report duplicate keys and exit")
    a = ap.parse_args()
    path = Path(a.corpus)
    rows = [tag(json.loads(l)) for l in path.read_text().splitlines() if l.strip()]
    seen: dict[str, str] = {}
    dups = []
    for r in rows:
        r.pop("dup", None)
        if r["key"] in seen:
            dups.append((seen[r["key"]], r["id"]))
            r["dup"] = seen[r["key"]]
        seen.setdefault(r["key"], r["id"])
    for x, y in dups:
        print(f"duplicate key: {x} and {y}", file=sys.stderr)
    if a.check:
        sys.exit(0)
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows))
    from collections import Counter
    print(f"{len(rows)} goals, {len(dups)} duplicate keys")
    print("family:", dict(Counter(r["family"] for r in rows)))
    print("tier:", dict(Counter(r["tier"] for r in rows)))
    print("held out:", sum(r["heldout"] for r in rows))


if __name__ == "__main__":
    main()
