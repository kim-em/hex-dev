#!/usr/bin/env python3
"""Extract competition problem statements as `example` signatures.

    extract_statements.py minif2f <miniF2F-lean4 root> out.jsonl
    extract_statements.py compfiles <compfiles root> out.jsonl
    extract_statements.py archive <mathlib root> out.jsonl

Each line of the output is {id, source, file, statement, opens}; `statement` is
the text after the declaration name up to `:=`, so `example <statement> := …`
restates the problem. Only files mentioning `ℝ` are read; whether a statement
is a real-arithmetic goal is decided later by elaboration
(`RcfUse.Capture`'s `rcfuse_classify`).
"""
import json
import re
import sys
from pathlib import Path

DECL = {"minif2f": r"theorem", "compfiles": r"problem", "archive": r"theorem"}


def statement_after(text: str, start: int) -> str | None:
    """Text from `start` to the first `:=` at bracket depth 0."""
    depth = 0
    i = start
    while i < len(text) - 1:
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == ":" and text[i + 1] == "=" and depth == 0:
            return text[start:i].strip()
        i += 1
    return None


def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", " ", s)


def opens_before(text: str, pos: int) -> list[str]:
    return [m.group(1).strip() for m in re.finditer(r"^open (.*)$", text[:pos], re.M)
            if "in" not in m.group(1).split()]


def main() -> None:
    kind, root, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    if kind == "minif2f":
        files = sorted((root / "MiniF2F").glob("*/*.lean"))
    elif kind == "compfiles":
        files = sorted((root / "Compfiles").glob("*.lean"))
    else:
        files = sorted((root / "Archive" / "Imo").glob("*.lean"))
    rows = []
    for f in files:
        text = f.read_text()
        if "ℝ" not in text:
            continue
        if kind == "compfiles" and re.search(r"^\s*(noncomputable )?determine ", text, re.M):
            continue
        pat = re.compile(rf"^{DECL[kind]} (\S+)", re.M)
        for m in pat.finditer(text):
            name = m.group(1)
            if kind == "archive" and not re.match(r"imo\d{4}_q\d+$", name):
                continue
            st = statement_after(text, m.end())
            if st is None or "ℝ" not in st:
                continue
            sub = f.parent.name if kind == "minif2f" else ""
            rows.append({"id": f"{kind}:{sub + '/' if sub else ''}{name}", "source": kind,
                         "file": str(f.relative_to(root)), "statement": " ".join(strip_comments(st).split()),
                         "opens": opens_before(text, m.start())})
    with out.open("w") as h:
        for r in rows:
            h.write(json.dumps(r, ensure_ascii=False) + "\n")
    print(f"{len(rows)} statements from {len(files)} files")


if __name__ == "__main__":
    main()
