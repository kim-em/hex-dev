#!/usr/bin/env python3
"""Classify statements by elaborating them once under `import Mathlib`.

    classify.py statements.jsonl classified.jsonl

Each statement becomes `theorem rcfuse_cls_k <statement> := by rcfuse_classify "id"`
in one file per `opens` group. `rcfuse_classify` renders the goal after
`intros` (`RcfUse.renderGoal`) and prints its features; a statement that does
not elaborate gets `"elaborates": false`. The output is the input rows with
`features`, `dropped` (hypotheses that are not real arithmetic) and
`elaborates` added.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import project  # noqa: E402

PROJECT = project.PROJECT


def main() -> None:
    rows = [json.loads(l) for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()]
    project.ensure()
    env = dict(os.environ)
    env["LEAN_PATH"] = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT,
                                      capture_output=True, text=True, check=True).stdout.strip()
    lean = subprocess.run(["lake", "env", "which", "lean"], cwd=PROJECT, capture_output=True,
                          text=True, check=True).stdout.strip()
    groups: dict[tuple, list[dict]] = defaultdict(list)
    for r in rows:
        groups[tuple(r.get("opens", []))].append(r)
    got: dict[str, dict] = {}
    for opens, rs in groups.items():
        src = ["import Mathlib", "import RcfUse.Classify", "set_option maxHeartbeats 400000",
               *[f"open {o}" for o in opens], ""]
        for k, r in enumerate(rs):
            src.append(f'theorem rcfuse_cls_{k} {r["statement"]} := by rcfuse_classify "{r["id"]}"')
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as h:
            h.write("\n".join(src) + "\n")
            path = h.name
        out = subprocess.run([lean, path], cwd=PROJECT, env=env, capture_output=True,
                             text=True).stdout
        os.unlink(path)
        for ln in out.splitlines():
            if ln.startswith("RCFUSE classify "):
                j = json.loads(ln[len("RCFUSE classify "):])
                got[j["id"]] = j["rendered"]
    with open(sys.argv[2], "w") as h:
        for r in rows:
            g = got.get(r["id"])
            r = dict(r, elaborates=g is not None)
            if g is not None:
                r.update(features=g["feats"], dropped=g["dropped"], rendered=g["statement"])
            h.write(json.dumps(r, ensure_ascii=False) + "\n")
    print(f"{len(got)} of {len(rows)} elaborate")


if __name__ == "__main__":
    main()
