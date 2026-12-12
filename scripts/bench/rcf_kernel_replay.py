#!/usr/bin/env python3
"""Kernel replay timing for `rcf` certificates, with paired encoding arms.

Each run appends one `#rcf_kernel` command per corpus goal to the prelude
`scripts/bench/RcfKernelReplay.lean` and runs it with `lake env lean` inside a
checkout. The prelude times compiled certificate construction, quotation and,
for every requested arm, one fresh `Lean.Kernel.check` of the proof of
`Certificate.check s c = true`. In-process arms alternate `AB`/`BA` order over
rounds.

Passing several `--tree LABEL=PATH` checkouts compares builds of the library
(for example `origin/main` against a branch): blocks alternate the tree order
`AB`, `BA`, ... and each block runs every goal in every tree. The prelude
from this checkout is used for all trees, so it must only use API present in
each of them.

The measured process is pinned to one automatically selected CPU
(`idle_core.pick`). Every completed sample is retained in the JSONL output; the
summary reports per-goal medians and paired ratios.

Example:

    python3 scripts/bench/rcf_kernel_replay.py --arms decide,refl,mk,raw \\
        --rounds 4 --out /tmp/rcfk.jsonl
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.idle_core import pick  # noqa: E402
from scripts.bench import neutral  # noqa: E402

PRELUDE = ROOT / "scripts" / "bench" / "RcfKernelReplay.lean"

EXAMPLES = [
    ("quadratic", "∀ x : ℝ, x ^ 2 + 1 > 0"),
    ("witness", "∃ x : ℝ, x ^ 2 = 2"),
    ("odd_nonneg", "∀ x : ℝ, 0 ≤ x → x ^ 3 + x ≥ 0"),
    ("amgm", "∀ x : ℝ, 0 < x → x ^ 2 + 1 ≥ 2 * x"),
    ("quartic", "∀ x : ℝ, x ^ 2 ≤ 1 → x ^ 4 - x ^ 2 ≤ 0"),
    ("cubic_root", "∃ x : ℝ, x ^ 3 - x - 1 = 0 ∧ 1 < x ∧ x < 2"),
    ("no_root", "∀ x : ℝ, x ^ 2 + 2 * x + 2 ≠ 0"),
    ("ioc_root", "∃ x : ℝ, x ∈ Set.Ioc (1 : ℝ) 2 ∧ x ^ 3 - x - 1 = 0"),
    ("ioc_bound", "∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 → x ≤ 1"),
]


def corpus(roots: list[int], atoms: list[int], powers: list[int]):
    """(name, family, parameter, goal) for the fixed examples and the ladders."""
    goals = [(name, "example", 0, goal) for name, goal in EXAMPLES]
    for n in roots:
        product = " * ".join(f"(x - {i})" for i in range(1, n + 1))
        goals.append((f"roots{n}", "roots", n, f"∀ x : ℝ, {product} = 0 → x ≥ 1"))
    for m in atoms:
        tail = "".join(f" ∨ x ^ 2 < {k}" for k in range(2, m + 1))
        goals.append((f"atoms{m}", "atoms", m, f"∀ x : ℝ, x ^ 2 < 1 ∨ x ^ 2 ≥ 1{tail}"))
    for d in powers:
        goals.append((f"pow{d}", "pow", d, f"∃ x : ℝ, x ^ {d} = 2"))
    return goals


def source(goals) -> str:
    lines = [PRELUDE.read_text(), ""]
    for name, family, param, goal in goals:
        lines.append(f'#rcf_kernel {name} "{family}" {param} : {goal}')
    return "\n".join(lines) + "\n"


def run_tree(tree: Path, text: str, cpu: int,
             env: dict[str, str]) -> tuple[list[dict], int]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as handle:
        handle.write(text)
        path = handle.name
    try:
        proc = subprocess.run(
            ["taskset", "-c", str(cpu), "lake", "env", "lean", path],
            cwd=tree, env=env, capture_output=True, text=True, check=False)
    finally:
        os.unlink(path)
    rows = [json.loads(line[5:]) for line in proc.stdout.splitlines()
            if line.startswith("RCFK ")]
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout[-4000:] + proc.stderr[-4000:])
    return rows, proc.returncode


def revision(tree: Path) -> str:
    proc = subprocess.run(["git", "rev-parse", "HEAD"], cwd=tree,
                          capture_output=True, text=True, check=False)
    return proc.stdout.strip() if proc.returncode == 0 else "unknown"


def summarize(rows: list[dict]) -> None:
    keys = sorted({(r["tree"], r["arm"]) for r in rows})
    goals = list(dict.fromkeys(r["goal"] for r in rows))
    base = keys[0]
    print("median kernel ms per goal; ratio = arm / " + "/".join(base))
    print("goal".ljust(12) + "".join(f"{t}:{a}".rjust(22) for t, a in keys))
    for goal in goals:
        cells = []
        med = {}
        for key in keys:
            values = [r["kernel_ns"] / 1e6 for r in rows
                      if r["goal"] == goal and (r["tree"], r["arm"]) == key]
            med[key] = statistics.median(values) if values else float("nan")
        for key in keys:
            ratio = med[key] / med[base] if med[base] else float("nan")
            cells.append(f"{med[key]:10.1f} ({ratio:5.2f}x)".rjust(22))
        print(goal.ljust(12) + "".join(cells))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tree", action="append", default=[],
                        help="LABEL=PATH checkout to measure (default: this checkout)")
    parser.add_argument("--arms", default="decide,refl")
    parser.add_argument("--rounds", type=int, default=4,
                        help="in-process rounds per goal (even, alternating AB/BA)")
    parser.add_argument("--blocks", type=int, default=2,
                        help="process blocks; tree order alternates AB/BA")
    parser.add_argument("--roots", default="2,4,6,8,10")
    parser.add_argument("--atoms", default="1,2,3,4,5")
    parser.add_argument("--powers", default="2,4,8,16,32")
    parser.add_argument("--only", default="", help="comma-separated goal names")
    parser.add_argument("--no-negative", action="store_true",
                        help="skip the rejected `= false` control")
    parser.add_argument("--cpu", type=int, default=None)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    parse = lambda s: [int(x) for x in s.split(",") if x]  # noqa: E731
    goals = corpus(parse(args.roots), parse(args.atoms), parse(args.powers))
    if args.only:
        wanted = set(args.only.split(","))
        goals = [g for g in goals if g[0] in wanted]
    trees = [tuple(t.split("=", 1)) for t in args.tree] or [("here", str(ROOT))]
    cpu = args.cpu if args.cpu is not None else pick()
    env = dict(os.environ, RCFK_ARMS=args.arms, RCFK_ROUNDS=str(args.rounds),
               RCFK_NEGATIVE="0" if args.no_negative else "1")
    text = source(goals)
    meta = {"host": neutral.host(), "cpu": cpu, "arms": args.arms,
            "rounds": args.rounds, "blocks": args.blocks,
            "trees": {label: {"path": path, "revision": revision(Path(path))}
                      for label, path in trees},
            "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    rows: list[dict] = []
    with args.out.open("w") as out:
        out.write(json.dumps({"meta": meta}) + "\n")
        for block in range(args.blocks):
            order = trees if block % 2 == 0 else list(reversed(trees))
            for position, (label, path) in enumerate(order):
                emitted, code = run_tree(Path(path), text, cpu, env)
                for row in emitted:
                    row.update(tree=label, block=block, tree_position=position, cpu=cpu)
                    rows.append(row)
                    out.write(json.dumps(row) + "\n")
                out.flush()
                if code != 0:
                    # Completed samples are kept; the failure is recorded.
                    out.write(json.dumps({"failed": {"tree": label, "block": block,
                                                     "exit": code}}) + "\n")
                    summarize(rows)
                    raise SystemExit(f"lean failed in {path} (exit {code})")
    summarize(rows)


if __name__ == "__main__":
    main()
