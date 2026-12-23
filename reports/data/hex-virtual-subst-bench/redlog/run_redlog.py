#!/usr/bin/env python3
"""Descriptive Redlog timings on HexVirtualSubst bench ladders.

For each ladder and k, builds the same input as the bench's prep (bench/HexVirtualSubst/Bench.lean)
as a REDUCE formula, runs `rlqe` once in a fresh `redcsl -w` process and records the CPU time
REDUCE reports around the call (`lisp time()`, milliseconds), the wall time of the process, the
number of atomic formulas of the answer (`rlatnum`) and the answer itself. Each process runs
under its own 32G memory scope without swap, pinned to one CPU chosen by
scripts/bench/idle_core.py, one at a time, with a fixed timeout. Usage, from the repository root:

    python3 -I reports/data/hex-virtual-subst-bench/redlog/run_redlog.py <redcsl> <timeout-s>
"""
import json
import re
import subprocess
import sys
import time
from pathlib import Path

OUT = Path("reports/data/hex-virtual-subst-bench/redlog")


def mono(xs, es):
    return "*".join(f"{x}^{e}" if e > 1 else x for x, e in zip(xs, es) if e) or "1"


def poly(xs, terms):
    return "(" + " + ".join(f"({c})*{mono(xs, es)}" for es, c in terms) + ")"


def conj(atoms):
    return "(" + " and ".join(atoms) + ")"


def unit(k, j, e=1):
    return [e if l == j else 0 for l in range(k)]


def chain(k):
    xs = [f"x{i}" for i in range(k)]
    atoms = [f"({xs[0]} > 0)"] + [f"({xs[j + 1]} - {xs[j]} > 0)" for j in range(k - 1)] + [f"(1 - {xs[k - 1]} > 0)"]
    return xs, xs, conj(atoms)


def blocks(k):
    xs = [f"x{i}" for i in range(k)]
    return xs, xs, conj([f"({xs[j]}^2 - {j + 1} < 0)" for j in range(k)])


def affine(k):
    # coordinates (y, x) = (x0, x1); eliminate x1
    return ["x0", "x1"], ["x1"], conj([f"(x1 - {i + 1}*x0 > 0)" for i in range(k)])


CMPS = [">", ">=", "<", "<="]


def roots(k):
    xs = ["x0", "x1"]
    atoms = []
    for i in range(k):
        terms = [([2, 0], 1), ([1, 2], 1), ([1, 1], 1), ([0, 2], i + 1), ([0, 1], 2 * i + 3), ([0, 0], -(i + 1))]
        atoms.append(f"({poly(xs, terms)} {CMPS[i % 4]} 0)")
    return xs, ["x1"], conj(atoms)


LADDERS = {
    "qeChain": (chain, [4, 8, 16, 32, 64]),
    "qeBlocks": (blocks, [4, 8, 16, 32, 64]),
    "elim": (affine, [8, 16, 32, 64, 128]),
    "roots": (roots, [1, 2, 4, 8, 16, 32, 64, 128]),
}


def sentence(xs, bound, body):
    f = body
    for x in reversed(bound):
        f = f"ex({x}, {f})"
    return f


def main():
    redcsl, timeout = sys.argv[1], int(sys.argv[2])
    sys.path.insert(0, "scripts/bench")
    import idle_core
    cpu = idle_core.pick()
    rows = []
    for name, (build, ks) in LADDERS.items():
        for k in ks:
            xs, bound, body = build(k)
            script = (
                "off nat$ load_package redlog$ rlset ofsf$\n"
                "lisp setq(hext0, time())$\n"
                f"hexr := rlqe({sentence(xs, bound, body)})$\n"
                "lisp setq(hext1, time())$\n"
                'lisp prin2t list("@@T", difference(hext1, hext0))$\n'
                'write "@@N ", rlatnum hexr$\n'
                'write "@@R ", hexr$\n'
                "quit$\n"
            )
            base = OUT / f"{name}-{k}"
            base.with_suffix(".red").write_text(script)
            cmd = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=32G", "-p", "MemorySwapMax=0",
                   "timeout", str(timeout), "taskset", "-c", str(cpu), redcsl, "-w"]
            t0 = time.monotonic()
            proc = subprocess.run(cmd, input=script, capture_output=True, text=True)
            wall = time.monotonic() - t0
            base.with_suffix(".out").write_text(proc.stdout + proc.stderr)
            row = {"ladder": name, "k": k, "cpu": cpu, "exit": proc.returncode, "wall_s": round(wall, 3)}
            if proc.returncode == 124:
                row["status"] = f"timeout after {timeout} s"
            else:
                lines = proc.stdout.splitlines()
                t = [l.split("(@@T", 1)[1] for l in lines if "(@@T" in l]
                n = [l.split("@@N", 1)[1] for l in lines if "@@N" in l]
                row["reduce_cpu_ms"] = int(t[0].strip().rstrip(")")) if t else None
                row["atoms"] = int(n[0].strip().rstrip("$")) if n else None
                answer = proc.stdout.split("@@R", 1)[1] if "@@R" in proc.stdout else ""
                if not (t and n and answer):
                    row["status"] = "error"
                elif re.search(r"\b(ex|all)\s*\(", answer):
                    row["status"] = "quantified"
                else:
                    row["status"] = "ok"
            rows.append(row)
            print(json.dumps(row), flush=True)
    (OUT / "results.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))


if __name__ == "__main__":
    main()
