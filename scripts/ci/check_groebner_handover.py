#!/usr/bin/env python3
"""Check the `.auto` handover decision on Katsura inputs larger than the corpus.

The `divisible` handover test was chosen on the corpus, where Katsura's
divisible share in its first large round grows with the input (22% on kat14,
24% on kat15) towards the test's 30% threshold. msolve's signature F4 hands
over on its work test on kat16 and kat17 at both primes, so Hex must hand
over there for the same reason and never by `divisible`, nor by the fixed
labelled round cap (`rounds`, at `Signature.F4.roundCap`), which lies far above
these runs. Every reported reason must be one the driver emits.

No timing threshold or scientific performance claim belongs in this check.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.groebner_json import loads

UNBOUNDED = str(2 ** 50)
# Rounds past msolve's handover, so the check never computes the whole basis.
ROUNDS = 9
# msolve 037477e3 (`-g 2 -t 1`): "signature-based F4 hands over to F4 (work)".
CASES = [(n, p, "work") for n in [16, 17] for p in [32003, 2147483647]]
# `Handover` reasons as `bench/HexGroebner/Driver/Input.lean` writes them.
REASONS = {"context", "dense", "work", "early", "gap", "outgrown", "divisible", "pairs",
           "binomial", "coprime", "rounds"}


def katsura(variables: int, p: int) -> dict:
    """Katsura in the corpus convention: x0..x{N-1}, grevlex, coefficients mod p."""
    n = variables - 1
    systems = []
    for m in range(n):
        terms: dict[tuple[int, ...], int] = {}
        for l in range(-n, n + 1):
            a, b = abs(l), abs(m - l)
            if b > n:
                continue
            e = [0] * variables
            e[a] += 1
            e[b] += 1
            terms[tuple(e)] = terms.get(tuple(e), 0) + 1
        e = [0] * variables
        e[m] += 1
        terms[tuple(e)] = terms.get(tuple(e), 0) - 1
        systems.append(terms)
    linear = {tuple(int(i == j) for j in range(variables)): 1 if i == 0 else 2 for i in range(variables)}
    linear[(0,) * variables] = -1
    systems.append(linear)
    order = lambda item: (-sum(item[0]), tuple(reversed(item[0])))
    generators = [[[list(e), c % p] for e, c in sorted(t.items(), key=order) if c % p] for t in systems]
    return {"p": p, "variables": variables, "order": "grevlex", "generators": generators}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/hexgroebner_compute")
    args = parser.parse_args()
    limits = [option for name in ["work", "packed-bytes", "monomials", "pairs", "matrix-entries",
                                  "matrix-rows", "basis"] for option in [f"--{name}", UNBOUNDED]]
    with tempfile.TemporaryDirectory(prefix="groebner-handover-") as directory:
        for variables, p, expected in CASES:
            path = Path(directory) / "input.json"
            path.write_text(json.dumps(katsura(variables, p)) + "\n")
            result = subprocess.run([str(args.binary), "--route", "auto", "--rounds", str(ROUNDS),
                                     *limits, str(path)], capture_output=True, text=True, timeout=300)
            assert result.returncode in [0, 3], (variables, p, result.returncode, result.stderr)
            signature = loads(result.stdout)["statistics"]["signature"]
            case = f"kat{variables} mod {p}"
            assert signature["handover"] in REASONS, (case, signature["handover"])
            assert signature["handover"] == expected, (case, signature["handover"], signature["handoverRound"])
            print(f"{case}: handover {signature['handover']} at round {signature['handoverRound']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
