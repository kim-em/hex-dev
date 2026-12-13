#!/usr/bin/env python3
"""Automatic ECPP search inside Lean's elaborator, interpreted versus native.

Arm `N` builds a probe module with `lake build` in this checkout, which loads
the precompiled HexECPP libraries. Arm `I` builds the same module in a copy of
this checkout (`--interpreted`) whose `lean_lib HexECPP` omits
`precompileModules`, so `Hex.ECPP.produce` runs in Lean's interpreter; HexArith
remains precompiled in both arms.
The probe times the `autoBudget` search for each subject inside one command.
Pairs alternate `IN`/`NI` on one leased CPU; every completed run is retained.

Usage: ecpp_auto_native.py OUTPUT --interpreted COPY [--pairs N]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "bench"))
from cpu_lease import cpu_lease  # noqa: E402

# Frozen portfolio corpus random-145-1 (success) and hard-145-3 (candidate exhaustion).
SUBJECTS = {
    "random-145-1": 6818959590235138953067499354411466283463608413970948215375929741995807256756352709919794635906262930798635677866188447684954881021226445221457739,
    "hard-145-3": 1765212334430129790325620565112265543972990279040425548739100913320968632467467604552749931836661226275997034252404533545698662420120261929860063,
}
MODULE = "HexECPPTheory.ExpNative10674"
SOURCE = """import HexECPPTheory.Auto
open Lean Elab Command in
run_cmd liftTermElabM do
  for (name, n) in [{cases}] do
    let start ← IO.monoNanosNow
    let r ← Hex.ECPP.Auto.search n (n.log2 + 1)
    logInfo m!"PROBE {{name}} {{r.result.isOk}} {{(← IO.monoNanosNow) - start}}"
"""


def path(root: Path) -> Path:
    return root / "HexECPPTheory" / "ExpNative10674.lean"


def run(root: Path, arm: str, source: str, tag: str) -> list[dict]:
    # A content change, not a timestamp, makes Lake elaborate instead of replaying.
    path(root).write_text(source + f"-- {tag}\n")
    p = subprocess.run(["lake", "build", f"+{MODULE}"], cwd=root, capture_output=True,
                       text=True, timeout=600)
    out = p.stdout + p.stderr
    return [dict(arm=arm, id=m.group(1), ok=m.group(2) == "true", search_ns=int(m.group(3)))
            for m in re.finditer(r"PROBE (\S+) (true|false) (\d+)", out)]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--interpreted", type=Path, required=True)
    parser.add_argument("--pairs", type=int, default=4)
    args = parser.parse_args()
    if args.output.exists():
        raise SystemExit("refusing to overwrite retained samples")
    cases = ", ".join(f'("{k}", {v})' for k, v in SUBJECTS.items())
    roots = dict(N=ROOT, I=args.interpreted.resolve())
    probe = SOURCE.format(cases=cases)
    for root in roots.values():
        path(root).write_text(probe)
    cpu, lease = cpu_lease()
    os.sched_setaffinity(0, {cpu})
    source = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    samples = []
    try:
        for root in roots.values():
            subprocess.run(["lake", "build", f"+{MODULE}"], cwd=root, capture_output=True, check=True)
        for pair in range(args.pairs):
            order = "IN" if pair % 2 == 0 else "NI"
            for arm in order:
                for s in run(roots[arm], arm, probe, f"{pair}{arm}"):
                    samples.append(dict(s, pair=pair, order=order, load=list(os.getloadavg())))
            args.output.write_text(json.dumps(dict(protocol="ecpp-auto-native/v1", source=source,
                host="dev-desktop", cpu=cpu, samples=samples), indent=1))
    finally:
        for root in roots.values():
            path(root).unlink(missing_ok=True)
        lease.close()


if __name__ == "__main__":
    main()
