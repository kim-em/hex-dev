#!/usr/bin/env python3
"""Compare `virtual_subst` with its `cad` hand-off against `cad` alone.

Each pair rebuilds two fresh modules with the same import header and three
copies of one closed sentence, proved by `cad` (the reference) and by
`virtual_subst` (the candidate), which eliminates what it can by quadratic
virtual substitution and hands the residual to `cad`. In `TwoStage` and
`Shifted` virtual substitution removes the inner quadratic binder, so `cad`
decomposes two coordinates instead of three; in `CubeRoots` it removes nothing,
so the pair measures the cost of the extra elimination. The sentences have no
hypotheses, so both tactics receive the same problem. This is a build-only
proof probe, measured on demand and not part of CI.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.bench.fresh_module_sweep import (  # noqa: E402
    ProbeModule, ProbePair, SweepSpec, run_retained_cli,
)

PREFIX = "HexVirtualSubstTheory.ProofProbe.Routes"
NAMESPACE = "Hex.VirtualSubst.ProofProbe.Routes"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
CASES = {
    "TwoStage": "∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ ∃ y : ℝ, y ^ 2 = x ^ 2 + 1",
    "Shifted": "∀ a : ℝ, ∃ x : ℝ, x ^ 3 = a ∧ ∀ y : ℝ, y ^ 2 + 2 * x * y + x ^ 2 + 1 > 0",
    "CubeRoots": "∀ y : ℝ, ∃ x : ℝ, x ^ 3 = y",
}


def module(name: str) -> ProbeModule:
    return ProbeModule(f"{PREFIX}.{name}", AXIOMS, f"{NAMESPACE}.{name}")


SPEC = SweepSpec(
    description=__doc__ or "virtual_subst cad hand-off comparison",
    pairs=tuple(
        ProbePair(f"{case}-cad-vs", module(f"{case}Alone"), module(f"{case}Cad"),
                  {"goal": goal, "copies": 3, "reference": "cad",
                   "candidate": "virtual_subst + cad"})
        for case, goal in CASES.items()),
    probe_target="HexVirtualSubstRouteProbes",
    schema="hex-virtual-subst-cad-v1",
    measurement="adjacent-alternating-fresh-module-build",
    output_stem="hex-virtual-subst-cad",
    extra_sources=(Path("scripts/bench/cpu_lease.py"),),
    required_samples=4,
    retain_compiler_output=True,
)

if __name__ == "__main__":
    raise SystemExit(run_retained_cli(SPEC, Path(__file__)))
