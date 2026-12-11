#!/usr/bin/env python3
"""Compare the `virtual_subst` proof routes on identical goals.

Each pair rebuilds two fresh modules with the same import header and three
copies of one goal, proved by reflection (the reference) and by the
certificate or refutation route (the candidate). Reflection takes the nested
route when it succeeds; the certificate and refutation routes always replay the
prenex form, so the pair compares the routes the tactic actually runs, not one
fixed elimination. This is a build-only proof probe, measured on demand and not
part of CI.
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
    "AmGm": ("∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y", ("Certificate", "Refute")),
    "Discriminant": ("∀ b : ℝ, b ^ 2 < 4 → ∀ x : ℝ, x ^ 2 + b * x + 1 > 0",
                     ("Certificate", "Refute")),
    "HalfBound": ("∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε", ("Certificate",)),
    "Lower3": ("∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 2 * y ∧ x > 3 * y", ("Certificate",)),
    "Lower4": ("∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 2 * y ∧ x > 3 * y ∧ x > 4 * y",
               ("Certificate",)),
}


def module(name: str) -> ProbeModule:
    return ProbeModule(f"{PREFIX}.{name}", AXIOMS, f"{NAMESPACE}.{name}")


SPEC = SweepSpec(
    description=__doc__ or "virtual_subst route comparison",
    pairs=tuple(
        ProbePair(f"{case}-reflect-{mode.lower()}", module(f"{case}Reflect"),
                  module(f"{case}{mode}"),
                  {"goal": goal, "copies": 3, "reference": "reflect",
                   "candidate": mode.lower()})
        for case, (goal, modes) in CASES.items() for mode in modes) + (
        # SPEC example 2 with `↔` (each side eliminated once) against the same
        # goal written as two implications, which reifies to the expansion the
        # biconditional had before it became a scoped constructor.
        ProbePair("QuadRoot-expanded-iff", module("QuadRootExpanded"), module("QuadRootIff"),
                  {"goal": "SPEC example 2", "copies": 3, "reference": "expanded",
                   "candidate": "iff"}),),
    probe_target="HexVirtualSubstRouteProbes",
    schema="hex-virtual-subst-routes-v1",
    measurement="adjacent-alternating-fresh-module-build",
    output_stem="hex-virtual-subst-routes",
    extra_sources=(Path("scripts/bench/cpu_lease.py"),),
    required_samples=4,
)


def check_imports() -> None:
    headers = set()
    for path in sorted((ROOT / "bench/HexVirtualSubstTheory/ProofProbe/Routes").glob("*.lean")):
        header, separator, _body = path.read_bytes().partition(b"namespace ")
        if not separator:
            raise ValueError(f"{path.name}: missing namespace")
        headers.add(header)
    if len(headers) != 1:
        raise ValueError("route probes have different import headers")


if __name__ == "__main__":
    check_imports()
    raise SystemExit(run_retained_cli(SPEC, Path(__file__)))
