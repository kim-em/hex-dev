# virtual_subst: the `cad` hand-off

When the prenex eliminator stops on a degree refusal with two or more binders
left, `virtual_subst` now hands the residual to `cad`: the kernel reduces
`CAD.check`, which repeats the elimination and checks a CAD certificate that
the residual is true. The question this measures is whether handing over the
residual is worth it compared with running `cad` on the whole sentence.

## Measurement

`python3 scripts/bench/virtual_subst_cad.py` ran on 2026-12-13 with 4 samples
per arm. This is the shared fresh-module harness: each run is pinned to one
leased CPU, the two arms of a pair run adjacently, and the AB/BA order
alternates. The host was shared; the run was release-quality, with no validity
exceptions, and every completed sample is retained.

Each module proves three copies of one closed sentence with no hypotheses, by
`cad` alone (reference) or by `virtual_subst` (candidate). Kernel time is the
profiler's `type checking` total per module.

| goal | wall, `cad` | wall, `virtual_subst` | Δ per goal | kernel per goal, `cad` → `virtual_subst` |
|---|---|---|---|---|
| `TwoStage`: `∀ a, ∃ x, x³ = a ∧ ∃ y, y² = x² + 1` | 28.55 s | 25.85 s | −0.90 s | 2.56 → 1.73 s |
| `Shifted`: `∀ a, ∃ x, x³ = a ∧ ∀ y, y² + 2xy + x² + 1 > 0` | 28.20 s | 23.17 s | −1.68 s | 2.56 → 0.98 s |
| `CubeRoots`: `∀ y, ∃ x, x³ = y` | 22.57 s | 23.05 s | +0.03 s (median) | 0.86 → 0.88 s |

Wall times are module means. The per-sample module deltas were −3.40, −2.69,
−2.44 and −2.26 s (`TwoStage`); −5.03, −5.02, −5.29 and −4.80 s (`Shifted`);
and −0.01, +1.67, +0.07 and +0.18 s (`CubeRoots`, where the median per-goal
difference is +0.03 s and one sample was slow).

In `TwoStage` and `Shifted` virtual substitution removes the inner quadratic
binder, so `cad` decomposes two coordinates instead of three. In `CubeRoots` it
removes nothing, and the extra elimination costs nothing measurable.

The run was taken on the first version of the change. Two later review fixes
are not in it: the tactic's compiled pre-check now calls `checkQE` on the
residual directly instead of repeating the elimination, and a scan of atom
degrees was added. Neither touches the kernel term.
