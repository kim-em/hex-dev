# Algebraic five-stage tower: isolation and clean/eager normalization

**Measured.** Deep tower isolation with the production complete-root operation
`Roots.roots?`, and an adjacent clean-versus-eager storage ablation on the same
tower. Driver: `bench/HexRealClosure/TowerMeasurements.lean`
(`hexrealclosure_tower`); runner: `scripts/bench/real_closure_tower.py`;
independent oracle: `scripts/oracle/real_closure_tower.py` (Z3 RCF 4.15.4).

**Inputs.** One positive infinitesimal `ε`, then the least real root of each
stage polynomial (ascending coefficients as in the driver):

| Stage | Polynomial | Over |
| --- | --- | --- |
| `r₀` | `(X² − 2)((X − ε)² − 2)` | `ℚ(ε)` |
| `r₁` | `(2ε⁴ − 8ε² + 8)X² + (16 − 20ε² + 8ε⁴ − ε⁶)r₀ − 8ε⁵ + 32ε³ − 32ε` | `ℚ(ε)(r₀)` |
| `r₂` | `X⁴ + 3X³ + r₁X² − 1` | `… (r₁)` |
| `r₃` | `X⁵ + r₁X³ + 3r₂X² − 3` | `… (r₂)` |
| `r₄` | `8X⁵ + r₃X⁴ + 2X² + X − 7` | `… (r₃)` |

These are the five executed stage polynomials of the archived `tower8.py`
([source inventory](../real-closure-cade24-inputs/README.md)); the driver
selects the least real root at every stage. The archived script takes Z3's
root index zero, which at `r₀` is `ε − √2`, not the least root `−√2`: Z3's
`MkRoots` does not list these infinitesimally close roots in increasing order
([oracle-recheck.stdout](oracle-recheck.stdout) sorts them exactly). The archived script's `π` in `r₃` and `e` in `r₄` are
replaced by 3 and 2: registering both `π` and `e` would need `e`
transcendental over `ℚ(π)`, which is open. This is therefore a different
workload, not an execution of `tower8`.

The arms differ only in the coefficient cleanliness predicate passed to
`Algebraic.Context.adjoin`. Eager passes the production predicate, which lets
a level reduce stored values when the defining factor of the selected root is
monic with clean coefficients; clean passes `fun _ => false`, so no level
reduces. The recorded `definitionReduces` flags in the eager arm are `true` at
`r₀` and `false` at `r₁` (the only levels reached). Polynomials, isolation policy,
sign queries and selected indices are identical.

**Command.**

```sh
HEX_BENCH_HOST=leased-build-host python3 scripts/bench/real_closure_tower.py \
  --output /absolute/external/dir --oracle-python "$(which python3)" --cap 1800
```

run on two leased CPUs. The runner requires a clean checkout, builds and
snapshots the executable and records every command, exit code, elapsed time and
load in [manifest.json](capture/manifest.json). Schedule, fixed before collection: four
functional runs (both arms, prefixes `r₀` and `r₀..r₁`) checked by the Z3
oracle; one lean-bench `compare` per prefix; six trial-major trials, each
visiting prefix 1 then 2 with adjacent clean/eager children (AB in even trials,
BA in odd) and a 0.5 s inner target; then both full-tower arms concurrently,
one CPU each, capped at 1800 s. Each timed call builds the prefix, including
the adjoined contexts' query preparation and the root-equation and sign checks,
and returns a hash of root counts, multiplicities, Thom signs and isolating
endpoints at every stage.

Source `6d9d3ceb508e9d933ee9efcacbddcecfed1c2608`, Lean 4.37.0-rc2,
executable SHA-256
`6bc02b6b2ed4ffcbf2bb90babd1e6f434fb68397dcf65dedf12a61d05a16f0b7`
(binary omitted from git), CPUs 96 and 181.

**Result.**

Semantic agreement: both `compare` runs report that all functions agree on
output, and the six-trial children all return the arm-independent hash. The
oracle in the capture ([capture/oracle-prefix.stdout](capture/oracle-prefix.stdout))
checked root counts and least-root signs only. After the capture the oracle was
strengthened to also check that the emitted isolating interval and Thom signs
select exactly the least of Z3's exactly sorted roots. The record omits the
descriptor's defining polynomial. The oracle checks every sign against the
monic stage polynomial, which for a proper factor could only reject correct
output. Signs that do not include the stage degree do not determine the
defining polynomial, so they are accepted only when the interval alone
brackets one root. It validates the
descriptor record and observation: typed integer fields, the stage degree,
distinct derivative indices in range
with one sign each, well-formed ordered endpoints with correct cached signs,
and a root count and multiplicities matching the observation. It also requires
each file to end in a single well-formed footer and its stages to be exactly `r₀`, `r₁`, … in order, as many as the runner
requested (passed independently with `--stages`). Rerun on the retained
functional outputs it passes for every stage of both arms
([oracle-recheck.stdout](oracle-recheck.stdout); command:
`python3 scripts/oracle/real_closure_tower.py capture/functional-{clean,eager}-{1,2}.stdout --stages 1 --stages 2 --stages 1 --stages 2`),
and it rejects mutated copies (Thom signs removed, rows repeated or truncated,
swapped, mistagged, non-constant or unreduced endpoints, flipped cached
signs, signs for a quadratic factor, impossible signs, a wrong
degree, missing, repeated or boolean fields).
The fixed registrations' `expectedHash` values were pinned after capture to the
hashes in the retained exports. After capture the runner was also changed to
kill children on interruption or SIGTERM (and have every child die with the
runner), to require uncensored full-tower arms to succeed
with five agreeing stages, and to give each full-tower arm its own cap measured
from its own start, and to reject a `compare` export with any failed or partial
repeat. A `SIGKILL` of the runner itself still leaves any lean-bench `_child`
worker of an active `compare` running; kill the runner's process groups in
that case. Neither change affects
measured code paths, and neither failure path occurred in this capture.
The fingerprint covers root counts and multiplicities of every root but the
interval and Thom signs of the selected root only; nonselected roots are not
otherwise checked.

Per-call milliseconds, six trials each (median is the mean of the middle two).
Each call builds the prefix, including the equation and sign checks in the
arm's own arithmetic, so these are end-to-end prefix costs rather than
`Roots.roots?` alone:

| Prefix | Clean median (range) | Eager median (range) | Eager/clean median (range) | Direction |
| --- | --- | --- | --- | --- |
| `r₀` | 354.0 (340.4–381.4) | 354.2 (341.0–369.3) | 1.000 (0.941–1.027) | mixed |
| `r₀..r₁` | 7236.8 (7157.0–7670.4) | 4002.6 (3889.5–4310.8) | 0.555 (0.529–0.562) | eager lower in all six |

Full tower: both arms were killed at the 1800 s cap
([full-clean.stderr](capture/full-clean.stderr),
[full-eager.stderr](capture/full-eager.stderr)). Each completed `r₀`
(0.059 s) and printed the `r₁` stage marker (clean 6.86 s, eager 3.56 s; a stage time
covers the complete-root call, descriptor selection and encoding, and
`Context.adjoin`); no later marker appeared. The work after that marker includes the `r₁` checks,
construction of the `r₂` input and the `r₂` stage, so the capture does not
show how much of the remaining time was spent in `r₂` isolation itself. These
are censored observations; no stage after `r₁` has a Hex timing or outcome.

Z3 RCF builds all five stages in about 7 ms on the same host (context only,
[oracle-prefix.stdout](capture/oracle-prefix.stdout)).

**Disposition.**

- `r₀` prefix: no direction. Isolation at `r₀` runs over `ℚ(ε)` with
  identical input in both arms; only the post-isolation checks use the arms'
  different `r₀` arithmetic.
- `r₀..r₁` prefix: with eager reduction modulo the monic quartic `r₀` the
  end-to-end prefix cost is about 0.56 of the clean arm's.
  This is a finite descriptive observation on one tower, not a production
  normalization decision.
- Deep tower: **open finding.** Neither arm completed within 1800 s; the last
  marker is the `r₁` stage, with printed stage durations of 3.6–6.9 s. Z3
  builds all five stages in milliseconds. At the final snapshot of an
  1800 s instrumented eager run, 142 completed `r₀` BKR calls during the `r₂`
  Yun decomposition totaled 1504.5 s. In the sampled probe windows, the `q` and `q²` moments dominated
  re-timed certificate construction ([attribution](attribution/README.md)).
  The higher mean BKR time per call and the cost to finish `r₂` remain
  unexplained. Completed clean and eager timings and semantic agreement cover
  `r₀` and `r₁` only, and stages `r₂`, `r₃` and `r₄` remain open. The Phase-4
  deep-tower requirement remains open.
