# HexRealClosure Phase 3 review

Review of HexRealClosure against the exit criteria and reviewer checklist of
[PLAN/Phase3.md](../../PLAN/Phase3.md), the module contract and oracle
discipline of [SPEC/testing.md](../../SPEC/testing.md), and the "Conformance and
Phase-4 evidence" section of
[HexRealClosure/SPEC/hex-real-closure.md](../../HexRealClosure/SPEC/hex-real-closure.md).
Every dependency in `libraries.yml` (HexSignDet, HexSturm, HexPoly,
HexRealAlgebraic, HexOrderedFn) has `done_through ≥ 3`.

## Exit criteria

| Criterion | Evidence |
| --- | --- |
| 1. `conformance/HexRealClosure/Conformance.lean` meets the module contract | The docstring declares the oracle (none; expected values are hand-derived, and the `real_closure_*` scripts check the other emitters), the mode (`always`), the covered operations, properties and edge cases, the sibling modules that cover the remaining operations, and a "Not covered here" list. Every operation has at least three cases, every listed property and edge case has a check, and the module has none of the banned anti-patterns (#12139). |
| 2. Listed in the `HexConformance` globs | `HexRealClosure.Conformance` is a `HexConformance` glob in `lakefile.lean`. Every other module of `conformance/HexRealClosure/` is a `HexConformance` glob, the root of an emitter executable or of the native probe `hexrealclosure_codec_bytes` (`CodecBytesDriver`), or a glob of the support library `HexRealClosureConformanceSupport` (`NestedReplay`). |
| 3. Conformance/oracle tail green; `always`/`required` oracles wired | `scripts/ci/run_oracles.sh` has 22 `HexRealClosure` tuples, and also runs `hexrealclosure_trivial_tests` and the `hexrealclosure_codec_bytes` stack probe. The "Conformance oracles + BZ gates" step of `.github/workflows/ci.yml` sets `HEX_REQUIRE_ORACLES=1`, and its pip step pins python-flint 0.9.0, z3-solver 4.15.4.0 and sympy 1.14.0, so a missing comparator fails. CI runs on this repository's pull requests are cancelled under the merge queue's local-evidence process, so the evidence is a local run of `scripts/ci/run_oracles.sh` filtered to HexRealClosure, at commit 3f46932060 of the pull request that adds this file (later commits change
docstrings only), in which every tuple passes; it is linked from that pull request. |
| 4. `done_through` bumped in the same PR | `libraries.yml`: `HexRealClosure.done_through: 3`. |

## Reviewer checklist

- **Docstring fields:** present (criterion 1).
- **Every public operation in the SPEC has a check.** The operations of the
  "Public operations and validity" table are checked in `Conformance.lean`,
  or in the sibling modules its docstring names: `Sample.sector`
  (`LocalSampleTests.lean`), `Algebraic.Element.compare` (`AlgebraicTests.lean`,
  and `nonmonicRow` in `Conformance.lean`), the live request API
  (`LiveRequestTests.lean`), `Tower.Split.build?` and `Split.inclusion`
  (`TowerRefinementTests.lean`), and `RealContext.constant`
  (`conformance/HexRealClosureTheory/ConstantConformance.lean`, which needs the
  theory library's progress proofs). The companion `RealContext.register` is
  checked in `HexRealClosureTheory/BaseTests.lean`. `certify` and `Replay.check`
  have no declaration; they are carried in
  [reports/deferrals/HexRealClosure.md](../../reports/deferrals/HexRealClosure.md)
  and recorded as not covered.
- **Input sizes:** the `core` profile. Root isolation and Yun reach polynomial
  degree 10, inside the `8-12` degree range of SPEC/testing.md § "Profile
  sizes"; towers reach two algebraic and three infinitesimal levels.
- **Properties and edge cases:** each docstring bullet has a check.
- **No dead expected fields, literal copies or `f(x) = literal` from running `f`:**
  expected values are hand-derived from the root equations, the factorizations
  and the order of `ε, δ, η`.
- **Build:** in place of the full `lake build HexRealClosure HexConformance`, which
  builds every library's conformance, `lake build HexRealClosure` together with every
  HexRealClosure module named in `lakefile.lean` (the HexRealClosure part of the
  `HexConformance` globs, the support library and the emitter and bench roots that
  `scripts/ci/run_oracles.sh` uses, 75 modules) is green, as is `HexRCF.LintTests`.
  The raw log is `~/rcf-scratch/merge-logs/w22i-p3token-e45c1fed42-rcmodules.log`.
- **No CI matrix:** the oracle tuples extend the single job.
- **Oracle discipline.** Each tuple's oracle recomputes its expected values from
  the fixture input with Z3 RCF, python-flint, SymPy, the in-repository `QQBar`
  or exact fractions, under one contract per operation. The bytes oracle
  decodes every algebraic and infinitesimal payload. Mathematical certificate
  replay is performed by native Lean, in the readers and in direct checks of the
  emitters; the oracles whose outputs rely on it, and their emitters, say so and
  cite #10378.

## SPEC required fixtures

| Fixture | Where |
| --- | --- |
| Zero, nonzero constants, `X^m`, repeated factors with multiplicity gaps, Yun iterations that emit nothing, an input built by cancellation | `Conformance.lean` (roots and Yun sections, multiplicity gaps `1, 2, 4`); pure powers in `TrivialTests.lean` (`zero multiplicity`) |
| Semantic trailing zeros and cancellation across polynomial representatives | `BasePolynomialTests.lean` |
| Paper example `(εX² - 1)(εX³ - 1)` | `ExplorationTests.lean`; `BasicConformance.lean` with `real_closure_basic.py` |
| Infinite roots, inseparable dyadic pairs, failed bound attempts, roots at split points, a policy omitting bisection with complete fallback | `IsolationTests.lean` (whole line, a root beyond every dyadic candidate); `IsolationConformance.lean` (`inseparable by rational bisection`); `BisectionTests.lean` (a root at the midpoint); `RootPolicyTests.lean`; the `hexrealclosure_policy_conformance` tuple, whose `real_closure_policies.py` checks the policies without bisection |
| Reducible `(X - 1)(X + 1)`; the persistent split of `(X² - 2)(X² - 3)` and its agreement with the recomputed inverse | `Conformance.lean` (`unitRow`); `TowerRefinementTests.lean` |
| Nonmonic clean `2X² - 1`, representatives above the degree, negative leading coefficients, clean and eager arithmetic | `Conformance.lean` (`nonmonicRow`, `policyTable`); `AlgebraicTests.lean`; the `normalization_bench` and `nested_normalization` tuples |
| Two and three infinitesimal levels, enlargement after algebraics, sections and sectors, non-adjacent boundary rejection | `Conformance.lean`; `LocalSampleTests.lean`; the `sample_conformance` tuple |
| Finite-sign realization at real points | `HexRealClosureTheory/LocalSample.lean` (`Tower.Sample.Family.cell_signs`, `Tower.Sample.Region.sample_correct`) |
| Malformed serialization and reader limits | `BytesConformance.lean` |
| Malformed DAGs | `conformance/HexSignDet/CrossCheck.lean` (missing roots and cyclic references) |
| False Bézout certificates (the product-is-one equation of an inverse) and false Yun certificates | `InversePackingTests.lean` (a false inverse equation is rejected); `Tests.lean` (`yunReplay`: an incorrect multiplicity and an out-of-order factor list) |
| A sign table omitting a realized condition | `conformance/HexSignDet/Conformance.lean` (`internalForgery`) |
| `Repr`, changed registration, partial descriptors, different polynomials naming the same root | `ReprConformance.lean` with `real_closure_repr.py`; `ConstantConformance.lean`; `RootOrderTests.lean`; `conformance/HexSignDet/Conformance.lean` (comparison across heads) |
| Rational trivial-route agreement, including `all` and multiplicities | `TrivialTests.lean` |
| `basic.py`, degree-15 MetiTarski and `nlsat.py`, Rioboo, Strzeboński | the `basic_conformance`, `phase4` (`real_closure_metitarski_scaling.py`, both `nlsat.py` stages), `rioboo_conformance` and `strz_conformance` tuples; the two `π`-dependent `basic.py` cases are emitted as unsupported by `BasicConformance.lean` |

Recorded as not covered in `Conformance.lean`, with reasons:
`Realization.check` and `Sample.specialize` (no declaration; deferrals),
expression divisor guards (HexOrderedFn's API), forged constant evidence (no
runtime path), and `tower8` (`π` and `e`).
