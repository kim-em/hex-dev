# HexCoveringsTheory Phase 3 review

Review of HexCoveringsTheory against the exit criteria and reviewer checklist of
[PLAN/Phase3.md](../../PLAN/Phase3.md), the module contract of
[SPEC/testing.md](../../SPEC/testing.md), and the theorem surface of
[HexCoveringsTheory/SPEC/hex-coverings-theory.md](../../HexCoveringsTheory/SPEC/hex-coverings-theory.md).
The library owns the `nra` tactic, so it takes the ordinary criteria rather than
the theory-library exemption of PLAN/Phase3.md. Every dependency in `libraries.yml`
has `done_through ≥ 3`: HexCoverings 3, HexRealFormulaTheory 5, HexMvPolyTheory 7,
HexRealRootsTheory 7, HexResultantTheory 7.

## Exit criteria

| Criterion | Evidence |
| --- | --- |
| 1. `conformance/HexCoveringsTheory/Conformance.lean` meets the module contract | The docstring (`conformance/HexCoveringsTheory/Conformance.lean:12-138`) declares the oracle (none), the mode (always), each covered operation with its typical, edge and adversarial cases, the covered properties and edge cases, what has no concrete test, and the sizes. Every listed property and edge case has a check, and the module contains none of the banned anti-patterns. |
| 2. Listed in the `HexConformance` globs | `lakefile.lean:2097`: `HexCoveringsTheory.Conformance` is a `HexConformance` glob, and `HexConformance` is a `-- ci: conformance` target built in CI through `HEX_CONFORMANCE_TARGETS` (`.github/workflows/ci.yml:821`). The library's tactic examples, formerly `HexCoveringsTheory/TacticTests.lean` in the library source and its umbrella, are now in this module. |
| 3. Conformance/oracle tail green | The module is `core` only and wires no oracle: each soundness case is a certificate the kernel accepts, and each tactic case is a proof the kernel accepts or a message the SPEC prescribes. The compiled search and export that produce the certificates are cross-checked against Z3, cvc5 and python-flint by the HexCoverings tuples of `scripts/ci/run_oracles.sh:85-88`. The merge evidence is the merge queue's `ci_local.sh` run on the rebased merge cut; the first CI run on `main` after the merge is the check on `main`, and the bump is reverted if it fails. |
| 4. `done_through` bumped in the same PR | This PR raises `libraries.yml` `HexCoveringsTheory.done_through` from 2 to 3. |

## Reviewer checklist

- **Docstring fields:** present (criterion 1).
- **Every public operation in the SPEC has a check.** The five checker soundness
  theorems of the SPEC, the `_qf` and `_not` corollaries, `Chain.check_sound`, the
  lifting instances `lifting_collins` and `lifting_mcCallum` (through the
  operator-generic `Covering.checkRefutationWith_sound`), `bx` with `ofFn_bx`,
  and `nra` with its entry point, export guards, counterexample printing and
  input and projection guards.
- **Typical, edge and adversarial cases:** named per operation in the docstring.
  Degenerate inputs are labelled edge: double roots (`x² < 0`, `x² ≥ 0`), constant
  formulas (`0 = 0`, `constant-false`), `random3-7`, which its constant conjunct
  `-1 = 0` refutes, `random2-0`, refuted at the double root of `2 y²`, and the circle
  `x² + y² ≠ 1 ∨ x < 2`, whose fibres over `x = ±1` have a double root. The typical
  McCallum case is `parabola` (`y > x² ∧ y < x ∧ x > 2`), a well-oriented input with
  simple roots in its projection and fibres.
- **The typical McCallum case `parabola` is well oriented.** The input is
  `y > x² ∧ y < x ∧ x > 2` over `(x, y)`, with `y` lifted. It has no point: `x² < y < x`
  forces `0 < x < 1`.
  - `childOK` (`HexCoverings/Covering.lean:488`) requires, under McCallum's operator, that
    every member of a child's family have a nonzero specialization at the child's point.
    At the `y` level the family is `y - x²` and `y - x`, both monic in `y`, so neither
    specializes to `0` at any `x`. At the `x` level the family is the base factor `x - 2`
    and the projection factors `x` and `x - 1` of `Res_y(y - x², y - x) = x² - x`, with
    leading coefficients `1`; each is a nonzero polynomial over the point of `ℝ⁰`.
  - The roots are simple: `0`, `1` and `2` are roots of distinct linear factors, and each
    fibre polynomial is linear in `y`. Over `x = 0` and `x = 1` the two fibre roots
    coincide; that is a common root of two polynomials, delineated by the resultant
    factors `x` and `x - 1`, not a multiple root.
  - `parabola_none` applies `Covering.checkRefutationMc_sound`, so it typechecks only if
    `refutationAuto` exported a McCallum certificate and the McCallum checker, with
    `requiredMcProjection` and `childOK`, accepted it.
- **The adversarial block `close`** (`x² = 2 ∧ x > 0 ∧ 5x < 7`,
  `conformance/HexCoveringsTheory/Conformance.lean:352-375`) costs 5 `run_cmd`s, about
  32 s of the module's 190 s: interpretation of 5.0, 5.7, 5.9, 5.5 and 5.0 s, and
  about 0.9 s of type checking each, measured with the profiler on a scratch copy.
  It stays because it is the only case where a rational bound sits next to an
  irrational root, the comparison each refutation format must certify.
- **Input sizes:** stated in the docstring. Kernel replay cost grows with the
  projected degrees, so soundness cases stay at one to three variables and
  degree at most four; the tactic cases reach a quintic model, a degree-12
  projection factor, inputs of degree `10^10` and `2·10^6`, and the heartbeat
  limit.
- **Form of the property checks.** The checklist asks for a `#guard` per property.
  Three properties are checked in other forms on purpose:
  - Certificate soundness is a theorem application: each soundness theorem is
    applied to a certificate that `decide +kernel` accepted, and the resulting
    statement about `ℝ` is the check. No `Bool` exists to `#guard`.
  - The axiom dependencies are `#guard_msgs` on `#print axioms`, the only way to
    observe them.
  - Tactic verdicts and guard reports are `#guard_msgs` on the error the tactic
    raises; a proved goal is its theorem.

  Executable values (`chainRes`, `denseSize`, `denseDecline?`,
  `Tactic.rational`) use `#guard`.
- **No dead expected fields, literal copies or `f(x) = literal` from running `f`.**
  Soundness cases have no expected value beyond the theorem statement. The two
  chain resultants are derived by hand (`conformance/HexCoveringsTheory/Conformance.lean:466-470`). Tactic
  messages are the verdicts and guard reports the SPEC prescribes for each goal.
  The counterexample `x = -1, y = -2` is checked to falsify its goal, `x = 2` is
  the only counterexample under both hypotheses (dropping either leaves others), and `1.259921` is `2^{1/3}` to six
  places. Dense-coefficient counts follow from the exponents.
- **One source per input.** Goals that several cases share (`amGmGoal`,
  `circleBoundGoal`, `sqrtTwoGoal`, `hugeGoal`), the chain pairs, the atoms of the
  `_not` statements and the polynomials of the resultant heartbeat checks are each
  defined once. Goals that appeared in both this module and the former
  `TacticTests.lean` appear once.
- **No CI matrix:** the module is one glob of the existing `HexConformance` target.

## Known deviation: not a `module` file

`Conformance.lean` is an ordinary Lean file. Its helper definitions are private,
and it declares public theorems, including those that its `run_cmd` generators
emit. It imports `HexCoverings.Literal`, `HexCoverings.KernelModels` and
`HexCoverings.KernelRefutations`, which are not `module` files, and a `module`
cannot import them. The two kernel modules are generated by
`conformance/HexCoverings/EmitFixtures.lean`, and `scripts/ci/run_oracles.sh`
regenerates them and fails on any difference. The conversion therefore needs:
- the emitter to write `module` headers;
- `HexCoverings.Literal` converted, with its elaboration-time printers marked
  `meta`;
- both kernel modules regenerated, and the HexCoverings oracle tail rerun.

The module holds no `#guard` over real-closure towers; its large terms are
certificates checked by `decide +kernel`.

## Not covered by a concrete test

- `McSpec`, `McGood` and `PathGood` are the invariants of the lifting instances,
  exercised only indirectly, through the proofs of `lifting_mcCallum` and
  `lifting_collins`; `McSpec` also appears in the statements of public lemmas.
- The per-level results that the CAD proof reuses (`projection_signInvariant`,
  `PathGood.snoc`, `child_valid`, `child_good`, `child_nonempty`,
  `exists_assigned`), `mcProjection_certs`, and the facts `chain_bound`,
  `bound_eq`, `bound_eq_root` and `chainBound_eq` are audited only by their
  `#print axioms` guards. Those facts concern valid root and chain indices. The
  zero fallbacks of the noncomputable `bound` and `chainBound` are untested.
- `checkCell_sound` and `export_sound`, deferred in the SPEC (#11383); neither has
  a declaration.
