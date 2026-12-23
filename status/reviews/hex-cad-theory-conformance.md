# HexCADTheory Phase 3 review

This review checks HexCADTheory against three documents:

- the exit criteria and reviewer checklist of [PLAN/Phase3.md](../../PLAN/Phase3.md);
- the module contract of [SPEC/testing.md](../../SPEC/testing.md);
- the theorem surface of
  [HexCADTheory/SPEC/hex-cad-theory.md](../../HexCADTheory/SPEC/hex-cad-theory.md).

The library owns the `cad` tactic, so it takes the ordinary criteria, not the
theory-library exemption of PLAN/Phase3.md. Every dependency in `libraries.yml`
has `done_through ≥ 3`: HexCAD 3, HexCoveringsTheory 3 and HexRealFormulaTheory 5.

## Exit criteria

| Criterion | Evidence |
| --- | --- |
| 1. `conformance/HexCADTheory/Conformance.lean` meets the module contract | The docstring (`conformance/HexCADTheory/Conformance.lean:11-145`) declares the oracle (none) and the mode (always). It lists each covered operation with its typical, edge and adversarial cases, the covered properties and edge cases, what has no concrete test, and the sizes. Every listed property and edge case has a check, and the module contains none of the banned anti-patterns. |
| 2. Listed in the `HexConformance` globs | `lakefile.lean:2122` lists `HexCADTheory.Conformance` as a `HexConformance` glob. `HexConformance` is a `-- ci: conformance` target, built in CI through `HEX_CONFORMANCE_TARGETS` (`.github/workflows/ci.yml:821`). The library source holds no test code: its only checks are the trust-surface `#print axioms` guards of `Formula.lean` and `Lazard.lean`. |
| 3. Conformance/oracle tail green | The module is `core` only and wires no oracle. Each case is a proof the kernel accepts or a message the SPEC prescribes. The compiled elimination that produces the certificates is cross-checked against Z3 by the HexCAD tuple of `scripts/ci/run_oracles.sh` (`scripts/oracle/cad_z3.py`). The merge evidence is the merge queue's `ci_local.sh` run on the rebased merge cut. The first CI run on `main` after the merge is the check on `main`, and the bump is reverted if it fails. |
| 4. `done_through` bumped in the same PR | This PR raises `libraries.yml` `HexCADTheory.done_through` from 2 to 3. |

## Reviewer checklist

- **Docstring fields:** present (criterion 1).
- **Every public operation in the SPEC has a check.** Each item below is exercised by a
  concrete check:
  - the headline `checkQE_formula`, through `cad_formula`;
  - `checkQE_sound`, through `cad_sound`;
  - `checkQE_sound_prenex`, in every `by cad` proof;
  - `exists_isQF_realize_iff_of_checkQE`, through `cad_qf`;
  - `Prenex.formula`, `QF.formula` and their `realize_formula`, through `cad_formula` and
    `exists_qf_of`;
  - the `cad` tactic under each operator, with its hypotheses, verdicts, fallback and
    guards.

  The remaining SPEC theorems are listed under §Not covered by a concrete test.
- **`cad_sound` and `cad_qf` apply the theorems themselves.** Both share `certified`
  (`Conformance.lean:451`) with `cad_formula`. That helper runs `Cert.proveEIO` on the goal
  under Lazard's operator first, as `cad` does, with its fallback to Collins'. It quotes the
  certificate, has the kernel evaluate `checkQE` (`Tactic.soundness`) and returns the
  kernel-checked `checkQE … = true`. It reports the certificate's operator as information,
  and every case asserts it (`#guard_msgs`): Lazard's for the square roots, the sentence and
  the nullified `x z + y`, and Collins' for the answer outside Lazard's projection factors.
  - `cad_sound` (`Conformance.lean:497`) applies `checkQE_sound` to it. It closes `P ↔ R`
    through `toProp_iff_holds` and `QF.kernel_correct`, the steps that
    `checkQE_sound_prenex` composes, without calling `checkQE_sound_prenex`.
  - `cad_qf` (`Conformance.lean:592`) applies `exists_isQF_realize_iff_of_checkQE` to it.
    It then reads the witness at the goal's source through `exists_qf_of`
    (`Conformance.lean:575`), so the statement it proves is
    `∃ χ, χ.IsQF ∧ ∀ v, P v ↔ χ.Realize (Sum.elim id v)`.
  - A wrong answer gets no certificate under each of the two tactics.
- **Typical, edge and adversarial cases:** named per operation in the docstring.
  - Degenerate inputs are labelled edge: sentences, valuations over `Fin 0`, the
    nullified factor `x z + y` at `x = y = 0`, and the vanishing leading coefficient of
    `a z² + z + 1`.
  - The adversarial cases each exercise a known failure mode:
    - the answer outside Lazard's projection factors, which falls back to Collins';
    - McCallum's refusal of a nullified factor;
    - the export degree limit;
    - wrong answers;
    - unreifiable hypotheses.
- **Input sizes:** stated in the docstring. Kernel replay cost grows with the projected
  degrees.
  - The tactic cases stay at zero to three parameters, at most three bound variables and
    sample fields of degree at most nine.
  - The guard cases reach an input of degree `10¹⁰` and the heartbeat limit.
  - Kahan's ellipse problem is the manual target `HexCADTheoryKahan`.
  - The compiled projection cases reach four bound variables; they run `qeRunEIO` directly,
    since a tactic run reaches a projection only at limits of `10⁷` and more.
  - A cache-on build of the module on the shared development desktop took 56 s.
- **Form of the property checks.** The checklist asks for a `#guard` per property. The
  properties here are elaboration outcomes, so they are checked in other forms on purpose:
  - Each soundness theorem is applied to a certificate that the kernel accepted, and the
    resulting statement about `ℝ` is the check. No `Bool` exists to `#guard`.
  - The axiom dependencies are `#guard_msgs` on `#print axioms`, the only way to observe
    them.
  - Tactic verdicts, traces and guard reports are `#guard_msgs` on the message the tactic
    raises; a proved goal is its theorem.

  Executable values use `#guard`.
- **No dead expected fields, literal copies or `f(x) = literal` from running `f`.** Every
  stated answer is derived by hand from its goal (for example `∀ z, z² + a z + 1 ≥ 0`
  exactly when the discriminant `a² - 4` is at most `0`, that is `a² (4 - a²) ≥ 0`). Each
  message is a verdict, trace or guard report that a SPEC line prescribes; see §Messages.
- **One source per input.** Every source, answer and goal that several cases share is
  defined once (`Conformance.lean:147`):
  - the sources `elimSource`, `rootSource`, `linearSource` and `sqrtTwoSource`;
  - the answers `rootAnswer`, `rootWrongAnswer`, `linearAnswer` and `trueAnswer`;
  - the goals `elimGoal`, `invGoal`, `unfactoredGoal`, `cubicGoal`, `linearGoal`,
    `outsideGoal`, `rootGoal`, `rootWrongGoal`, `sqrtTwoGoal`, `fieldsGoal` and `hugeGoal`.

  `cad` cases unfold them before the tactic runs. `cad_formula`, `cad_sound` and `cad_qf`
  unfold this module's definitions themselves (`expandLocal`), so a `cad_qf` case states its
  source and answer through the same definitions, at the valuation's coordinates. Repeated
  uses differ in operator, entry point or hypotheses. The untraced copies of the unfactored-answer
  case and of the default-operator `elimGoal` case are removed, since their traced cases
  (the fallback trace and `sqrt_lazard`) already check the proofs.
- **Budget checks.** The dense-coefficients limit is checked at the default, under
  `maxHeartbeats 0` (which counts as the default) and at `maxHeartbeats 2000`, where degree
  `2·10⁶` declines with limit `2·10⁶` and requested `2·10⁶ + 1`; one degree less is within
  the limit, and its check matches any deterministic timeout. The separate
  `maxHeartbeats 2000` case checks the exact message `timeout at cad`. Neither check shows
  which stage of the run reached the limit.
- **No CI matrix:** the module is one glob of the existing `HexConformance` target.

## Messages and the SPEC lines that prescribe them

| Message in a `#guard_msgs` block | SPEC source |
| --- | --- |
| `cad: the goal is false`, `… false for some value of the parameters`, `the stated answer disagrees with the elimination` | `HexCAD/SPEC/hex-cad.md:330-333` (a false goal, a goal false at some parameter value, or a wrong answer is reported by name) |
| `cad: could not decide the goal: …`, naming each dropped hypothesis and the reifier's reason | `HexCAD/SPEC/hex-cad.md:320-322` |
| `[cad] the answer's atoms are not products of projection factors; proving the equivalence true` | `HexCAD/SPEC/hex-cad.md:340-344` (`answerUnfactored`) |
| `[cad] fell back from … to …`, with the causes | `HexCAD/SPEC/hex-cad.md:146-149` (`Cert.fallbackCauses`) |
| `[cad] certified under …` | `HexCAD/SPEC/hex-cad.md:449-451`, added in this PR: traced once the compiled checker accepts the certificate, before the kernel replays it |
| `cad: certificate export failed: sample field degree … exportDegree = 64 exceeded: …`, with the fallback operator | `HexCAD/SPEC/hex-cad.md:123-135` and `146-149` |
| `declined: projection coefficients (uninterruptible-evaluation guard) exceeded: …` | `HexCAD/SPEC/hex-cad.md:92-100`; `HexCoverings/SPEC/hex-coverings.md:650-653` |
| `cad: dense coefficients (uninterruptible-evaluation guard) exceeded: …` | `HexCoverings/SPEC/hex-coverings.md:600-610` |
| `(deterministic) timeout at cad, …` | `HexCAD/SPEC/hex-cad.md:101` (the tactic's tick is `Core.checkSystem`; the message is Lean's) |
| `eliminated: … under …` and `declined: …` of `eliminateAt` | the run's answer and operator (`HexCAD/SPEC/hex-cad.md:448-453`, `Statement.operator`) and the projection guard above; the wording is the test helper's |
| `'…' depends on axioms: [propext, Classical.choice, Quot.sound]` | `HexCADTheory/SPEC/hex-cad-theory.md:16-17` (emitted theorems depend only on these); the wording is Lean's `#print axioms` |
| `cad_formula`/`cad_sound`/`cad_qf: certified under …` and `…: no certificate` | the test elaborators of this module |

## The primitivity certificates of `pairFamily`

`conformance/HexCAD/Conformance.lean:798-803` checks that
`(Cert.resCerts 1 pairFamily).prim` is exactly `[[[]], [[]]]`. The value is derived from
the contract of `resCertsM` and `primCertsM` (`HexCoverings/McCallum.lean:513-549`), not by
running them:

- `resCertsM 1` maps each member's coefficient list `c`, read in `x₁` (`members`), to
  `(List.range 1).map fun j ↦ primCertsM 1 j (c.filter (!·.isEmpty))`. So `prim` has one
  list per member, two in all, each with one entry, for `j = 0`.
- The members are `x₁² - x₀` and `x₁² + x₀ - 1`. Their coefficient lists in `x₁` are
  `[-x₀, 0, 1]` and `[x₀ - 1, 0, 1]`, as the resultant check above them states. Without the
  zero coefficient they are `[-x₀, 1]` and `[x₀ - 1, 1]`.
- `primCertsM 1 0 cs` returns `[]` when a coefficient of `cs` has degree zero in `x₀`. It
  reads each coefficient in `x₀` (`splitIn`), and a coefficient of degree zero has a
  coefficient list of length one. Both lists contain the constant `1`, so both entries
  are `[]`.

Each of the two members contributes `[[]]`, which gives `[[[]], [[]]]`. The earlier check
compared only the lengths, `[1, 1]`.

## Not covered by a concrete test

- `checkQE_sound_of`, `checkCover_sound`, `levelSound_collins`, `levelSound_mcCallum`, `levelSound_lazard`,
  `sampleIn_of_linked`, `lazardOf_sound`, `lazardFibre_eq` and
  `LazardDelineation.isStackCell` are the steps of `checkQE_sound`'s proof. They are
  exercised only through it, and audited by their `#print axioms` guards
  (`Conformance.lean:813-`). The same block guards the theorems that the module
  applies concretely.
- T7, the soundness of a decomposition certificate, is deferred in the SPEC (#11096) and
  has no declaration.
