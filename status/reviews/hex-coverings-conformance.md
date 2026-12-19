# HexCoverings Phase 3 review

Review of HexCoverings against the exit criteria and reviewer checklist of
[PLAN/Phase3.md](../../PLAN/Phase3.md), the module contract and oracle
discipline of [SPEC/testing.md](../../SPEC/testing.md), and the "Conformance and
manual" section of
[HexCoverings/SPEC/hex-coverings.md](../../HexCoverings/SPEC/hex-coverings.md)
(`HexCoverings/SPEC/hex-coverings.md:1377`). Every dependency in `libraries.yml`
(`libraries.yml:696`: HexRealFormula, HexMvPoly, HexMvGcd, HexMvFactor,
HexResultant, HexRealRoots, HexRealAlgebraic, HexNumberField) has
`done_through ≥ 3`.

## Exit criteria

| Criterion | Evidence |
| --- | --- |
| 1. `conformance/HexCoverings/Conformance.lean` meets the module contract | The docstring (`conformance/HexCoverings/Conformance.lean:11-90`) declares the oracle (none in `core`; pinned Z3, cvc5 and python-flint through the four driver scripts in CI), the mode, the covered operations, properties and edge cases, and the sizes. The sibling modules `CoveringConformance.lean` (docstring `conformance/HexCoverings/CoveringConformance.lean:9-64`) and `RootCountConformance.lean` (docstring `conformance/HexCoverings/RootCountConformance.lean:12-32`) declare the same fields for covering export and for lifting over a prefix with several irrational coordinates. Every operation has at least three cases, every listed property and edge case has a check, and the modules contain none of the banned anti-patterns. |
| 2. Listed in the `HexConformance` globs | `lakefile.lean:1988-1989`: `HexCoverings.Corpus`, `HexCoverings.Literal`, `HexCoverings.Conformance`, `HexCoverings.CoveringConformance`, `HexCoverings.RootCountConformance`, `HexCoverings.KernelModels`, `HexCoverings.KernelRefutations` and `HexCoveringsTheory.Conformance` are `HexConformance` globs. |
| 3. Conformance/oracle tail green; `always`/`required` oracles wired | `scripts/ci/run_oracles.sh:84-87` has the four HexCoverings tuples: `coverings_z3.py`, `coverings_cvc5.py` and `coverings_flint.py` on `search.jsonl`, and `coverings_refutation_flint.py` on `refutations.jsonl`. `scripts/ci/run_oracles.sh:329-339` regenerates `KernelModels.lean` and `KernelRefutations.lean` from the case names in their headers and fails on any difference. The "Conformance oracles + BZ gates" step of `.github/workflows/ci.yml` (`.github/workflows/ci.yml:892`) sets `HEX_REQUIRE_ORACLES=1` (`.github/workflows/ci.yml:906`); the apt step installs `gap` (`.github/workflows/ci.yml:464`), and the pip step pins python-flint 0.9.0 and z3-solver 4.15.4.0, with cvc5 1.5.0 `if_available` (`.github/workflows/ci.yml:471-473`). CI runs on this repository's pull requests are cancelled under the merge queue's local-evidence process, so the evidence is a local run of `scripts/ci/run_oracles.sh` filtered to HexCoverings at the pull request's commit, linked from that pull request, in which every HexCoverings tuple passes. Under `HEX_REQUIRE_ORACLES=1`, `run_oracles.sh` exits before any tuple when no `gap` binary is present, whatever the library filter, and the HexCoverings drivers do not read that flag; the local run is made without it on a host without `gap`. CI sets the flag and installs `gap`. |
| 4. `done_through` bumped in the same PR | `libraries.yml:698`: `HexCoverings.done_through: 3`. |

## Reviewer checklist

- **Docstring fields:** present (criterion 1).
- **Every public operation in the SPEC has a check.** Search, projection,
  lifting, model export and checking, refutation export and checking, the
  ticked twins and the compiled entry point are checked in `Conformance.lean`,
  `CoveringConformance.lean` and `RootCountConformance.lean`, as their docstrings
  list. The input and projection guards `denseSize`, `denseDecline?`,
  `Poly.denseSize` and `projectionDecline?`, and the search's
  projection-coefficients decline under `Budget.projectionSize`, are checked at
  `conformance/HexCoverings/Conformance.lean:754-803`.
- **Input sizes:** determinants reach size 8, the top of the `core` range
  (`conformance/HexCoverings/Conformance.lean:165-171`). Atoms reach degree 12 in
  a projected coordinate (`fibre-dodecic`,
  `conformance/HexCoverings/Corpus.lean:154-155`), samples reach degree 8
  (`tower8` and `octic`, `conformance/HexCoverings/Corpus.lean:128` and
  `conformance/HexCoverings/Corpus.lean:148`) and 12 (`fibre-dodecic-model`).
  The seeded random shard (`conformance/HexCoverings/Corpus.lean:203-223`) has 24
  two-variable and 8 three-variable formulas of three atoms of total degree at
  most 2, the size of a typical `nra` goal in the usefulness corpus. Its docstring explains why it stays
  small: projected degrees, and with them the exported certificates, compound
  from level to level. The sizes are stated at
  `conformance/HexCoverings/Conformance.lean:82-89`.
- **Properties and edge cases:** each docstring bullet has a check.
- **No dead expected fields, literal copies or `f(x) = literal` from running `f`:**
  expected values are hand-derived from the documented contracts: resultants and
  principal subresultant coefficients from their matrices, signs from interval
  bounds, tick counts from the interruption points, root brackets from sign
  changes of the specialized quadratic
  (`conformance/HexCoverings/RootCountConformance.lean:137-163`), and guard sizes
  from the exponents. The named cases' verdicts are checked against their
  recorded `Corpus.Case.sat` (`conformance/HexCoverings/Conformance.lean:664-670`).
- **Build:** in place of the full `lake build HexCoverings HexConformance`, which
  builds every library's conformance, `lake build HexCoverings
  HexCoverings.Corpus HexCoverings.Literal HexCoverings.Conformance
  HexCoverings.CoveringConformance HexCoverings.RootCountConformance
  HexCoverings.KernelModels HexCoverings.KernelRefutations
  HexCoveringsTheory.Conformance HexRCF.LintTests HexReflectTheory.LintTests` is
  green, followed by the cache-off link of `hexcoverings_emit_fixtures`, a
  fixture and kernel-module regeneration with no difference, and the
  HexCoverings oracle tail. The log is
  `~/rcf-scratch/merge-logs/w22p-coverings-phase3-b7a5e0d2f4-gate.log`.
- **Conformance/oracle tail green on the PR:** criterion 3.
- **No CI matrix:** the oracle tuples extend the single job.
- **Oracle discipline.** Z3 (`qfnra`, nlsat) and cvc5 decide each search
  record's verdict from its formula and check every model
  (`scripts/oracle/coverings_z3.py:280`; `scripts/oracle/coverings_cvc5.py:199` runs the
  same checks with cvc5).
  python-flint recomputes each model's univariate residues, the squarefreeness
  and isolating interval of its defining polynomial, and each atom's sign at the
  sample, and evaluates the formula from those signs
  (`scripts/oracle/coverings_flint.py:190`). python-flint recomputes each
  refutation's root counts, cells, coverage, atom signs and factorizations, and
  the projection of its required families under the record's operator,
  McCallum's or Collins', with its product identities
  (`scripts/oracle/coverings_refutation_flint.py:808`). Each driver names the
  cases it requires (`scripts/oracle/coverings_z3.py:58`,
  `scripts/oracle/coverings_flint.py:78`,
  `scripts/oracle/coverings_refutation_flint.py:169`), and every driver rejects
  mutated records. The fields `library`, `profile` and `seed` are
  provenance metadata that no oracle reads
  (`conformance/HexCoverings/EmitFixtures.lean:105-109` and
  `conformance/HexCoverings/EmitFixtures.lean:181-184`).
- **Kernel replay:** `KernelRefutations` replays a representative set of
  refutations under `decide +kernel`. It includes `quartic`, whose chain point
  is algebraic, `m = t⁴ - 2` (`conformance/HexCoverings/KernelRefutations.lean:62-68`).
  Its kernel check takes about 1.9 s; most of the roughly 12 s it adds to the
  module's `lake lean` time is elaboration of the certificate term
  (`conformance/HexCoverings/EmitFixtures.lean:88-90`).

## Not covered

- The carried deferrals of
  [reports/deferrals/HexCoverings.md](../../reports/deferrals/HexCoverings.md)
  (`reports/deferrals/HexCoverings.md:10-12`): the kernel-reducible LRAT
  checker, `export` and `ExportOutcome`, and `CellCert`, `checkCell` and
  `clauseSem`. None has a declaration.
- The manual's worked example of an export guard declining (`exportFuel := 0`),
  [#12200](https://github.com/kim-em/hex-dev/issues/12200).
- The `nra` tactic and `printBits` belong to HexCoveringsTheory and are checked
  in `HexCoveringsTheory/TacticTests.lean`.

This review attests source 37a618d189, the last code commit before it.
