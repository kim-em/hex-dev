# Phase-2 review: HexCADTheory

This record has two parts:

1. The first reviewer's independent Phase-2 review at `558cad772`. It is reproduced below with private-ledger references replaced by public links, so its line numbers refer to that revision.
2. A delta re-check against `main` at `cb134d2476` by a fresh reviewer agent (non-author), see `hex-cad-phase2-recheck.md`. It confirms how every finding was resolved and repeats the `PLAN/Phase2.md` scans. Sol gave the re-check an independent read (`hex-cad-phase2-sol.md`). The design-review findings for this library (Astra CADT-1 and CADT-2) are recorded in `hex-cad-phase2.md`, Part 2.

---

## Part 1. First review at `558cad772`

- Source: kim-em/hex-dev `origin/main` @ `558cad772`
- Reviewer: Claude, an agent session that did not write the library
- Scope:
  - `HexCADTheory.lean`, `HexCADTheory/*.lean` (about 2740 lines);
  - the six `namespace HexCADTheory` files in `HexCoveringsTheory/` (`Analytic`, `Lazard`, `Order`, `McCallum`, `ResCerts`, `Split`);
  - `conformance/HexCADTheory/{Replay,Kahan}.lean`.
- References: `HexCADTheory/SPEC/hex-cad-theory.md`, `HexCAD/SPEC/hex-cad.md` (§ Certificates, § Theory plan, § Projection variants) and the `PLAN/Phase2.md` questions.
- Read-only review: nothing was built or run.

## Blockers

None in the Lean code. The library holds no executable algorithm except the tactic driver; every proof is complete (no `sorry` or `axiom`), and `#print axioms` is guarded (`Lazard.lean:248-259`). HexCAD's B1 (`homEval`) needs `eval_homEval` (`Link.lean:37`) reproved, which falls under that fix.

These **must be fixed before the token** because the SPEC contradicts the code:

- **S1, Lazard soundness is listed as deferred.** The SPEC says Lazard soundness is not done and that `checkQE` refuses Lazard certificates (`hex-cad-theory.md:82-84`). In fact `levelSound_lazard` is proved (`Lazard.lean:158`) and `checkQE` accepts every operator (`HexCAD/Cert.lean:348-359`).
- **S2, `checkQE_sound_prenex` is misplaced and mis-stated.** The SPEC puts it in `Cert.lean` and gives it a Collins-only signature (`:29-32`, `:42-43`). In the code it is in `Lazard.lean:241`, takes any `op`, and is what the tactic applies (`Tactic.lean:172`).
- **S3, `checkQE_sound` is misplaced.** The SPEC says `McCallum.lean` (`:40`); the code has it at `Lazard.lean:230`.
- **S4, the Tactic imports are wrong.** The SPEC says `Tactic.lean` does not import the McCallum proof (`:43`). It imports `HexCADTheory.Lazard`, which imports McCallum (`Tactic.lean:8`), and its default operator is `.lazard` (`:119`).
- **S5, no headline theorem is named.** `PLAN/Conventions.md` requires one past Phase 4. Proposal: `checkQE_formula` (`Formula.lean:174`), the Mathlib-facing statement. It is the shape of T6. `checkQE_sound` is the operator-generic core, and `checkQE_sound_prenex` is the tactic form.
- **S6, the Replay docstring is wrong.** `conformance/HexCADTheory/Replay.lean:8-13` says "The `cad` tactic certifies under Collins' operator only". The tactic tries Lazard first.
- **S7, the SPEC paragraph omits Lazard.** It names Collins and McCallum (`:58-60`) but not `levelSound_lazard`/`LzGood` or the stack lemmas in `LazardStack.lean`/`LazardEval.lean` (`lazardOf_sound`, `LazardDelineation.isStackCell`).

T7 (`IsCAD`, #11096) stays deferred. The refreshed SPEC keeps T7 alone under Deferred.

## Minor (follow-up acceptable)

- **M1, `TacticTests` ships in the library.** The umbrella `HexCADTheory.lean:16` imports it, so building `HexCADTheory` runs 18 `cad` elaborations. `sqrt_exists` is a `public theorem` of the library (`TacticTests.lean:15`).
  - These tests belong in the contract `conformance/HexCADTheory/Conformance.lean`, which is also the Phase-3 deliverable.
  - Fix: move them there, drop the umbrella import, and add the file to the conformance globs.
- **M2, a proof is restated.** `checkQE_formula` (`Formula.lean:180`) restates the composition in `checkQE_sound_prenex` (`Lazard.lean:247`). It should apply `checkQE_sound_prenex h v`.
- **M3, a quoter is duplicated.** `Replay.operatorE` (`conformance/HexCADTheory/Replay.lean`) duplicates `Hex.CAD.Tactic.quoteOperator` (`Tactic.lean:155`).
- **M4, dead code.** In `Tactic.certificate`, the `.wrong` branch's final `throwError` (`Tactic.lean:147`) is unreachable, because `refute` always throws.
- **M5, two lines exceed 100 columns** (`Formula.lean:162`, `:166`).
- **M6, six files have the wrong namespace for their location.** These HexCoveringsTheory files declare `namespace HexCADTheory`: `Analytic`, `Lazard`, `Order`, `McCallum`, `ResCerts`, `Split`. They hold the analytic-submanifold, valuation and order glue that both the covering and the CAD lifting use.
  - Proposed target: keep them in HexCoveringsTheory (HexCoverings' own McCallum covering soundness, `CoveringMcCallum.lean`, consumes them) and rename the namespace to `HexCoveringsTheory`.
  - This is sequenced with the HexCoverings fixes. It is not part of this review's fixes.
- **M7, the SPEC says nothing about the conformance and Kahan targets.** `conformance/HexCADTheory/Replay.lean` (the CI `HexCADTheoryReplay` target) is not mentioned. `Kahan.lean` is mentioned only as the manual target. Update this together with P3.

## Phase-2 questions

- **Statements against the SPEC.** These hold:
  - `checkQE_sound`: for every `x`, `Holds … (List.ofFn x) ↔ S.ψ.toProp x`. `replay` checks `Valid` for `φ` and `ψ`, so the statement is not vacuous.
  - `checkQE_formula`: `IsQF` plus `Realize`-equivalence, as in T6.
  - `exists_isQF_realize_iff_of_checkQE`: the shape of Tau Ceti's theorem, with no real parameters.
  - `Prenex.realize_formula` and `QF.realize_formula` (T1).
  - The T2 to T5 names: `evalAt_sound`, `holds_of_const`, `cover_sound`, `agrees_of_answer`, `sampleIn_of_linked`, plus `child_good`, `child_nonempty` and `exists_assigned` from HexCoveringsTheory.
  - T8 and T9: `levelSound_mcCallum` and `levelSound_lazard`.

  The only mismatches are the SPEC lag in S1 to S4.
- **Intermediate lemmas.** None missing. The generic induction `checkQE_sound_of` plus `LevelSound` cleanly separates each operator's obligations.
- **Placeholders.** None. The definitions are `Holds`, `Value`, `Agrees`, the `CoverOK`/`NodeOK` predicates, `term` (by choice, noncomputable, theory only), `lazardPoly`, `realPart` and `lazardFibre`. Each is the mathematical object its name says.
- **DAG.** The imports are `HexCAD.Cert`, `HexCoveringsTheory.*`, `HexRealFormulaTheory.Reify` (meta), Tau Ceti and Mathlib. This matches `libraries.yml` (`[HexCAD, HexCoveringsTheory, HexRealFormulaTheory]`).
- **Grep words.** None found. No `sorry`, `axiom` or `native_decide`.
- **Aliases.** M2 and M3. No core duplicates found among the local list lemmas: `length_of_mapM` is a `List.mapM` length lemma for `Option`. Core has `List.length_mapM`-style lemmas only for some monads; check this before Phase 6.

---

## Part 2. Delta re-check at `cb134d2476`

| Item | Status | Evidence |
|---|---|---|
| S1–S5, S7: the SPEC lags the code | fixed by #11533 | `HexCADTheory/SPEC/hex-cad-theory.md:19-21` (headline `checkQE_formula`), `:57-62` (`checkQE_sound` and `checkQE_sound_prenex` in `Lazard.lean`, every operator), `:95-102` (`levelSound_lazard`, `LzGood`, `lazardOf_sound`, `LazardDelineation.isStackCell`), `:115-119` (the tactic's Lazard default and its imports) |
| S6: the Replay docstring says Collins only | fixed | `conformance/HexCADTheory/Replay.lean:12-13` |
| M1: `TacticTests` ships in the library | fixed by #11582 | the tests are in `conformance/HexCADTheory/Conformance.lean`; `HexCADTheory.lean` imports no test file |
| M2: `checkQE_formula` restates its proof | fixed by #12238 | `HexCADTheory/Formula.lean:186` (`checkQE_sound_prenex h v`) |
| M3: duplicated operator quoter | fixed by #12238 | `conformance/HexCADTheory/Replay.lean:59` (`Hex.CAD.Tactic.quoteOperator`) |
| M4: unreachable `throwError` after `refute` | fixed by #12008 | `HexCADTheory/Tactic.lean` (`.wrong` branch) |
| M5: two lines over 100 columns in `Formula.lean` | fixed by #12238 | no line of `HexCADTheory/Formula.lean` is over 100 columns |
| M6: `namespace HexCADTheory` in six HexCoveringsTheory files | fixed by #11555 | e.g. `HexCoveringsTheory/Analytic.lean:33` |
| M7: the SPEC omits the conformance targets | fixed by #11533 | `HexCADTheory/SPEC/hex-cad-theory.md:119-125` |
| HexCAD's B1 (`homEval`): `eval_homEval` reproved | done by #12019 | `HexCADTheory/Link.lean:36` (`eval_homEval_go`) |
| Astra CADT-1: ticked walks unproved | fixed by #12059 | `HexCAD/Cert.lean:491-555`: the `_id` theorems prove the ticked walks equal to the pure checks they precompute; `checkQE_sound` and the tactic's proof use `checkQE` itself (`HexCADTheory/Lazard.lean:233`, `HexCADTheory/Tactic.lean:237`) |
| T7 (`IsCAD`, `exists_isCAD_signInvariant`) | deferred (#11096) | `reports/deferrals/HexCADTheory.md` |

Other lines in `HexCADTheory/{Cert,LazardEval,Tactic}.lean` are still longer than 100 characters. No lint enforces the limit, so they are left for the Phase-6 style pass.

### `PLAN/Phase2.md` scans at `cb134d2476`

- **Grep words:** none.
- **Forbidden constructs:** no `sorry`, `axiom` or `native_decide`.
- **Axioms:** `#print axioms` is guarded for `checkQE_sound`, `checkQE_sound_prenex` (`Lazard.lean`) and `checkQE_formula` (`Formula.lean:209`).
- **Placeholders:** none. The definitions are the mathematical objects their names say.
- **Imports:** `HexCAD.{Cert,LaplaceWork}`, `HexCoveringsTheory.*`, `HexRealFormulaTheory.Reify`, Tau Ceti and Mathlib, which matches `libraries.yml` (`[HexCAD, HexCoveringsTheory, HexRealFormulaTheory]`).
- **SPEC coverage:** T1–T6, T8 and T9 resolve to theorems. T7 is the one deferral (`reports/deferrals/HexCADTheory.md`).
