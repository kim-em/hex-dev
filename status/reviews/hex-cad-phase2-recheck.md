# Phase-2 review, delta re-check: HexCAD and HexCADTheory

- Source: main at `cb134d2476`, with the review files and the HexCAD token PR's docstrings. Line numbers refer
  to that tree.
- Reviewer: independent non-author reviewer, read-only (no build), over Part 3 of
  `status/reviews/hex-cad-phase2.md`, Part 2 of `status/reviews/hex-cad-theory-phase2.md`, the
  two tokens, the deferral files and the row-c5 note in `HexRealTactic/SPEC/hex-real-tactic.md`.
  Sol (Codex, GPT-6.2) gave a read-only second read of the defs added since `558cad772`; the
  reviewer checked its findings, and the notes say which were reproduced.

**Verdict at that revision: hold both tokens until B1 and B2 are resolved.** Every other claim
holds, or holds up to a citation or wording fix.

## Blocking and docstring findings

| # | Finding | Disposition |
|---|---|---|
| B1 | `AtomInfo.ofAtom?` (`HexCAD/Decompose.lean:242`) and `Matrix.ofQF?` (`:257`) are unreferenced and still on main, yet the M8 row, the hex-cad token and Part 3's preamble say a PR deleted them | deleted by #12367; the HexCAD token attests a main that includes it. B1 concerns HexCAD only: Phase-2 coupling is local (`PLAN/Phase2.md`), so the HexCADTheory token does not wait for it |
| B2 | the reviewer reference of both review files is a placeholder | it now names this file |
| N1 | `HexCAD/LaplaceWork.lean` `projOK` and `qe` present the estimate as exact on every accepted certificate, against the corrected HexCoverings docstrings | fixed in the HexCAD token PR: both say the estimate is for an exported certificate and can be off in either direction elsewhere |
| N2 | `covers` says "with their levels", but each tuple carries the base dimension `k` of a covering of level `k + 1` | fixed in the HexCAD token PR |
| N3 | `exportCertM` returns a fixed cover at arity 0 without saying that `checkQE` ignores it there | fixed in the HexCAD token PR: the docstring says so (`checkQE` compares the constant formulas at arity 0) |
| N4a | `linkWith` zips to the shorter coordinate list (Sol) | right as written, no defect: a child sample has one coordinate more than its parent, so the zip walks the parent's coordinates, and `Link.check` rejects any other length (`Cert.lean:97`, `:103`) |
| N4b | `exportCoverM` says a partial-mode stack exports only its deciding cell, but it exports the whole stack when that cell is the last one (Sol) | correct: the cell count then matches the full stack (`full`). Fixed in the HexCAD token PR |
| N4c | the `operatorRefused` docstring omits certification refusals (Sol) | correct: `buildM` also throws it when a member fails `primCertM`, and `discResM` refuses non-primitive factors. Fixed in the HexCAD token PR |
| N4d | `resultantsM`, `discResM` and `basisResM` say "discriminants" but compute `Res(f, f′)` (Sol) | correct: `Res(f, f′) = ±lc(f) · disc(f)` (`hex-cad.md`, Replay cost). Fixed in the HexCAD token PR |
| N4e | `discResM` does not check positive degree (Sol) | right as written, no defect: `Filed.file` files each factor under its main variable, so every member of level `k` has positive degree in `x_k` (`Projection.lean:138-144`) |
| N5 | the new `buildM` docstring line is 135 columns | fixed in the HexCAD token PR: reflowed |
| N6 | claim 6 cited a measurement directory outside the repository | fixed in this PR: the row's own numbers are the record, with #11959 (comment 7896248420) |
| N7 | a later Sol read of the exit criteria found that claim 6's "the `cad` tactic decides sentences and never reaches" `selectFactorsM` and `widenM` is false: the tactic's free parameters reach `solutionM` (`HexCADTheory/Tactic.lean:244-250`, `HexCAD/QE.lean:135-140`, `conformance/HexCADTheory/Conformance.lean:93-94`) | corrected in the #11959 row of `hex-cad-phase2.md`; the HexCAD token PR implements the incremental remedies, with output identical to the previous bodies |

## Claims

| # | Claim | Verdict | Evidence | Disposition |
|---|---|---|---|---|
| 1 | `homEval` made homogeneous Horner by #12019 (A, Fable CAD-17) | holds | `homEval.go` at `Cert.lean:84-86`; `eval_homEval_go` at `HexCADTheory/Link.lean:36` | |
| 2 | kernel binomials fixed by #11536 (B) | holds | `Hex.Nat.binom` at `Cert.lean:205`, `Decompose.lean:102` | |
| 3 | `polyBox` power table rejected by measurement (C, M1) | holds | Part 1 gives six AB/BA pairs, 1.009-1.025× slower; `polyBox` unchanged (`Decompose.lean:55-60`) | |
| 4 | `Projection.file` deduplication fixed by #12261 (C, M3) | holds (code) | `Projection.Filed`, a hash set per level (`Projection.lean:126-148`); timing not re-measured | |
| 5 | repeated Collins attempts in `qeRunM` fixed by #11542 (C, M4) | holds | `QE.lean:162-172` | |
| 6 | incremental checks in `widenM`, `selectFactorsM`, `pruneM` a documented limit (#11959) | partly: line numbers off by one or two | `Term.admits` :49-50, `restrict` :53-54, `selectFactorsM` :68-77, `widenM` :80-94, `pruneM` :98-117; the analysis, the ticks (:72, :84) and the other citations hold | citations fixed; the claim that the `cad` tactic never reaches the loops was false (N7), and the HexCAD token PR makes both incremental |
| 7 | `coeffsAfter`, `lazardSteps` rejected by measurement (D, M5) | partly: wording | Part 1 gives kernel timings and a corpus count, not a paired measurement | row now says "rejected with evidence" |
| 8 | export re-isolation fixed by #11566 (E, M2) | holds | `Cert.lean:706-708`, `:712-714` | |
| 9 | the alias `replay` deleted by #11536 (F, M6) | holds | no `def replay`; `checkQE` at `Cert.lean:359` | |
| 10 | the `liftLines` model fixed by #11552 (G) | holds | `hex-cad.md:627-628` | |
| 11 | HexCoverings blockers fixed in HexCoverings | holds (code) | Brown subresultants (`HexCoverings/Projection.lean:38-46`); shared `roots` in `factOf` (`RefuteExport.lean:170-173`); shared `powerTables` (`Sample.lean:185-187`); homogenized `evalAt` (`RootCount.lean:186-194`) | |
| 12 | raw projections used, fixed by #12019 (M7) | holds | `buildFromM` calls `mcCallumRawM`/`lazardRawM` (`Projection.lean:301-308`), which call `basisResM` (:231, :250) | |
| 13 | unreferenced wrappers deleted (M8) | does not hold (last item) | `fileDerivs`, `closeDeriv`, `selectFactors` deleted by #12019 and `pointWith` by #11730; `AtomInfo.ofAtom?` and `Matrix.ofQF?` remain | B1 |
| 14 | module docstring names Lazard, #12261 (M9) | holds | `Projection.lean:14-15` | |
| 15 | `Cover` docstring fixed in the HexCAD token PR (M10) | holds | `Cert.lean:148-152` | |
| 16 | SPEC places `checkQE_sound`, #11533 (M11) | holds | `hex-cad.md:238-248`; `Lazard.lean:233`, `:244` | |
| 17 | Astra CAD-1 fixed by #12008; extension #11958 | holds | `Tactic.lean:302-305`; `Conformance.lean:51-53`; #11958 open | |
| 18 | Fable CAD-1 fixed at sample export by #12272, residual decline above `towerDegree` | holds | `HexCoverings/Model.lean` `degreesDivide` :169, `towerDegree` :194, `recovers` :210-211, `presentationWithin` :220-235; conformance `Conformance.lean:156` | |
| 19 | Fable CAD-2 carried on #11951, tick aspect in #12104 | partly | #11951 open with the comment; #12104 is closed | row now says #12104 is closed |
| 20 | Fable CAD-3 carried as #11951 | holds | #11951 open, describes it | |
| 21 | Fable CAD-4, CAD-8b partly fixed; `linkWith` span carried as #12332 | holds | `linkOfM_id` at `Cert.lean:639`; #12332 open and matches; #12132 is an issue, not a PR | wording fixed in this PR |
| 22 | Fable CAD-5 fixed by #12019 | holds | `Cert.lean:267`; `LaplaceWork.lean:29` | |
| 23 | Fable CAD-6 fixed by #12019 | holds | own-projection text in `hex-cad.md` near :17-26 | |
| 24 | Fable CAD-8 fixed by #12008 and #12010 | holds | `Run.cells` at `QE.lean:81`, read at `Cert.lean:931` | |
| 25 | Fable CAD-9 fixed by #12008 and #12061 | holds | `hex-cad.md:92-93`, :121-150; `Tactic.lean:184-186` | |
| 26 | Fable CAD-10, CAD-12 fixed by #12019 and #12008 | holds | twins and the unreachable `.rejected` branch deleted | |
| 27 | Fable CAD-11 fixed by #12019 | holds | as 12 | |
| 28 | Fable CAD-13 fixed by #12019 and #12238 | holds; citation imprecise | `Formula.lean:186`, :209; the driver applies `checkQE_formula` at `conformance/HexCADTheory/Conformance.lean:341` | citation fixed in this PR |
| 29 | Fable CAD-15 carried as #11954 | holds | #11954 open | |
| 30 | Fable CAD-16 carried as #11955 and #11787 | holds | both open | |
| 31 | Fable CAD-17 fixed by #12019 | holds | as 1 | |
| 32 | Fable CAD-18, Astra CAD-2 carried as #11959 | holds | #11959 open | CAD-18 (reusing levels after a signature clash) stays open on #11959; Astra CAD-2's `widenM` checks are made incremental in the HexCAD token PR |
| 33 | Astra CADT-1 fixed by #12059 | holds | `_id` theorems at `Cert.lean:491`, :522, :534, :550 | |
| 34 | Astra CADT-2 fixed | holds | `hex-cad.md:334` | |
| 35 | `LaplaceWork.projOK` at `k = 0` fixed by #12238 | holds | `LaplaceWork.lean:29` | |
| 36 | `checkQE_formula` no longer re-proves `checkQE_sound_prenex`, #12238 | holds | `Formula.lean:186` | |
| 37 | no local copy of `quoteOperator`, #12238 | holds | `Replay.lean:59` | |
| 38 | `buildM` docstring: first level not projected, the HexCAD token PR | holds | `buildFromM` breaks at `k = 0` | N5 |
| 39 | `Projection.file` deduplication, #12261 | holds | as 4 | |
| 40 | estimator docstrings corrected, the HexCAD token PR (#12221 (ii)) | partly | the HexCoverings docstrings are accurate; the HexCAD ones were not | N1 |
| 41 | `LaplaceWork.qe` ignores `rc` in its key (#12221 (i)) open | holds | `LaplaceWork.lean:42`; exported covers with one key have one `rc` (`Cert.lean:738`) | |
| 42 | replay times a second Collins check (#12221 (iii)) open | holds | `Replay.lean:50-52` | |
| 43 | HexCADTheory S1–S5, S7 fixed by #11533 | holds | `hex-cad-theory.md:19-21`, 57-62, 95-102, 115-119 | |
| 44 | S6: Replay docstring covers every operator | holds | `Replay.lean:12` | |
| 45 | M1: tests out of the library, #11582 | holds | `HexCADTheory.lean` imports no test module | |
| 46 | M2: `checkQE_formula` proof, #12238 | holds | as 28 | |
| 47 | M3: one operator quoter, #12238 | holds | as 37 | |
| 48 | M4: no `throwError` after `refute`, #12008 | holds | the `.wrong` branch calls `refute`, which throws | |
| 49 | M5: `Formula.lean` line widths, #12238 | holds; evidence cell empty | no line of `HexCADTheory/Formula.lean` over 100 columns | cell filled in this PR |
| 50 | M6: HexCoveringsTheory namespaces, #11555 | holds | `HexCoveringsTheory/Analytic.lean:33` | |
| 51 | M7: SPEC lists conformance targets, #11533 | holds | `hex-cad-theory.md:119-125` | |
| 52 | `eval_homEval` reproved, #12019 | holds | as 1 | |
| 53 | Astra CADT-1, #12059 | holds | `Cert.lean:491-555`; `Lazard.lean:233`; `Tactic.lean:237` | |
| 54 | T7 deferred (#11096) | holds | `reports/deferrals/HexCADTheory.md`; #11096 open | |
| 55 | scans clean over HexCAD and HexCADTheory | holds | grep words, `sorry`/`axiom`/`native_decide`, `@[extern]` and native types | |
| 56 | imports match `libraries.yml` | holds | `libraries.yml:700-709` | |
| 57 | every SPEC-named declaration exists, except T7 | holds | T7 at `hex-cad.md:382-398`, `hex-cad-theory.md:134-137`, carried with #11096 | |
| 58 | no data-level placeholder in the defs added since `558cad772` | holds | all 62 compute their documented values; docstring notes N1-N4 | |
| 59 | the code docstrings the HexCAD token PR changes are accurate | partly | `Cover`, `buildM` and the HexCoverings `LaplaceWork` docstrings hold; the HexCAD `LaplaceWork` ones contradicted them | N1 |
| 60 | the tokens are supported, follow-ups open, `done_through` 2 (both tokens, as drafted together for this re-check) | partly | `libraries.yml:703`, :709 in that draft; every listed follow-up open and matching; #12367, merged before the HexCAD token | B1 |
| 61 | the row-c5 note in the tactic SPEC, added by the HexCAD token PR, is accurate | holds | the pre-#12272 product bound (`HexCoverings/Model.lean`); the 112 s figure is one unpinned run, as the note says | |
