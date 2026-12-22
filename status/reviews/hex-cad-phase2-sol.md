# Phase-2 review, second read: HexCAD and HexCADTheory delta

- Source: main at `be484b634d`, with the review files, the HexCAD token PR's docstrings and the #12272 diff.
- Reviewer: Sol (Codex, GPT-6.2), read-only, over Part 3 of `status/reviews/hex-cad-phase2.md`
  and Part 2 of `status/reviews/hex-cad-theory-phase2.md`.

**Verdict at that revision: hold both tokens.** Each finding and its disposition:

## Blockers

- **#12272 did not compose with #12225.** #12225's `generatorOfM` calls the unbounded ticked
  presentation and its `_id` lemma, and #12272 had changed that function's signature. Resolved
  in #12272: the bounded ticked twin is named `presentationWithinM`, and `presentation`,
  `presentationM` and `presentationM_id` are kept byte-identical to main.
- **The #11959 carry was not a constant factor.** `selectFactorsM` and `widenM` cost grows with
  the number of factors (`HexCAD/Solution.lean:66-92`). First resolved as a documented limit;
  a later exit-criteria read found that the `cad` tactic reaches both loops through free
  parameters, and the HexCAD token PR makes them incremental (the Part 3 row).

## Corrections to the dispositions

- **Fable CAD-1 is fixed at sample export, with a residual decline above `towerDegree`.**
  Recorded in Part 3. The exactness of the divisibility skip is proved by
  `ofAlgebraics?_mapM_eq_none` (#12292).
- **Fable CAD-4 and CAD-8b are partly fixed.** #12225 ticks `linkOf`. The pure `linkWith` span
  is still without a tick and is recorded as such. Recorded in Part 3.
- **M8 was partly fixed.** `AtomInfo.ofAtom?` and `Matrix.ofQF?` still had no callers. They are
  deleted in a separate PR.
- **The Laplace estimator's docstrings still overclaimed.** On a certificate export did not
  produce, the estimate can also overcount. Fixed in the HexCAD token PR (`HexCoverings/LaplaceWork.lean`).
- **Citations.** Corrected in Parts 2 and 3:
  - C/M4 now cites `QE.lean:162-172`;
  - E/M2 adds the stack merge;
  - M7 names both raw projections;
  - CAD-8 credits #12010;
  - CAD-9 adds the tactic trace;
  - CAD-13 adds the conformance driver;
  - S1-S5 extends through `:62`;
  - CADT-1 extends through `Cert.lean:554` and states the proof dependency correctly.
- **Docstrings.**
  - `Cover` now names the Lazard evaluation of a nullified member.
  - `buildM` now qualifies basis refusal as applying above the first level.
  - Both are fixed in the HexCAD token PR.
- **The T7 range** in the deferral reports is corrected to the SPEC lines at the token's revision.

## Confirmed

- The remaining Part 3 rows are supported by the cited evidence.
- #12225 and #12261 introduce no placeholder, wrong-shape body or unproved twin.
- T7 is the only SPEC deliverable without a declaration. `reports/deferrals/HexCADTheory.md` and `reports/deferrals/HexCAD.md` carry it.
- There is no `sorry`, `axiom`, `native_decide` or grep-word hit.
- The imports agree with `libraries.yml`.
