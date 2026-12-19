# HexCoverings carried deferrals

These are the SPEC rows of `HexCoverings/SPEC/hex-coverings.md` (HC) that have no
declaration and are carried through later phases. Before the library moves from
phase 6 to phase 7, each row must be closed, either by implementing it or by
deleting it from the SPEC.

| SPEC row (file:line) | Deferred at | Blocker | Closes when |
|---|---|---|---|
| HC:46 kernel-reducible LRAT checker | Phase 1 | LRAT path deferred until after the release ([#11383](https://github.com/kim-em/hex-dev/issues/11383#issuecomment-7829872711)) | a list-form LRAT checker, or `Std.Tactic.BVDecide.LRAT.check` under `decide +kernel`, checks cell-clause refutations with conformance coverage, or the row is deleted |
| HC:278 `export : SearchSample n → Budget → ExportOutcome n` | Phase 1 | deferred with `CellCert` ([#11383](https://github.com/kim-em/hex-dev/issues/11383#issuecomment-7829872711)) | `export` and `ExportOutcome` exist with conformance coverage, or the row is deleted |
| HC:285 `CellCert` (§ One cell explanation); HC:342 `checkCell`, `clauseSem` | Phase 1 | deferred with the LRAT path ([#11383](https://github.com/kim-em/hex-dev/issues/11383#issuecomment-7829872711)) | `CellCert`, `checkCell` and `clauseSem` exist with conformance coverage and HexSturm is added as HC:25-26 says, or both the section and the HC:342 `checkCell` contract are deleted |
