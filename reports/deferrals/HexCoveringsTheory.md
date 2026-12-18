# HexCoveringsTheory carried deferrals

These are the SPEC rows of `HexCoveringsTheory/SPEC/hex-coverings-theory.md` (HCT)
that have no declaration and are carried through later phases. Before the library
moves from phase 6 to phase 7, each row must be closed, either by proving it or by
deleting it from the SPEC.

| SPEC row (file:line) | Deferred at | Blocker | Closes when |
|---|---|---|---|
| HCT:89 `checkCell_sound`, with the soundness of an LRAT refutation over cell clauses | Phase 1 | stated over the absent `checkCell` and LRAT checker; LRAT path deferred until after the release ([#11383](https://github.com/kim-em/hex-dev/issues/11383#issuecomment-7829872711)) | both are proved with an axiom guard, or the row is deleted |
| HCT:93 `export_sound` | Phase 1 | stated over the absent `export`; deferred with `CellCert` ([#11383](https://github.com/kim-em/hex-dev/issues/11383#issuecomment-7829872711)) | `export_sound` is proved, or the row is deleted |
