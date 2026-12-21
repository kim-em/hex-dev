# HexCADTheory carried deferrals

These are the SPEC rows of `HexCADTheory/SPEC/hex-cad-theory.md` (HCADT) that
have no declaration and are carried through later phases. Before the library
moves from phase 6 to phase 7, each row must be closed, either by proving it or
by deleting it from the SPEC.

| SPEC row (file:line) | Deferred at | Blocker | Closes when |
|---|---|---|---|
| HCADT:134-137 T7: a checked full decomposition is, after coordinate reversal, a `TauCeti.IsCAD` adapted to the input family (the counterpart of `exists_isCAD_signInvariant`) | Phase 1 | stated over the absent decomposition certificate; deferred until after the release ([#11096](https://github.com/kim-em/hex-dev/issues/11096#issuecomment-7829872443)) | the soundness theorem is proved with an axiom guard, or the row is deleted |
