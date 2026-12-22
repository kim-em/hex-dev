# HexCAD carried deferrals

These are the SPEC rows of `HexCAD/SPEC/hex-cad.md` (CAD) that have no
declaration and are carried through later phases. Before the library moves from
phase 6 to phase 7, each row must be closed, either by implementing it or by
deleting it from the SPEC.

| SPEC row (file:line) | Deferred at | Blocker | Closes when |
|---|---|---|---|
| CAD:382-398 T7 decomposition certificate: the scaled product identity linking each nonzero input to the certified factors, root counts showing that each level's sample chain holds every distinct root of the members that do not vanish identically, and children in one-to-one correspondence with the chain's sections and sectors | Phase 1 | decomposition certificates deferred until after the release ([#11096](https://github.com/kim-em/hex-dev/issues/11096#issuecomment-7829872443)) | the certificate and its checker exist with conformance coverage, or the row is deleted |
