# HexRealClosure carried deferrals

SPEC rows of `HexRealClosure/SPEC/hex-real-closure.md` (RC) that have no
declaration and are carried through later phases. Each row must be closed,
by implementing it or deleting it from the SPEC, before the library's
phase 6 to 7 transition.

| SPEC row (file:line) | Deferred at | Blocker | Closes when |
|---|---|---|---|
| RC:583 `certify`, `Replay.check` | Phase 1 | not implemented; literal certificates are validated per evidence kind (companion [literal certificate validation](../../HexRealClosureTheory/SPEC/hex-real-closure-theory.md#literal-certificate-validation) table), and kernel-proof generation is a separate experimental, deferred contract ([#10378 deferral list](https://github.com/kim-em/hex-dev/issues/10378#issuecomment-7787084165)) | `certify` and `Replay.check` exist with conformance coverage, or the row is deleted |
| RC:956 `Replay.check_sound`, `checks` | Phase 1 | statements over the absent `Replay.check` ([#10378 deferral list](https://github.com/kim-em/hex-dev/issues/10378#issuecomment-7787084165)) | both theorems are proved in HexRealClosureTheory, or the row is deleted |
| RC:817 `Realization.check` | Phase 1 | not implemented; the delivered cases are `Tower.Sample.Family.cell_signs` and `Tower.Sample.Region.sample_correct` ([#10378 deferral list](https://github.com/kim-em/hex-dev/issues/10378#issuecomment-7787084165)) | `Realization.check` exists with its realization contract, or the row is deleted |
| RC:871 `Sample.specialize` | Phase 1 | not implemented for arbitrary finite acyclic tower replays; the delivered cases are `Specialize.realizeReplay` and `Specialize.exists_nested_selected` ([#10378 deferral list](https://github.com/kim-em/hex-dev/issues/10378#issuecomment-7787084165)) | `Sample.specialize` is proved for the full replay DAG, or the row is deleted |
| RC:897 checked exporter to the HexCoverings literal format | Phase 1 | not implemented ([#10378 addendum](https://github.com/kim-em/hex-dev/issues/10378#issuecomment-7783609035)) | the exporter exists with coefficient-sign replay and correspondence, or the row is deleted |
