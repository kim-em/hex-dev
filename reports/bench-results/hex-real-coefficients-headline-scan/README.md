# HexRealCoefficients headline scan

This scan is the evidence for the `## Headline correctness theorem` section of
`HexRealCoefficients/SPEC/hex-real-coefficients.md`. It follows the method of
`reports/bench-results/hex-real-tactic-headline-scan/`.

- `Scan.lean.txt` imports `HexRealCoefficients` and turns on `trace.rcf.dispatch`
  and `trace.Hex.RCF.Finite`. It proves 13 sample goals with `rcf`, one or more
  for each handler route, and adds each one as a theorem. It then walks the type
  and value of each proof, following the auxiliary declarations of its own
  module, and records two groups of theorems: those from `HexRealCoefficients.*`
  modules (`HRC`) and those from the other Hex libraries (`OTHER`).
- `scan.out` is its output: one `lake lean` run at LEAN_NUM_THREADS=1 with rc 0.
  Local paths are removed.

Routes, with the closing lemma in the proof term:

| Goal | Route | Closing lemma |
| --- | --- | --- |
| `c_guarded`, `c_rpow`, `s_reduced`, `f_separate` | common field (`CommonTactic.dispatch`); `s_reduced` after a reduced target, `f_separate` per half after separation | `FieldCells.forall_formula` |
| `c_nested`, `c_root` | common field | `FieldCells.exists_formula` |
| `c_lowered` | rational lowering | `Hex.RCF.check_sound` (HexRCF) |
| `s_linear`, `s_cells`, `s_relations` | registered constants (`Tactic.supplied`), linear-atom split; `s_relations` after `Relations.reduce?` | `LinearAtoms.check_sound` |
| `s_square` | registered constants, polynomial cells | `PolynomialBuild.check_sound` |
| `s_direct`, `s_witness` | registered constants, direct containment | none: `norm_num` and `nlinarith` over `Registration.containment` |
