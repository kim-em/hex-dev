# HexRealCoefficients headline scan

This scan is the evidence for the `## Headline correctness theorem` section of
`HexRealCoefficients/SPEC/hex-real-coefficients.md`. It follows the method of
`reports/bench-results/hex-real-tactic-headline-scan/`.

- `Scan.lean.txt` imports `HexRealCoefficients` and turns on `trace.rcf.dispatch`
  and `trace.Hex.RCF.Finite`. It proves 13 sample goals with `rcf` and adds each
  one as a theorem. It then walks the type and value of each proof, following
  the auxiliary declarations of its own module, and records two groups of
  theorems: those from `HexRealCoefficients.*` modules (`HRC`) and those from
  the other Hex libraries (`OTHER`).
- `scan.out` is its output: one `lake lean` run at LEAN_NUM_THREADS=1 with rc 0.
  Local paths are removed.
- `Scan2.lean.txt` runs the same walk on two goals whose one coefficient is a
  bare `α.toReal` of the selected quartic root of `HexRCF.CertificationInputs`,
  which `CommonTactic.dispatch` passes to `Tactic.proveSource`. It also imports
  `HexRCF.CertificationInputs`. `scan2.out` is its output, from one run made the
  same way.

The scan records which theorems occur in the types and values the walk visits,
not which metaprogram built the proof, and it does not attribute theorems to the parts of a composed proof.
Paths, with the closing lemma among the theorems the walk records; the
attribution of a theorem to a proof step rests on the source the SPEC cites:

| Goal | Path | Closing lemma |
| --- | --- | --- |
| `c_guarded`, `c_rpow` | common field | `FieldCells.forall_formula` |
| `c_nested`, `c_root` | common field | `FieldCells.exists_formula` |
| `g_forall` (`Scan2`) | one selected-root coordinate | `FieldBuild.Result.checkForall_sound` |
| `g_exists` (`Scan2`) | one selected-root coordinate | `FieldBuild.Result.checkExists_sound` |
| `c_lowered` | rational lowering | `Hex.RCF.check_sound` (HexRCF) |
| `s_linear`, `s_cells` | registered constants, linear-atom split | `LinearAtoms.check_sound` |
| `s_square` | registered constants, polynomial cells | `PolynomialBuild.check_sound` |
| `s_direct`, `s_witness` | registered constants, direct containment | none: `norm_num` and `nlinarith` over `Registration.containment` |
| `s_reduced` | registered constants, reduced target (`reduceRational`) | none: direct containment over `Registration.containment` and `Hex.OrderedFn.Oracle.Contains.mul`; `FieldCells.forall_formula` appears in the proof of the rewrite `√2 * √2 - 2 = 0` |
| `s_relations` | registered constants, linear-atom split | `LinearAtoms.check_sound`; no `Relations` rewrite lemma appears |
| `f_separate` | separation of a closed comparison | `FieldCells.forall_formula`, with `Purify.Standard.lt_trans` |
