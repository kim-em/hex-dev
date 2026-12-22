# hex-cad-theory

Soundness of the quantifier-elimination certificates of
[hex-cad](../../HexCAD/SPEC/hex-cad.md), and the `cad` tactic that replays them.
The argument and its plan (T1 to T9) are in hex-cad § Certificates for
quantifier elimination, § Theory plan and § Projection variants. This file
fixes the theorem surface. `HexCADTheory` owns no elimination, export or
runtime checker.

## Dependencies

`HexCAD`, `HexCoveringsTheory` and `HexRealFormulaTheory`, plus Mathlib and
Tau Ceti. It reuses the per-level glue of
[hex-coverings-theory](../../HexCoveringsTheory/SPEC/hex-coverings-theory.md)
(`PathGood`, `child_valid`, `child_nonempty`, `exists_assigned`, McCallum's
lifting) rather than restating it. Emitted theorems may depend only on
`propext`, `Classical.choice` and `Quot.sound`.

## Headline correctness theorem

`checkQE_formula` (`Formula.lean`, T6) is the headline theorem. A
certificate that `checkQE` accepts for the prefix view of `φ : Prenex n`
and an answer `ψ : QF n`, under any projection operator, gives

- `ψ.formula.IsQF`: the answer denotes a quantifier-free formula of
  `Language.ring.sum Language.order`;
- `∀ v : Fin n → ℝ, φ.formula.Realize v ↔ ψ.formula.Realize v`: the
  answer is equivalent to the prenex formula at every assignment of its
  free variables.

So every answer a checked certificate supports is a quantifier
elimination in the sense of Tau Ceti's `exists_isQF_realize_iff`.

## Checker soundness

Namespace `HexCADTheory`. A `Statement` `S` carries the number `S.n` of free
coordinates, the prefix
`S.qs`, the matrix `S.φ`, the answer `S.ψ` and the projection operator.
Its arity is `S.arity = S.n + S.qs.length`. `Holds` folds the prefix over
the bound coordinates.

```lean
theorem checkQE_sound {S : Statement} {cert : QECert} (h : checkQE S cert = true)
    (x : Fin S.n → ℝ) : Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x

theorem checkQE_sound_prenex {n : ℕ} {φ : Prenex n} {ψ : QF n} {op : Hex.CAD.Operator}
    {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, op⟩ cert = true)
    (ρ : Fin n → ℝ) : φ.toProp ρ ↔ ψ.toProp ρ

theorem checkQE_formula {φ : Prenex n} {ψ : QF n} {op : Hex.CAD.Operator} {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, op⟩ cert =
      true) :
    ψ.formula.IsQF ∧ ∀ v : Fin n → ℝ, φ.formula.Realize v ↔ ψ.formula.Realize v
```

- **`checkQE_sound`** (`Lazard.lean`) holds for every operator that
  `checkQE` accepts: Collins', McCallum's and Lazard's.
- **`checkQE_sound_prenex`** (`Lazard.lean`) restates it for a prenex
  formula and its answer through `Prenex.toProp` (`toProp_iff_holds`) and
  `QF.toProp` (`QF.kernel_correct`), under any operator. It is the form the
  `cad` tactic applies.
- **`Prenex.formula`, `QF.formula` and their `realize_formula`** (`Formula.lean`,
  T1) translate the Hex formula languages into Mathlib's first-order
  formulas over `Language.ring.sum Language.order`, with `Formula.Realize`
  equivalent to `toProp` at every valuation.
- **`checkQE_formula`** and **`exists_isQF_realize_iff_of_checkQE`**
  (`Formula.lean`, T6) state the result in the shape of Tau Ceti's
  `exists_isQF_realize_iff`.

`checkQE_sound_of` (`Cert.lean`) is generic in the operator: it handles
arity `0` directly and otherwise applies the induction on fuel
`checkCover_sound` at the root. Both take a `LevelSound op Good`: an
invariant `Good path σ k` of the checker's path `path`, which records each
level's family and each child's subfamily, whose members are the path factors,
and the semantic path `σ`, which has the same cells read for the family whose
root counts each cover checks (`fibreFamily`). The two paths coincide except
under Lazard's operator, where `σ` carries the Lazard evaluations of
nullified members. `Good` has three properties: it implies `SemGood`, it
holds on the empty paths, and over a nonempty base, a checked projection
of a family of the level's arity, together with checked fibre evidence
(`fibreFamily`) and a parent sample valid for the semantic path
(`ParentOK`), gives the stacks the operator admits (`RootStack`) and
carries `Good` to each valid child. `LevelSound` states these obligations
(`LevelSound.step` gives the exact hypotheses). At the root the parent
sample is absent and the fibre evidence must be empty; below the root,
Collins' operator also requires empty fibre evidence, while McCallum's and
Lazard's require one entry per member. The three
operators instantiate it:

- Collins' operator: `levelSound_collins` (`Cert.lean`, T2 to T5) with
  `σ = path` and `PathGood`.
- McCallum's: `levelSound_mcCallum` (`McCallum.lean`, T8) with `σ = path`
  and `HexCoveringsTheory.McGood`.
- Lazard's: `levelSound_lazard` (`Lazard.lean`, T9) with `LzGood`. Below the
  root its root counts are read for the Lazard evaluations of nullified
  members. The exponents replayed at the parent sample are the removed
  exponents at every point of the base, so at each base point the
  specialization of the replayed divided derivative is the Lazard
  evaluation there (`lazardOf_sound`, `LazardEval.lean`; `lazardFibre_eq`).
  Cells valid for those evaluations are cells of the Lazard stack
  (`HexCADTheory.LazardDelineation.isStackCell`, `LazardStack.lean`).

`sampleIn_of_linked` (`Link.lean`) places a point's literal sample in its
path's cell when the path has length `k`, the point's counts were checked,
its parent sample is valid for the path (`ParentOK`), and its link to that
parent is accepted.

## Tactic

`cad` (`Tactic.lean`) proves a first-order goal over `ℝ` with alternating
quantifiers. The real variables of the local context are its parameters. It
handles goals `P ↔ R` with `R` quantifier-free, other goals with answer
`True`, and hypotheses, as specified in hex-cad § Certificates for
quantifier elimination. It runs `Hex.CAD.Cert.proveEIO` under Lazard's
operator by default (`cad (operator := .mcCallum)` or `.collins` chooses
another), falling back to Collins', has the kernel evaluate `checkQE` under
the certificate's operator, and concludes with `checkQE_sound_prenex`, so
`Tactic.lean` imports `Lazard.lean`. Its contract conformance module is
`conformance/HexCADTheory/Conformance.lean` (in `HexConformance`), which also applies
`checkQE_sound`, `checkQE_formula` and `exists_isQF_realize_iff_of_checkQE` to the certificates
`cad` checks, and guards the axioms of every theorem above.

`conformance/HexCADTheory/Replay.lean` (lean_lib `HexCADTheoryReplay`, in
CI) replays exported certificates of corpus cases in the kernel under each
operator, independently of the tactic's operator choice. Kahan's ellipse
problem is the manual target `HexCADTheoryKahan`, outside CI. The
proof-probe root `bench/HexCADTheory/ProofProbe` (lean_lib
`HexCADTheoryProofProbe`, built in CI) runs `cad` on representative goals
under each operator.

## Deferred

Absent from Lean and tracked by #11096:

- **T7.** A decomposition certificate and its soundness: a checked full
  decomposition is an `IsCAD` adapted to the input family, which is the
  specification of `decompose` against Tau Ceti's
  `exists_isCAD_signInvariant`.
