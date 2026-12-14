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
(`PathGood`, `child_good`, `child_nonempty`, `exists_assigned`, McCallum's
lifting) rather than restating it. Emitted theorems may depend only on
`propext`, `Classical.choice` and `Quot.sound`.

## Checker soundness

Namespace `HexCADTheory`. A `Statement` `S` carries the arity, the prefix
`S.qs`, the matrix `S.φ`, the answer `S.ψ` and the projection operator.
`Holds` folds the prefix over the bound coordinates.

```lean
theorem checkQE_sound {S : Statement} {cert : QECert} (h : checkQE S cert = true)
    (x : Fin S.n → ℝ) : Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x

theorem checkQE_sound_prenex {n : ℕ} {φ : Prenex n} {ψ : QF n} {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, .collins⟩
      cert = true)
    (ρ : Fin n → ℝ) : φ.toProp ρ ↔ ψ.toProp ρ

theorem checkQE_formula {φ : Prenex n} {ψ : QF n} {op : Hex.CAD.Operator} {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody, op⟩
      cert = true) :
    ψ.formula.IsQF ∧ ∀ v : Fin n → ℝ, φ.formula.Realize v ↔ ψ.formula.Realize v
```

- **`checkQE_sound`** (`McCallum.lean`) holds for every operator that
  `checkQE` accepts.
- **`checkQE_sound_prenex`** (`Cert.lean`) is the Collins form that the `cad`
  tactic replays. `Tactic.lean` does not import the McCallum proof.
- **`Prenex.formula`, `QF.formula` and their `realize_formula`** (`Formula.lean`,
  T1) translate the Hex formula languages into Mathlib's first-order
  formulas over `Language.ring.sum Language.order`, with `Formula.Realize`
  equivalent to `toProp` at every valuation.
- **`checkQE_formula`** and **`exists_isQF_realize_iff_of_checkQE`**
  (`Formula.lean`, T6) state the result in the shape of Tau Ceti's
  `exists_isQF_realize_iff`.

The induction `checkQE_sound_of` (`Cert.lean`) is generic in the operator.
It takes a `LevelSound op Good`, which is a path invariant `Good` with three
properties: it implies `PathGood`, it holds on the empty path, and over a
nonempty base, a checked projection of a family of the level's arity,
together with fibre evidence over a valid parent sample (`ParentOK`), gives
the delineations the operator admits and carries `Good` to each valid
child (`LevelSound.step` states the exact hypotheses). Collins' operator gives `levelSound_collins` with
`PathGood`. McCallum's gives `levelSound_mcCallum` with `McGood`
(`McCallum.lean`, T8). `sampleIn_of_linked` (`Link.lean`) places a point's literal sample in its
path's cell when the path has length `k`, the point's counts were checked,
its parent sample is valid for the path (`ParentOK`), and its link to that
parent is accepted.

## Tactic

`cad` (`Tactic.lean`) proves a first-order goal over `ℝ` with alternating
quantifiers. The real variables of the local context are its parameters. It
handles goals `P ↔ R` with `R` quantifier-free, other goals with answer
`True`, and hypotheses, as specified in hex-cad § Certificates for
quantifier elimination. `TacticTests.lean` holds its examples. Kahan's
ellipse problem is the manual target `HexCADTheoryKahan`, outside CI.

## Deferred

These are absent from Lean and tracked by #11096:

- **T7.** A decomposition certificate and its soundness: a checked full
  decomposition is an `IsCAD` adapted to the input family, which is the
  specification of `decompose` against Tau Ceti's
  `exists_isCAD_signInvariant`.
- **T9.** Lazard soundness, `checkQE_sound` for `.lazard`. Until it is
  proved, `checkQE` refuses Lazard certificates. `LazardStack.lean` holds the
  stack lemmas proved so far.
