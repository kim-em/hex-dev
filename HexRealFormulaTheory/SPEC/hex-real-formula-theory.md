# hex-real-formula-theory (depends on hex-real-formula + Mathlib)

The Mathlib-facing companion of `HexRealFormula`. It gives the shared
polynomial formula language its semantics over `ℝ`, proves that the
executable structural operations, kernel decoding and exact rational
evaluation preserve that semantics, and provides the proof-producing reifier
from Lean propositions about real numbers to formulas.

The data types, operations, reifier contract and API are specified in
[hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md).

## Main correspondence theorems

All in namespace `Hex.RealFormula`. The formula theorems hold at every
real valuation of the free coordinates (the rational evaluators at every
rational valuation, cast to `ℝ`). `Kernel.evalPoly_denote` assumes that the
valuation and exponent vectors have the declared arity, and
`Cmp.clear_correct` is a scalar lemma: comparisons are unchanged by a positive
denominator.

| Theorem | Module |
| --- | --- |
| `QF.nnf_correct`, `QF.rename_correct`, `QF.lift_correct`, `Poly.rename_correct`, `Prenex.rename_correct` | `HexRealFormulaTheory.Semantics` |
| `QF.drop_correct`, `QF.moveLast_correct`, `Prenex.swap_correct`, `Poly.reorder_correct` | `HexRealFormulaTheory.Variables` |
| `QF.evalRat_correct`, `QF.evalRat_closed`, `QF.kernel_correct`, `Kernel.Body.evalRat_correct`, `Kernel.Body.decode_correct`, `Kernel.evalPoly_denote` | `HexRealFormulaTheory.Evaluation` |
| `Scoped.toPrenex_correct` | `HexRealFormulaTheory.Normalization` |
| `Poly.project_correct`, `Cmp.clear_correct`, `Scoped.imp_correct`, `Scoped.iff_correct`, `Scoped.toQF?_correct` | `HexRealFormulaTheory.ReifyProof` |

## Headline correctness theorems

- `Scoped.toPrenex_correct`: prenex conversion of the reifier's scoped tree
  preserves `toProp` at every free valuation.
- `QF.evalRat_correct`: `evalRat φ q = true ↔ φ.toProp (fun i => (q i : ℝ))`.
  `QF.evalRat_closed` states that for `QF 0` the Boolean value of `evalRat`
  agrees with the real semantics.
- `QF.kernel_correct`: the kernel list encoding has the same interpretation.

There is no theorem about the reifier's metaprogram. When `Reify.reify`
returns, it gives either a diagnostic or a proof term of
`∀ ρ, formula.toProp ρ ↔ source ρ`, where `source` carries any selected
hypotheses as antecedents; the consumer's theorem is kernel-checked with it.
