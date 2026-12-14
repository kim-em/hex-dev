# hex-cad

Quantifier elimination over `ℝ` with quantifier alternation, and full
decompositions for exploring semialgebraic sets, by cylindrical algebraic
decomposition. Specified in [SPEC/Libraries/hex-cad.md](../SPEC/Libraries/hex-cad.md).
The library is Mathlib-free and incubating in the
[Hex monorepo](https://github.com/kim-em/hex-dev). It reuses the Collins
projection, lifting and exact sample evaluation of
[hex-coverings](../HexCoverings/README.md).

```lean
import HexCAD

open Hex Hex.RealFormula Hex.CAD

def x : RealFormula.Poly 2 := MvPoly.X 0
def y : RealFormula.Poly 2 := MvPoly.X 1

-- `∃ y. x² + y² < 1` is `-1 < x < 1`.
#guard match qe (.quant .existsReal (.matrix (.atom ⟨x * x + y * y - 1, .lt⟩)) : Prenex 1) with
  | .ok r => [(-2 : Rat), -1, 0, 1].map (fun q => r.formula.evalRat fun _ => q)
      == [false, false, true, false]
  | .error _ => false
```

## Pipeline

- `Projection.build` files the normalized irreducible factors of the matrix
  by main variable and projects each level with `Coverings.project`
  (Collins' operator). The augmented variant closes the free levels under
  derivatives. McCallum's and Lazard's smaller operators are optional; `qe`
  falls back to Collins when a level is not a squarefree basis or, under
  McCallum's, a factor is nullified. Lazard's lifts over a nullified factor
  by its Lazard evaluation (`lazardEval`).
- `liftStack` builds the stacks over the base phase and each sample, sampling
  sectors at simplest rationals and sections at canonical roots, records
  the factor signs of each cell (zeros from the stack, other signs by
  interval evaluation), reads atom signs off them, and folds
  `∃`/`∀` over the bound levels. Partial mode (the default) skips cells
  whose truth value is already fixed and stops a fold once decided.
- `solution` describes the true free cells by sign conditions on the
  free-level projection factors (Brown's construction), retrying with the
  augmented projection when the plain one is not projection-definable.
- `qe`, `truthValue` and `decompose` are the entry points.
- `qeRunM`, `Projection.buildM` and `liftStack` take an explicit
  `tick : m Unit`, run before every projection level, factorization,
  determinant minor and lifted cell. The `cad` tactic passes
  `Core.checkSystem`; the pure functions are the `Id` instances at `pure ()`.

Everything here is untrusted producer code; certificates are specified in
the SPEC.

## Verification

```sh
lake build HexCAD HexCAD.Conformance hexcad_emit_fixtures hexcad_bench
.lake/build/bin/hexcad_emit_fixtures > /tmp/cad.jsonl
python3 scripts/oracle/cad_z3.py /tmp/cad.jsonl
.lake/build/bin/hexcad_bench verify
```
