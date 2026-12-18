/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealRoots.IsolateSturm
public import HexRealRoots.IsolateDescartes
-- Kernel-reducible `Array`/`Vector` equality; see `HexBasic.ArrayDecEq`.
-- Drop once leanprover/lean4#14270 lands and the toolchain is bumped past it.
public import HexBasic.ArrayDecEq
import all HexRealRoots.Basic
import all HexRealRoots.Chain
import all HexRealRoots.Var
import all HexRealRoots.Prec
import all HexRealRoots.IsolateSturm
import all HexRealRoots.IsolateDescartes

open scoped Hex   -- kernel-reducible Array/Vector equality; see HexBasic.ArrayDecEq

public section

/-!
The top-level real-root isolation driver.

`ZPoly.isolateRealRoots?` is the Descartes engine `ZPoly.isolateDescartes?`. It emits
`RealRootIsolations p`: pairwise-disjoint, ordered, Sturm-count-certified
isolations, one per real root. The Sturm engine `ZPoly.isolateSturm?` has the
same output type and remains available for conformance and benchmarks.

The companion `HexRealRootsTheory` proves `ZPoly.isolateRealRoots? p ≠ none` for nonzero
squarefree `p` (`isolateRealRoots?_isSome`) from the Descartes engine's completeness
(`isolateDescartes?_isSome`, the two-circle theorem).
-/
namespace Hex

/-- Isolate the real roots of `p ∈ ℤ[x]` with the Descartes engine. The result
carries a full Sturm-count witness. Returns `none` on zero or non-squarefree
input; the companion proves it never does for nonzero squarefree `p`. -/
def ZPoly.isolateRealRoots? (p : ZPoly) : Option (RealRootIsolations p) :=
  ZPoly.isolateDescartes? p

/-! Sanity checks (kept light; conformance lives in the shared sub-project).
Polynomials are kept tiny so kernel reduction of `ZPoly.isolateRealRoots?` is fast; the
higher-degree fixtures live in the `#eval`-driven conformance suite. -/

-- The zero polynomial gives `none` and a nonzero constant `some` with no
-- isolations, exactly as the Descartes engine does.
example : ZPoly.isolateRealRoots? (DensePoly.ofCoeffs (#[] : Array Int)) = none := by decide
example : (ZPoly.isolateRealRoots? (DensePoly.ofCoeffs #[(7 : Int)])).isSome = true := by decide

-- The positive-degree fixtures route through the Descartes engine's rational
-- squarefree decision, which the kernel does not reduce across the module
-- boundary (it goes through `ceilSqrt`), so they are exercised by `#eval` in
-- the conformance suite rather than `decide` here. Representative results:
--   `ZPoly.isolateRealRoots? (x − 5)`        ⇒ `some`, 1 isolation
--   `ZPoly.isolateRealRoots? (x² − 1)`       ⇒ `some`, 2 isolations
--   `ZPoly.isolateRealRoots? (x² + 1)`       ⇒ `some`, 0 isolations
--   `ZPoly.isolateRealRoots? ((x−1)²(x+1))`  ⇒ `none` (not squarefree)

end Hex
