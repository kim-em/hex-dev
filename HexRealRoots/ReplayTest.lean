/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

-- PLAIN `public import` only: NO `import all`. This module is the regression
-- lock for the `@[expose]` kernel-replay closure. Every `decide` below must
-- reduce in the kernel through the exposed bodies of `sturmChain`, `ZPoly.sturmCount`,
-- `ZPoly.rootCount`, `hasSquarefreeSturmChain`, `SturmChainCert`, and `orderedAdjacent`
-- alone. If a future edit drops an `@[expose]` (or reintroduces a `private` in
-- the closure), one of these `decide`s stops reducing and this module fails —
-- surfacing the regression that a downstream `module` consumer would hit.
public import HexRealRoots.Cert

/-!
Regression lock for the kernel-replay exposure.

The `isolate_roots` term elaborator in `HexRealRootsTheory` reifies a Sturm
chain as a literal and discharges its certificates by `decide` against the
exposed closure, with a plain `import` (no `import all`). This module reproduces
that reduction discipline on small literal data, so the exposure cannot silently
regress.
-/
namespace Hex.ReplayTest

/-- The squarefree Sturm certificate reduces through the exposed closure. -/
example : ZPoly.hasSquarefreeSturmChain (DensePoly.ofCoeffs #[(-1 : Int), 0, 1]) := by
  decide

/-- A `ZPoly.sturmCount` value: `x² − 1` has one root in `(0, 2]` (the root at `1`).
Reduces without `import all`, unlike the same check stated in `Var.lean`. -/
example : ZPoly.sturmCount (DensePoly.ofCoeffs #[(-1 : Int), 0, 1])
    (DyadicInterval.mk (Dyadic.ofInt 0) (Dyadic.ofInt 2) (by decide)) = 1 := by
  decide

/-- A `ZPoly.rootCount` value: `x² − 1` has two real roots. -/
example : ZPoly.rootCount (DensePoly.ofCoeffs #[(-1 : Int), 0, 1]) = 2 := by
  decide

/-- A `SturmChainCert` instance: the literal chain `[x² − 1, x, 1]` is certified
as *the* Sturm chain of `x² − 1`, by coefficient-level checks that kernel-reduce
(no structural `Array` equality). -/
example : SturmChainCert (DensePoly.ofCoeffs #[(-1 : Int), 0, 1])
    #[DensePoly.ofCoeffs #[(-1 : Int), 0, 1],
      DensePoly.ofCoeffs #[(0 : Int), 1],
      DensePoly.ofCoeffs #[(1 : Int)]] := by
  decide

/-- An `orderedAdjacent` check on literal isolation data: the two isolations of
`x² − 1`, `(−2, 0]` and `(0, 2]`, are adjacent-ordered (`0 ≤ 0`). The `count_one`
witnesses also reduce through the exposed `ZPoly.sturmCount`. -/
example : orderedAdjacent (p := DensePoly.ofCoeffs #[(-1 : Int), 0, 1])
    #[⟨DyadicInterval.mk (Dyadic.ofInt (-2)) (Dyadic.ofInt 0) (by decide), by decide⟩,
      ⟨DyadicInterval.mk (Dyadic.ofInt 0) (Dyadic.ofInt 2) (by decide), by decide⟩] = true := by
  decide

/-- A degree-1024 polynomial, `∑_{i ≤ 1024} ((i mod 7) − 3) xⁱ`, built from a list so
that the kernel constructs it in linear time. Certificates evaluate
`ZPoly.evalDyadic` by kernel reduction, so it must take one Horner step per
coefficient there. The checks below run under a fixed kernel heartbeat budget,
several times what the list folds need; an `Array.foldr` traversal, which the
kernel unfolds with quadratic cost, exceeds it, and a deeply nested accumulator
fails with `(kernel) deep recursion detected`. -/
def evalPoly : ZPoly :=
  DensePoly.ofCoeffs ((List.range 1025).map fun i => ((i % 7 : Nat) : Int) - 3).toArray

-- Integer points take the unnormalized numerator fold: `p(1) = −6`, `p(−1) = −2`.
set_option maxHeartbeats 8000 in
example : (ZPoly.evalDyadic evalPoly 1 == Dyadic.ofInt (-6)) = true := by decide +kernel
set_option maxHeartbeats 8000 in
example : (ZPoly.evalDyadic evalPoly (-1) == Dyadic.ofInt (-2)) = true := by decide +kernel

-- Fractional points take the normalized dyadic fold: `p(1/2) < 0`.
set_option maxHeartbeats 8000 in
example : dyadicSign (ZPoly.evalDyadic evalPoly ((Dyadic.ofInt 1) >>> (1 : Int))) = -1 := by
  decide +kernel

end Hex.ReplayTest
