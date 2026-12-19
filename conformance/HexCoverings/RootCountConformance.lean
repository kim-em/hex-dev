/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

meta import HexCoverings
import HexCoverings

/-!
Oracle: none (core).
Mode: always (core).
Covered operations:
- Lifting over a prefix with more than one irrational coordinate: `specializationRootCount`,
  `prefixSign` and the tick of `prefixSignM`, `permanencesMinusVariations`, `refineRootsM`
  directly and through `rootsOver`.
Covered properties:
- The count of distinct real roots matches the roots `rootsOver` keeps, including a
  specialization whose principal subresultant coefficient vanishes exactly at the prefix, where
  `prefixSign` decides the zero by exact evaluation.
- `prefixSign` decides strict signs by interval evaluation, here in its first round.
- The level-2 stack of Collins' projection of Kahan's ellipse with free centre and free axis
  (`kahan-axis` in the HexCAD corpus) over its first irrational prefix of degrees 3 and 6:
  at least the two roots survive interval exclusion, and refinement leaves exactly them.
Covered edge cases:
- An exactly vanishing coefficient among the principal subresultant coefficients, and two
  vanishing coefficients between nonzero ones whose indices differ by three.
- A refinement round of `refineRootsM` that removes a candidate, with its tick; no
  candidates, and candidates that are all roots, with no round.
-/

namespace Hex.Coverings.RootCountConformance

open Hex Hex.RealFormula Hex.Coverings

private def X (i : Fin 3) : RealFormula.Poly 3 := MvPoly.X i
private def C (k : Int) : RealFormula.Poly 3 := MvPoly.C k

private def sqrt2 : RAN := (ZPoly.realAlgebraicRoots (DensePoly.ofList [-2, 0, 1]))[1]!
private def sqrt3 : RAN := (ZPoly.realAlgebraicRoots (DensePoly.ofList [-3, 0, 1]))[1]!

/-! # A vanishing principal subresultant coefficient -/

/-- `y³ + (x0² + x1² - 5) y + x0 x1` over `(x0, x1) = (√2, √3)`: the specialization is
`y³ + √6`, with one real root. The linear coefficient vanishes at the prefix, and with it the
principal subresultant coefficient of index 1 of the polynomial and its derivative. -/
private def cubic : RealFormula.Poly 3 :=
  X 2 * X 2 * X 2 + (X 0 * X 0 + X 1 * X 1 - C 5) * X 2 + X 0 * X 1

private def prefix2 : Array RAN := #[sqrt2, sqrt3]

-- The index-1 coefficient is zero at the prefix, which interval evaluation cannot decide, so
-- `prefixSign` falls back to exact evaluation.
-- Its ten interval rounds each tick, and the exact evaluation after them does not.
#guard prefixSign prefix2
  (Poly.pscAt (Poly.toDense 2 cubic) (Poly.toDense 2 (Poly.derivIn 2 cubic)) 1) == 0
#guard ((prefixSignM (m := StateM Nat) (modify (· + 1)) prefix2
  (Poly.pscAt (Poly.toDense 2 cubic) (Poly.toDense 2 (Poly.derivIn 2 cubic)) 1)).run 0).run ==
  (0, 10)

-- Signs decided by interval evaluation in the first round, at 32 bits, where each coordinate's
-- enclosure has radius at most `2⁻³²`: `5√2 - 7 = 1 / (5√2 + 7) > 1/15` and
-- `4√3 - 7 = -1 / (4√3 + 7) < -1/15`, so one tick each.
#guard prefixSign prefix2 (C 5 * X 0 - C 7) == 1 && prefixSign prefix2 (C 4 * X 1 - C 7) == -1
#guard ((prefixSignM (m := StateM Nat) (modify (· + 1)) prefix2 (C 5 * X 0 - C 7)).run 0).run ==
  (1, 1)
#guard ((prefixSignM (m := StateM Nat) (modify (· + 1)) prefix2 (C 4 * X 1 - C 7)).run 0).run ==
  (-1, 1)
-- The zero polynomial: no interval excludes zero, and exact evaluation gives `0`.
#guard prefixSign prefix2 (0 : RealFormula.Poly 3) == 0
#guard specializationRootCount prefix2 cubic (specialize prefix2 cubic) == 1
#guard (rootsOver prefix2 cubic).size == 1
#guard (rootsOver prefix2 cubic).all (·.sign == -1)

/-- `y⁴ ± x0 x1` over `(√2, √3)`: the principal subresultant coefficients of indices 2 and 1
vanish, so the last nonzero one, of index 0, follows the derivative's leading coefficient after
an index difference of three, which is odd. `y⁴ + √6` has no real root and `y⁴ - √6` has two. -/
private def quarticPlus : RealFormula.Poly 3 := X 2 * X 2 * X 2 * X 2 + X 0 * X 1
private def quarticMinus : RealFormula.Poly 3 := X 2 * X 2 * X 2 * X 2 - X 0 * X 1

#guard specializationRootCount prefix2 quarticPlus (specialize prefix2 quarticPlus) == 0
#guard (rootsOver prefix2 quarticPlus).size == 0
#guard specializationRootCount prefix2 quarticMinus (specialize prefix2 quarticMinus) == 2
#guard (rootsOver prefix2 quarticMinus).size == 2

/-! # A refinement round -/

/-- `y - 1/3` with the candidates `1/3` and `1/3 + 2⁻⁶⁰⁰`, of which one is a root: one round
of `refineRootsM` removes the other, after one tick. -/
private def third : RAN := RealAlgebraicNumber.ofRat (1 / 3)
private def nearThird : RAN := RealAlgebraicNumber.ofRat (1 / 3 + 1 / 2 ^ 600)

#guard
  let (left, ticks) := (refineRootsM (m := StateM Nat) (modify (· + 1)) #[-third, 1] 1 #[third, nearThird]).run 0
    |>.run
  left == #[third] && ticks == 1

/-- The real roots `-√2, √2` of `y² - 2`. -/
private def sqrt2Roots : Array RAN := ZPoly.realAlgebraicRoots (DensePoly.ofList [-2, 0, 1])

-- No candidates for `y² + 1`, which has no real root, and the candidates `±√2` for `y² - 2`,
-- all roots: as many candidates as the count, so `refineRootsM` returns them without a round
-- or a tick.
#guard ((refineRootsM (m := StateM Nat) (modify (· + 1)) #[1, 0, 1] 0 #[]).run 0).run == (#[], 0)
#guard ((refineRootsM (m := StateM Nat) (modify (· + 1)) #[-2, 0, 1] 2 sqrt2Roots).run 0).run ==
  (sqrt2Roots, 0)

/-! # Collins' `kahan-axis`, level 2 -/

/-- The smallest real roots of `x³ - 4x² + 32` and of
`64x⁶ + 384x⁵ + 784x⁴ + 576x³ + 60x² - 8x + 3`: the first prefix of degrees 3 and 6 that
lifting reaches at level 2 of Collins' projection of `kahan-axis`. -/
private def kahanPrefix : Array RAN :=
  #[(ZPoly.realAlgebraicRoots (DensePoly.ofList [32, 0, -4, 1]))[0]!,
    (ZPoly.realAlgebraicRoots (DensePoly.ofList [3, -8, 60, 576, 784, 384, 64]))[0]!]

/-- The level-2 factor of that projection of degree 2 in `x2`:
`16 - 16 x2² - x0² + 4 x0² x2² - 8 x0² x1 x2 + 4 x0² x1²`, that is `a x2² + b x2 + c` with
`a = 4 x0² - 16`, `b = -8 x0² x1`, `c = 16 - x0² + 4 x0² x1²` and discriminant
`b² - 4ac = 16 ((x0² - 4)(x0² - 16) + 16 x0² x1²)`. At the prefix, `x0 ∈ (-2.3, -2.2)` (the
cubic changes sign there, and its critical values, at `0` and `8/3`, are positive) and
`x1 ∈ (-1.7, -1.6)` (a Sturm count over the rationals gives the sextic one root there and none
below). So `x0² ∈ (4.84, 5.29)`, `a > 0`,
`|(x0² - 4)(x0² - 16)| < 1.29 · 11.16 < 15` and `16 x0² x1² > 16 · 4.84 · 2.56 > 198`: the
discriminant is positive and the specialization has two distinct real roots. Its eliminant has
degree 36. -/
private def kahanFactor : RealFormula.Poly 3 :=
  C 16 - C 16 * X 2 * X 2 - X 0 * X 0 + C 4 * X 0 * X 0 * X 2 * X 2
    - C 8 * X 0 * X 0 * X 1 * X 2 + C 4 * X 0 * X 0 * X 1 * X 1

#guard (eliminant kahanPrefix kahanFactor).map (·.natDegree) == some 36
-- Interval exclusion never removes a root, so at least the two roots survive it; refined to
-- the root count, exactly two remain.
#guard match eliminant kahanPrefix kahanFactor with
  | some e =>
    let cs := specialize kahanPrefix kahanFactor
    let left := (realRootsZ e).filter fun x => !excludesZero cs x 64 && !excludesZero cs x 512
    2 ≤ left.size && (Id.run (refineRootsM (pure ()) cs 2 left)).size == 2
  | none => false
#guard specializationRootCount kahanPrefix kahanFactor (specialize kahanPrefix kahanFactor) == 2
#guard (rootsOver kahanPrefix kahanFactor).size == 2

end Hex.Coverings.RootCountConformance
