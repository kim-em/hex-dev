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
  its two roots, located in hand-derived brackets, survive interval exclusion, and refinement
  leaves exactly them.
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

/-- Whether `prefixSign` gives `q` the sign `sign` at `prefix2`, and `prefixSignM` the same sign
after `ticks` ticks. -/
private def signsAt (q : RealFormula.Poly 3) (sign : Int) (ticks : Nat) : Bool :=
  prefixSign prefix2 q == sign &&
    ((prefixSignM (m := StateM Nat) (modify (· + 1)) prefix2 q).run 0).run == (sign, ticks)

-- The index-1 coefficient is zero at the prefix, which interval evaluation cannot decide, so
-- `prefixSign` falls back to exact evaluation (`Sample.signM`) after its ten interval rounds,
-- each with a tick. Over the two irrational coordinates the exact evaluation ticks before each
-- canonical power, product, scaling and sum of its three terms (`x0²`, `x1²` and a constant,
-- the coefficient being a multiple of `x0² + x1² - 5`) and once for the sign, and each of these
-- operations ticks inside through `RealAlgebraicNumber.natPowM`, `mulM` and `addM`: `1318` ticks
-- in all. The zero polynomial has no terms: one tick, `11` in all.
#guard signsAt (Poly.pscAt (Poly.toDense 2 cubic) (Poly.toDense 2 (Poly.derivIn 2 cubic)) 1) 0 1318
#guard signsAt 0 0 11

-- Signs decided by interval evaluation in the first round, at 32 bits, where each coordinate's
-- enclosure has radius at most `2⁻³²`: `5√2 - 7 = 1 / (5√2 + 7) > 1/15` and
-- `4√3 - 7 = -1 / (4√3 + 7) < -1/15`, so one tick each.
#guard signsAt (C 5 * X 0 - C 7) 1 1
#guard signsAt (C 4 * X 1 - C 7) (-1) 1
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

/-- The coefficients of `y² - 2`, constant first. -/
private def sqrt2Coeffs : List Int := [-2, 0, 1]
/-- Its real roots `-√2, √2`. -/
private def sqrt2Roots : Array RAN := ZPoly.realAlgebraicRoots (DensePoly.ofList sqrt2Coeffs)

-- No candidates for `y² + 1`, which has no real root, and the candidates `±√2` for `y² - 2`,
-- all roots: as many candidates as the count, so `refineRootsM` returns them without a round
-- or a tick.
#guard ((refineRootsM (m := StateM Nat) (modify (· + 1)) #[1, 0, 1] 0 #[]).run 0).run == (#[], 0)
#guard ((refineRootsM (m := StateM Nat) (modify (· + 1))
    (sqrt2Coeffs.map fun (a : Int) => RealAlgebraicNumber.ofRat (a : Rat)).toArray 2
    sqrt2Roots).run 0).run ==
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
degree 36.

Both roots are negative, since `b > 0` and `c > 0`, and they are separated by hand: with
`a ∈ (3.36, 5.16)`, `b ∈ (61.9, 72)` and `c ∈ (60.2, 72.4)`, the quadratic is positive at
`-1/2` and `-30` and negative at `-2` and `-10`, so it has one root in `(-2, -1/2)` and one in
`(-30, -10)`. Each is a root of the eliminant, so a root of the eliminant that is alone in its
bracket is that root of the specialization. -/
private def kahanFactor : RealFormula.Poly 3 :=
  C 16 - C 16 * X 2 * X 2 - X 0 * X 0 + C 4 * X 0 * X 0 * X 2 * X 2
    - C 8 * X 0 * X 0 * X 1 * X 2 + C 4 * X 0 * X 0 * X 1 * X 1

#guard (eliminant kahanPrefix kahanFactor).map (·.natDegree) == some 36
/-- The rational `a` as a real algebraic number. -/
private def q (a : Rat) : RAN := RealAlgebraicNumber.ofRat a

-- The two roots, identified among the real roots of the eliminant by their brackets, survive
-- interval exclusion, and refinement to the root count leaves exactly them.
#guard match eliminant kahanPrefix kahanFactor with
  | some e =>
    let rs := realRootsZ e
    let cs := specialize kahanPrefix kahanFactor
    let left := rs.filter fun x => !excludesZero cs x 64 && !excludesZero cs x 512
    match rs.filter (fun x => q (-30) < x && x < q (-10)),
        rs.filter (fun x => q (-2) < x && x < q (-1 / 2)) with
    | #[far], #[near] =>
      left.contains far && left.contains near &&
        Id.run (refineRootsM (pure ()) cs 2 left) == #[far, near]
    | _, _ => false
  | none => false
#guard specializationRootCount kahanPrefix kahanFactor (specialize kahanPrefix kahanFactor) == 2
#guard (rootsOver kahanPrefix kahanFactor).size == 2

end Hex.Coverings.RootCountConformance
