/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.AlgebraicReencode
public meta import HexRealClosure.AlgebraicReencode

public section

/-!
# Algebraic re-encoding conformance checks

Checks that re-encoding the root of `(X² - 2)(X - 3)` on `(1, 2)` by its factor `X² - 2`
preserves element signs and repacks elements and polynomials in the re-encoded context.

- **Oracle:** none (expected values are hand-computed signs and reductions modulo `X² - 2` at
  `√2`)
- **Mode:** always
- **Covered operations:**
  - `buildReencoding`
  - `Context.reencode`
  - `Element.reencode`
  - `Element.reencodePoly`
  - `Element.restore?`
- **Covered properties:**
  - re-encoding preserves the sign of `x` and `x - 3`
  - the re-encoded `x` satisfies `x² - 2 = 0` and the re-encoded `x - 3` is invertible
  - the re-encoded context's defining polynomial is the selected factor
  - `x²`, `x³` and `x⁴` reduce to `2`, `2x` and `4` after re-encoding
  - re-encoding a polynomial maps each coefficient and sends the zero element to zero
- **Covered edge cases:**
  - an element equal to zero in the source context (`x² - 2`)
  - a non-monic factor (`2(X² - 2)`), under which a restored `x⁴` is left unreduced
-/

namespace Hex.RealClosure.Algebraic.ReencodeTests

private def x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
private def factor : DensePoly Rat := DensePoly.ofCoeffs #[-2, 0, 1]
private def source : DensePoly Rat := factor * (x - DensePoly.C 3)

/-- Splitting a reducible definition retains the selected square-root value,
and dependent coefficients are repacked in the new immutable context. -/
private def splitSample : Option (Array Int) := do
  let d ← SignDet.Descriptor.validate Sturm.orderSign (7 : Nat)
    { context := 7, head := source, lower := .finite 1, upper := .finite 2,
      indices := [], signs := [] }
  let context := Context.adjoin d (fun q => q.den == 1)
  let candidate ← (context.root.buildReencoding factor (.finite 1) (.finite 2)).toOption
  let r ← candidate
  let nonmonicCandidate ← (context.root.buildReencoding (DensePoly.scale 2 factor)
    (.finite 1) (.finite 2)).toOption
  let nonmonic ← nonmonicCandidate
  let restored ← Element.restore? (context := context) (DensePoly.natPow x 4) 1
  let a := Element.ofPoly (context := context) x
  let b := Element.ofPoly (context := context) (x - DensePoly.C 3)
  let newer := context.reencode r
  let square := Element.ofPoly (context := context) (x * x)
  let cube := Element.ofPoly (context := context) (DensePoly.natPow x 3)
  let zero := Element.ofPoly (context := context) (x * x - 2)
  let mapped := Element.reencodePoly r (DensePoly.ofCoeffs #[a, zero, b])
  return #[a.sign, (a.reencode r).sign, b.sign, (b.reencode r).sign,
    ((a.reencode r) * (a.reencode r) - 2).sign,
    ((b.reencode r) * (b.reencode r)⁻¹ - 1).sign,
    (mapped.coeff 0).sign, (mapped.coeff 2).sign,
    (Element.ofPoly (context := newer) x).sign,
    if newer.root.raw.head == factor then 1 else 0,
    if square.polynomial.toArray == #[0, 0, 1] then 1 else 0,
    if (square.reencode r).polynomial.toArray == #[2] then 1 else 0,
    if cube.polynomial.toArray != #[0, 2] then 1 else 0,
    if (cube.reencode r).polynomial.toArray == #[0, 2] then 1 else 0,
    if zero == 0 && mapped.coeff 1 == 0 && mapped.coeff 3 == 0 then 1 else 0,
    if restored.polynomial.toArray == #[0, 0, 0, 0, 1] then 1 else 0,
    if (restored.reencode r).polynomial.toArray == #[4] then 1 else 0,
    if (restored.reencode nonmonic).polynomial.toArray == #[0, 0, 0, 0, 1] then 1 else 0]

#guard splitSample == some #[1, 1, -1, -1, 0, 0, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

end Hex.RealClosure.Algebraic.ReencodeTests
