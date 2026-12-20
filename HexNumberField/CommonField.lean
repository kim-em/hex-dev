/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import HexNumberField.Roots
public import HexNumberField.IntegerRoots
public section

/-! Convert canonical numbers to one chosen or computed common number field. -/
namespace Hex.QAdjoin

/-- Consecutive powers used by coordinate recovery. Certification cannot fail. -/
@[expose] def powerTable (a : AlgebraicNumber) : Array AlgebraicNumber :=
  (AlgebraicPoly.Common.powers? a (2 * a.p.natDegree - 2)).getD
    (Hex.panicWith #[] "QAdjoin: power table certification failed")

/-- Express `b` in the power basis of `a`, or return `none` when `b ∉ ℚ(a)`.
This does not enlarge the chosen field. A real generator rejects nonreal
values before coordinate recovery. -/
@[expose] def ofAlgebraic? (a b : AlgebraicNumber) : Option (QAdjoin a) :=
  if a.isReal && !b.isReal then none
  else AlgebraicPoly.Common.coordinates? a b (powerTable a)

/-- Convert a collection to one chosen field, sharing its power table.
The output preserves input order and records nonmembership separately for each entry. -/
@[expose] def ofAlgebraics? (a : AlgebraicNumber) (bs : Array AlgebraicNumber) :
    Array (Option (QAdjoin a)) :=
  let powers := powerTable a
  bs.map fun b => if a.isReal && !b.isReal then none
    else AlgebraicPoly.Common.coordinates? a b powers

/-- One primitive generator and the input values in its rational power basis.
The public `entries` name describes arbitrary input collections independently of
`AlgebraicPoly.Common.Presentation`, whose `coefficients` field serves polynomial construction. -/
structure Presentation where
  generator : AlgebraicNumber
  entries : Array (QAdjoin generator)

/-- Internal check of proposed coordinates against both selected canonical values. -/
@[expose] def checkPair? (theta alpha gamma : AlgebraicNumber)
    (coordinates : QAdjoin gamma × QAdjoin gamma) :
    Option (QAdjoin gamma × QAdjoin gamma) := do
  let thetaRecovered ← @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
    coordinates.1 gamma.rep gamma.rep_mk
  let alphaRecovered ← @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
    coordinates.2 gamma.rep gamma.rep_mk
  if thetaRecovered == theta && alphaRecovered == alpha then
    some coordinates
  else none

/-- Recover both inputs in a primitive presentation arising from a nonzero
integer shift. The polynomial gcd gives candidate coordinates; canonical
algebraic equality checks the chosen embeddings. -/
@[expose] def recoverShift? (theta alpha gamma : AlgebraicNumber) (shift : Int) :
    Option (QAdjoin gamma × QAdjoin gamma) := do
  if shift = 0 then none else
  letI : ZPoly.CheckedIrreducible gamma.p := gamma.checked
  let generator : QAdjoin gamma := gamma.toQAdjoin
  let affine : DensePoly (QAdjoin gamma) :=
    DensePoly.ofList [generator, (-(shift : Rat)) • (1 : QAdjoin gamma)]
  let thetaRelation := DensePoly.composeImpl
    (DensePoly.ofCoeffs <| theta.p.toArray.map fun (c : Int) =>
      (c : Rat) • (1 : QAdjoin gamma)) affine
  let alphaRelation : DensePoly (QAdjoin gamma) :=
    DensePoly.ofCoeffs <| alpha.p.toArray.map fun (c : Int) =>
      (c : Rat) • (1 : QAdjoin gamma)
  let common := DensePoly.gcd thetaRelation alphaRelation
  if common.natDegree = 1 && common.leadingCoeff != 0 then do
    let alphaCoordinate := -(common.coeff 0) / common.leadingCoeff
    let thetaCoordinate := generator - (shift : Rat) • alphaCoordinate
    checkPair? theta alpha gamma (thetaCoordinate, alphaCoordinate)
  else none

/-- Internal packaging of a checked pair at one proposed generator. -/
@[expose] def presentShift? (theta alpha gamma : AlgebraicNumber) (shift : Int) :
    Option Presentation := do
  let coordinates ← recoverShift? theta alpha gamma shift
  some ⟨gamma, #[coordinates.1, coordinates.2]⟩

/-- When shift one has the full product degree, recover and check both input
coordinates through its primitive generator. -/
@[expose] def fastPair? (theta alpha : AlgebraicNumber) : Option Presentation := do
  let gamma ← AlgebraicPoly.Common.shift? theta alpha 1
  if gamma.p.natDegree = theta.p.natDegree * alpha.p.natDegree then
    presentShift? theta alpha gamma 1
  else none

/-- The value `x ∈ ℚ(g)` in a larger field `ℚ(h)`, given the coordinates `c` of `g` in
`ℚ(h)`: the coordinates of `x` evaluated at `c` by Horner's rule. -/
@[expose] def embed {g h : AlgebraicNumber} (c : QAdjoin h) (x : QAdjoin g) : QAdjoin h :=
  x.coeffs.toArray.foldr (fun (q : Rat) acc => acc * c + q • (1 : QAdjoin h)) 0

/-- Extend a presentation of the inputs `seen` by the input `b`. An input equal to one in `seen`
reuses its coordinates; the generator and the rationals have their coordinates directly;
otherwise `fastPair?` adjoins `b`, and the earlier coordinates are embedded in the new field. -/
@[expose] def foldStep (seen : List AlgebraicNumber) (p : Presentation) (b : AlgebraicNumber) :
    Option Presentation :=
  match seen.idxOf? b with
  | some i => some ⟨p.generator, p.entries.push (p.entries[i]?.getD 0)⟩
  | none =>
    if b == p.generator then some ⟨p.generator, p.entries.push p.generator.toQAdjoin⟩
    else if b.p.natDegree = 1 then
      let value : Rat := -(b.p.coeff 0 : Rat) / (b.p.coeff 1 : Rat)
      some ⟨p.generator, p.entries.push (value • (1 : QAdjoin p.generator))⟩
    else do
      let q ← fastPair? p.generator b
      let c := q.entries[0]?.getD 0
      some ⟨q.generator, (p.entries.map (embed c)).push (q.entries[1]?.getD 0)⟩

/-- Whether `p` presents `bs` in order, with a real generator when every input is real. -/
@[expose] def presents (bs : Array AlgebraicNumber) (p : Presentation) : Bool :=
  p.entries.size == bs.size &&
    (List.range bs.size).all (fun i => (p.entries[i]?.getD 0).toAlgebraicNumber == bs[i]!) &&
    (p.generator.isReal || !bs.all (·.isReal))

/-- Start from the first irrational input and take the inputs in order by `foldStep`, then
check the result by `presents`. Each new irrational input must have its full degree over the
field so far, with shift one; for square roots this holds when the radicands are independent
modulo squares. Returns `none` when a step fails or every input is rational. -/
@[expose] def foldPairs? (bs : Array AlgebraicNumber) : Option Presentation := do
  let g ← bs.find? fun b => 1 < b.p.natDegree
  let (_, p) ← bs.toList.foldlM
    (fun (acc : List AlgebraicNumber × Presentation) b => do
      let p ← foldStep acc.1 acc.2 b
      some (acc.1 ++ [b], p))
    ([], (⟨g, #[]⟩ : Presentation))
  if presents bs p then some p else none

/-- Internal trace-pairing fallback when the fast pair conversion does not apply. -/
@[expose] def commonFallback (bs : Array AlgebraicNumber) : Presentation :=
  match AlgebraicPoly.Common.presentation? bs with
  | some p => ⟨p.generator, p.coefficients⟩
  | none => Hex.panicWith ⟨0, #[]⟩ "QAdjoin.common: certification failed"

/-- Find one number field containing every input, preserving order and duplicates.
Empty and all-zero collections use `ℚ(0) = ℚ`. Two inputs try `fastPair?`, and other sizes
try `foldPairs?`, before the trace-pairing fallback. The primitive-element search can
be expensive; subsequent arithmetic in the resulting `QAdjoin` uses rational
coordinates without further root isolation. -/
@[expose] def common (bs : Array AlgebraicNumber) : Presentation :=
  if bs.all (fun b => b.isZero) then
    ⟨0, bs.map fun _ => 0⟩
  else if bs.size = 2 then
    match fastPair? bs[0]! bs[1]! with
    | some p => p
    | none => commonFallback bs
  else
    match foldPairs? bs with
    | some p => p
    | none => commonFallback bs

end Hex.QAdjoin
