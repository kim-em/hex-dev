/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.FieldBuildBudget
import all HexRealCoefficients.FieldBuildBudget

public section

/-! The bounded producer `produceWithin` in two stages: the cells, and then the sign
table over their keys. The tactic checks the number of keys between the stages, since
building and checking the table compares every key with the table's entries. -/

namespace Hex.RCF.RealCoefficients.FieldBuild

/-- What `produceWithin` builds before its sign table: the radical, the isolation, the
root signs, and the sign keys the table records, duplicates included. -/
structure Cells (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (Ctx : Type u) (n : Nat) where
  /-- Certificate that the core has the roots of the product of the specialized atoms. -/
  radical : RadicalCert (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) Ctx
  /-- Isolating intervals and root-count certificates for `radical.core`. -/
  isolation : IsolationReplay (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) Ctx
  /-- Signs of the formula's polynomials at the isolated roots. -/
  rootSigns : FieldRootSigns.Table
    (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) Ctx n isolation.isolations.intervals.size
  /-- The field elements whose signs the table records. -/
  keys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp))

/-- The first stage of `produceWithin`: everything before the sign table. -/
def cellsWithin (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    [ZPoly.CheckedIrreducible p] (real : s.meetsRealAxis = true)
    {Ctx : Type u} [DecidableEq Ctx]
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx)
    (depth doublings : Nat)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := [])
    (monicCore : Bool := false) :
    Except BuildError (Cells p s hw hp Ctx (n + 1)) := do
  let prepared := Field.prepareSign p s hw hp real
  let sign := fun a : PolyQuot p (SimpleRoot.ofSquare p s hw hp) =>
    Sturm.queryPrepared prepared.val a.coeffs
  let rep := Field.literalRep p s hw hp
  let hrep := Field.literalRep_mk p s hw hp
  let query := RepresentationSpecialize.polynomial values
  let product := RepresentationCarrier.product (formula.polys.map query)
  let proposal := if monicCore then RadicalCert.buildMonic context product
    else RadicalCert.build context product
  let some radical := proposal |
    .error .invalidReplay
  let isolation ← isolateWithin rep hrep sign context radical.core depth doublings
  let some rootSigns := FieldRootSigns.Table.build sign FieldDecision.point
      context radical.core isolation query formula |
    .error .invalidReplay
  let keys := FieldCells.keys query formula radical.core isolation rootSigns ++ extraSignKeys
  return ⟨radical, isolation, rootSigns, keys⟩

/-- The second stage of `produceWithin`: the sign table over the cells' keys. -/
def Cells.finish {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec} {Ctx : Type u} {n : Nat}
    (cells : Cells p s hw hp Ctx n) : Except BuildError (Result p s hw hp Ctx n) :=
  match buildTable p s hw hp cells.keys with
  | some signs => .ok ⟨cells.radical, cells.isolation, cells.rootSigns, signs⟩
  | none => .error .invalidReplay

/-- `produceWithin` is its two stages in turn. -/
theorem produceWithin_eq_cellsWithin (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    [ZPoly.CheckedIrreducible p] (real : s.meetsRealAxis = true)
    {Ctx : Type u} [DecidableEq Ctx]
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx)
    (depth doublings : Nat)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (monicCore : Bool) :
    produceWithin p s hw hp real values formula context depth doublings extraSignKeys
        monicCore =
      (cellsWithin p s hw hp real values formula context depth doublings extraSignKeys
        monicCore).bind Cells.finish := by
  simp only [produceWithin, cellsWithin, bind, Except.bind]
  cases (if monicCore = true then RadicalCert.buildMonic context
      (RepresentationCarrier.product
        (formula.polys.map (RepresentationSpecialize.polynomial values)))
    else RadicalCert.build context
      (RepresentationCarrier.product
        (formula.polys.map (RepresentationSpecialize.polynomial values)))) with
  | none => rfl
  | some radical =>
    simp only []
    cases isolateWithin (Field.literalRep p s hw hp) (Field.literalRep_mk p s hw hp)
        (fun a => Sturm.queryPrepared (Field.prepareSign p s hw hp real).val a.coeffs) context
        radical.core depth doublings with
    | error => rfl
    | ok isolation =>
      simp only []
      cases FieldRootSigns.Table.build
          (fun a => Sturm.queryPrepared (Field.prepareSign p s hw hp real).val a.coeffs)
          FieldDecision.point context radical.core isolation
          (RepresentationSpecialize.polynomial values) formula with
      | none => rfl
      | some rootSigns =>
        simp only [pure, Except.pure, Cells.finish]
        cases buildTable p s hw hp (FieldCells.keys (RepresentationSpecialize.polynomial values)
            formula radical.core isolation rootSigns ++ extraSignKeys) <;> rfl

end Hex.RCF.RealCoefficients.FieldBuild
