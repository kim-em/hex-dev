/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.FieldBuildBudget
public import HexRoots.IsolateAll
public section
/-! `refineSigns` starts from a checked sign table and tries a bounded number of
tighter enclosures for the selected generator when a Horner sign is
inconclusive. It checks each accepted refinement against the original
interval and returns the refined table only when fewer entries require exact
query evidence. Otherwise it retains the original table on a successful
return. -/

namespace Hex.RCF.RealCoefficients.FieldBuild

/-- A refined table still passes `Field.checkSignTable`: `refine_bindings` keeps the
field and root binding checks, and `refine_checked` gives the new literal
sign-table check. -/
private theorem checkRefinement (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table result : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (checked : Field.checkSignTable p s hw hp table = true) (lower upper : Rat)
    (produced : table.refine lower upper PolyQuot.coeffs = some result) :
    Field.checkSignTable p s hw hp result = true := by
  have binding := table.refine_bindings lower upper PolyQuot.coeffs result produced
  have accepted := table.refine_checked lower upper PolyQuot.coeffs result produced
  simp only [Field.checkSignTable, Bool.and_eq_true] at checked ⊢
  rw [binding.1, binding.2.1, binding.2.2.1]
  exact ⟨checked.1, accepted⟩

/-- Refine the sign window for at most the given number of rounds, stopping when
every entry has a determined interval sign. Each round asks `rep` for eight more
bits. The current table is kept when refinement is unavailable or the proposed
window fails containment in the original table interval or is not strictly
narrower than the current window; a proposal passing both tests that
`table.refine` rejects is `invalidReplay`. -/
private def refineLoop (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (checked : Field.checkSignTable p s hw hp table = true)
    (rep : RefinedIsolation p) : Nat →
    Except BuildError {result : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) //
      Field.checkSignTable p s hw hp result = true}
  | 0 => .ok ⟨table, checked⟩
  | remaining + 1 =>
      if table.entries.all (fun entry =>
          (IntervalSign.sign? entry.key.coeffs table.interval.lower table.interval.upper).isSome) then .ok ⟨table, checked⟩
      else match rep.refineTo? (rep.1.square.prec + 8) with
      | none => .ok ⟨table, checked⟩
      | some refined =>
          let square := refined.val.1.square
          let lower := (square.re - square.radiusHi).toRat
          let upper := (square.re + square.radiusHi).toRat
          -- An unavailable contained/tighter presentation declines this optional
          -- optimization. The already checked exact query evidence remains.
          if table.lower ≤ lower && upper ≤ table.upper &&
              upper - lower < table.interval.upper - table.interval.lower then
            match produced : table.refine lower upper PolyQuot.coeffs with
            | none => .error .invalidReplay
            | some result =>
                let valid := checkRefinement p s hw hp table result checked lower upper produced
                refineLoop p s hw hp result valid refined.val remaining
          else .ok ⟨table, checked⟩

/-- Propose tighter generator windows only for inconclusive Horner signs.
Each step uses the owner's root refinement. The frozen inner count and exact
containment are independently checked against the unchanged original interval.
Resource exhaustion, an absent window or no reduction in full queries retains
the original checked evidence; malformed proposed evidence is terminal. No replay search is introduced. -/
def refineSigns (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (steps : Nat) :
    Except BuildError {result : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) //
      Field.checkSignTable p s hw hp result = true} :=
  if checked : Field.checkSignTable p s hw hp table = true then
    match refineLoop p s hw hp table checked (Field.literalRep p s hw hp) steps with
    | .error error => .error error
    | .ok result =>
        if (result.val.entries.filter (·.evidence.isSome)).length <
            (table.entries.filter (·.evidence.isSome)).length then .ok result
        else .ok ⟨table, checked⟩
  else .error .invalidReplay

end Hex.RCF.RealCoefficients.FieldBuild
