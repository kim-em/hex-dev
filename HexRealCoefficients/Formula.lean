/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.SignMatrix
public import HexRealCoefficients.CellCheck
public import HexRealCoefficients.RealFormula

public section

/-! Evaluate shared real formulas from signs supplied by checked cells. -/

namespace Hex.RealFormula.QF

open Hex.RCF

@[simp] private theorem evalSign_eq (cmp : Hex.RealFormula.Cmp) (sign : Sign) :
    cmp.evalRat (sign.toInt : Rat) = (Hex.VirtualSubst.RCF.toCmp cmp).evalSign sign := by
  cases cmp <;> cases sign <;> decide

/-- Finite agreement on every original atom preserves strict Boolean evaluation. -/
theorem evalSigns_congr {formula : Hex.RealFormula.QF n}
    {left right : Hex.RealFormula.Poly n → Option Sign}
    (agree : ∀ p ∈ formula.polys, left p = right p) :
    formula.evalSigns left = formula.evalSigns right := by
  induction formula with
  | atom a => simp only [evalSigns, agree a.p (by simp)]
  | tt | ff => rfl
  | not p ih =>
    have same := ih (fun q hq => agree q (by simpa using hq))
    simp only [evalSigns, same]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    have sameLeft := ihp (fun r hr => agree r (by simp [hr]))
    have sameRight := ihq (fun r hr => agree r (by simp [hr]))
    simp only [evalSigns, sameLeft, sameRight]

/-- The executable Boolean result agrees with the original formula whenever
each referenced polynomial has an exact sign at the given real valuation. -/
theorem evalSigns_spec {formula : Hex.RealFormula.QF n}
    {signOf : Hex.RealFormula.Poly n → Option Sign} {ρ : Fin n → ℝ}
    (hlookup : ∀ p ∈ formula.polys, ∃ sign,
      signOf p = some sign ∧
      SignType.sign (((sign.toInt : Int) : ℝ)) = SignType.sign (p.eval ρ)) :
    ∃ value, evalSigns signOf formula = some value ∧
      (value = true ↔ formula.toProp ρ) := by
  induction formula with
  | atom a =>
      obtain ⟨sign, hs, hsign⟩ := hlookup a.p (by simp)
      refine ⟨(Hex.VirtualSubst.RCF.toCmp a.cmp).evalSign sign,
        by simp [evalSigns, hs], ?_⟩
      rw [Hex.RealFormula.QF.toProp, Hex.RealFormula.Atom.toProp]
      exact (Hex.RCF.Cmp.evalSign_iff hsign).trans
        (Hex.VirtualSubst.RCF.toCmp_correct a.cmp (a.p.eval ρ))
  | tt => exact ⟨true, rfl, by simp [Hex.RealFormula.QF.toProp]⟩
  | ff => exact ⟨false, rfl, by simp [Hex.RealFormula.QF.toProp]⟩
  | not p ih =>
      obtain ⟨v, hv, hp⟩ := ih (by
        intro q hq
        exact hlookup q (by simpa using hq))
      refine ⟨!v, by simp [evalSigns, hv], ?_⟩
      cases v <;> simp_all [Hex.RealFormula.QF.toProp]
  | and p q ihp ihq =>
      obtain ⟨v, hv, hp⟩ := ihp (by
        intro r hr
        exact hlookup r (by simp [hr]))
      obtain ⟨w, hw, hq⟩ := ihq (by
        intro r hr
        exact hlookup r (by simp [hr]))
      refine ⟨v && w, by simp [evalSigns, hv, hw], ?_⟩
      cases v <;> cases w <;> simp_all [Hex.RealFormula.QF.toProp]
  | or p q ihp ihq =>
      obtain ⟨v, hv, hp⟩ := ihp (by
        intro r hr
        exact hlookup r (by simp [hr]))
      obtain ⟨w, hw, hq⟩ := ihq (by
        intro r hr
        exact hlookup r (by simp [hr]))
      refine ⟨v || w, by simp [evalSigns, hv, hw], ?_⟩
      cases v <;> cases w <;> simp_all [Hex.RealFormula.QF.toProp]
  | iff p q ihp ihq =>
      obtain ⟨v, hv, hp⟩ := ihp (by
        intro r hr
        exact hlookup r (by simp [hr]))
      obtain ⟨w, hw, hq⟩ := ihq (by
        intro r hr
        exact hlookup r (by simp [hr]))
      refine ⟨(!v || w) && (!w || v), by simp [evalSigns, hv, hw], ?_⟩
      cases v <;> cases w <;> simp_all [Hex.RealFormula.QF.toProp]

/-- A successful true evaluation is equivalent to the original formula. -/
theorem evalSigns_eq_true_iff {formula : Hex.RealFormula.QF n}
    {signOf : Hex.RealFormula.Poly n → Option Sign} {ρ : Fin n → ℝ}
    (hlookup : ∀ p ∈ formula.polys, ∃ sign,
      signOf p = some sign ∧
      SignType.sign (((sign.toInt : Int) : ℝ)) = SignType.sign (p.eval ρ)) :
    formula.evalSigns signOf = some true ↔ formula.toProp ρ := by
  obtain ⟨value, hvalue, hsemantic⟩ := evalSigns_spec hlookup
  constructor
  · intro htrue
    exact hsemantic.mp (Option.some.inj (hvalue.symm.trans htrue))
  · intro hprop
    have htrue : value = true := hsemantic.mpr hprop
    simpa [htrue] using hvalue

end Hex.RealFormula.QF
