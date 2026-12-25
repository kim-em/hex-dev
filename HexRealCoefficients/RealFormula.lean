/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory.ReifyProof
public import HexRealFormulaTheory.Variables
public import HexRCF.Decision
public import HexVirtualSubstTheory.Residue

public section

/-! Explicit translations between the shared real language and univariate RCF. -/

namespace Hex.RCF.RealFormula

open Hex.RealFormula Hex.VirtualSubst.RCF
open scoped HexMvPolyTheory

/-- Expand the dense integer coefficient array in the shared coordinate. -/
@[expose] def ofPoly (p : ZPoly) : Poly 1 :=
  ((List.range p.size).map fun i =>
    MvPoly.C (p.coeff i) * (MvPoly.X 0 : Poly 1) ^ i).sum

/-- `ofPoly p` evaluates at `ρ` to the value of `p` at `ρ 0`. -/
theorem ofPoly_correct (p : ZPoly) (ρ : Fin 1 → ℝ) :
    (ofPoly p).eval ρ = Polynomial.aeval (ρ 0) (HexPolyZTheory.toPolynomial p) := by
  change HexMvPolyTheory.aeval ρ (ofPoly p) = _
  simp only [ofPoly, map_list_sum, List.map_map, Function.comp_def,
    map_mul, map_pow, HexMvPolyTheory.aeval_C, HexMvPolyTheory.aeval_X]
  rw [Polynomial.aeval_def, HexPolyTheory.eval₂_toPolynomial]
  rw [← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext i
  simp

/-- Preserve the six comparison operators. -/
@[expose] def ofCmp : Hex.RCF.Cmp → Hex.RealFormula.Cmp
  | .eq => .eq | .ne => .ne | .lt => .lt
  | .le => .le | .gt => .gt | .ge => .ge

/-- `ofCmp c` compares `x` with zero exactly as `c` does. -/
theorem ofCmp_correct (c : Hex.RCF.Cmp) (x : ℝ) :
    (ofCmp c).toProp x ↔ c.toProp x 0 := by cases c <;> rfl

/-- Translate RCF Boolean syntax, expanding implication. -/
@[expose] def ofFormula : Formula → QF 1
  | .atom a => .atom ⟨ofPoly a.p, ofCmp a.cmp⟩
  | .tt => .tt | .ff => .ff
  | .not p => .not (ofFormula p)
  | .and p q => .and (ofFormula p) (ofFormula q)
  | .or p q => .or (ofFormula p) (ofFormula q)
  | .imp p q => (ofFormula p).imp (ofFormula q)
  | .iff p q => .iff (ofFormula p) (ofFormula q)

/-- `ofFormula p` holds at `ρ` exactly when `p` holds at `ρ 0`. -/
theorem ofFormula_correct (p : Formula) (ρ : Fin 1 → ℝ) :
    (ofFormula p).toProp ρ ↔ p.toProp (ρ 0) := by
  induction p with
  | atom a => exact (ofCmp_correct _ _).trans (by rw [ofPoly_correct]; rfl)
  | tt | ff => rfl
  | not p ih => exact not_congr ih
  | and p q ihp ihq => exact and_congr ihp ihq
  | or p q ihp ihq => exact or_congr ihp ihq
  | imp p q ihp ihq =>
    exact (QF.imp_correct _ _ _).trans (imp_congr ihp ihq)
  | iff p q ihp ihq => exact iff_congr ihp ihq

/-- Positive-denominator polynomial for `x - q`. -/
@[expose] def bound (q : Rat) : Poly 1 :=
  MvPoly.C (Int.ofNat q.den) * MvPoly.X 0 - MvPoly.C q.num

/-- `bound q` evaluates at `ρ` to `(ρ 0 - q) * q.den`. -/
theorem bound_correct (q : Rat) (ρ : Fin 1 → ℝ) :
    (bound q).eval ρ = (ρ 0 - (q : ℝ)) * q.den := by
  change HexMvPolyTheory.aeval ρ (bound q) = _
  simp only [bound, map_sub, map_mul, HexMvPolyTheory.aeval_C,
    HexMvPolyTheory.aeval_X]
  change (Int.ofNat q.den : Int) * ρ 0 - (q.num : ℝ) = _
  change ((q.den : Int) : ℝ) * ρ 0 - (q.num : ℝ) = _
  rw [Int.cast_natCast, Rat.cast_def, sub_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  ring

/-- The RCF domain uses an open lower endpoint and a closed upper endpoint. -/
@[expose] def guard (a b : Dyadic) : QF 1 :=
  .and (.atom ⟨bound a.toRat, .gt⟩) (.atom ⟨bound b.toRat, .le⟩)

/-- `guard a b` holds at `ρ` exactly when `ρ 0` lies in the interval `(a, b]`. -/
theorem guard_correct (a b : Dyadic) (ρ : Fin 1 → ℝ) :
    (guard a b).toProp ρ ↔
      ρ 0 ∈ Set.Ioc (HexRealRootsTheory.Dyadic.toReal a)
        (HexRealRootsTheory.Dyadic.toReal b) := by
  change Hex.RealFormula.Cmp.toProp .gt _ ∧ Hex.RealFormula.Cmp.toProp .le _ ↔ _
  rw [bound_correct, bound_correct,
    Hex.RealFormula.Cmp.clear_correct .gt a.toRat.den_pos rfl,
    Hex.RealFormula.Cmp.clear_correct .le b.toRat.den_pos rfl]
  simp [Hex.RealFormula.Cmp.rel, Set.mem_Ioc, HexRealRootsTheory.toReal_eq_cast_toRat]

/-- Translate bounded quantifiers by their half-open guards. -/
@[expose] def ofSentence : Hex.RCF.Sentence → Hex.RealFormula.Sentence
  | .forallReal p => .quant .forallReal (.matrix (ofFormula p))
  | .existsReal p => .quant .existsReal (.matrix (ofFormula p))
  | .forallIoc a b p => .quant .forallReal (.matrix ((guard a b).imp (ofFormula p)))
  | .existsIoc a b p => .quant .existsReal (.matrix (.and (guard a b) (ofFormula p)))

/-- `ofSentence s` holds exactly when the RCF sentence `s` holds. -/
theorem ofSentence_correct (s : Hex.RCF.Sentence) (ρ : Fin 0 → ℝ) :
    (ofSentence s).toProp ρ ↔ s.toProp := by
  cases s <;> simp [ofSentence, Prenex.toProp, QF.toProp, QF.imp_correct,
    ofFormula_correct, guard_correct, Hex.RCF.Sentence.toProp, append]

/-- Accept exactly one remaining real quantifier and no free coordinates. -/
@[expose] def toSentence? : Hex.RealFormula.Sentence → Option Hex.RCF.Sentence
  | .quant .forallReal (.matrix p) => some (.forallReal (toFormula p))
  | .quant .existsReal (.matrix p) => some (.existsReal (toFormula p))
  | _ => none

/-- If `toSentence? s = some t`, then `t` holds exactly when `s` holds. -/
theorem toSentence_correct {s : Hex.RealFormula.Sentence} {t : Hex.RCF.Sentence}
    (h : toSentence? s = some t) (ρ : Fin 0 → ℝ) : t.toProp ↔ s.toProp ρ := by
  cases s with
  | matrix p => simp [toSentence?] at h
  | quant q p =>
    cases p with
    | quant r p => cases q <;> simp [toSentence?] at h
    | matrix p =>
      cases q <;> simp only [toSentence?, Option.some.injEq] at h <;> subst t
      all_goals
        simp only [Hex.RCF.Sentence.toProp, Prenex.toProp, toFormula_correct]
        rfl

/-- Certificate checking composes directly with the shared semantics. -/
theorem check_sound {s : Hex.RealFormula.Sentence} {t : Hex.RCF.Sentence}
    (h : toSentence? s = some t) (cert : Certificate) (hc : cert.check t = true)
    (ρ : Fin 0 → ℝ) : s.toProp ρ :=
  (toSentence_correct h ρ).mp (Hex.RCF.check_sound t cert hc)

/-- Run the existing RCF certificate construction on eligible shared input. -/
@[expose] def decide? (s : Hex.RealFormula.Sentence) : Option Bool :=
  (toSentence? s).bind Hex.RCF.decide

/-- If `decide? s = some true`, then `s` holds. -/
theorem decide_sound {s : Hex.RealFormula.Sentence} (h : decide? s = some true)
    (ρ : Fin 0 → ℝ) : s.toProp ρ := by
  obtain ⟨t, ht, hdec⟩ := Option.bind_eq_some_iff.mp h
  exact (toSentence_correct ht ρ).mp (Hex.RCF.decide_sound t hdec)

end Hex.RCF.RealFormula
