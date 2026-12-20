/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Eval

@[expose] public section

/-!
Real semantics of list-form formulas at list points, the folding
constructors, and sign specifications.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- Truth of a list-form formula at a list point. -/
def holds (l : List ℝ) : Formula → Prop
  | .atom p c => c.toProp (ev l p)
  | .tt => True
  | .ff => False
  | .not p => ¬ holds l p
  | .and p q => holds l p ∧ holds l q
  | .or p q => holds l p ∨ holds l q
  | .iff p q => (holds l p ↔ holds l q)

theorem toProp_iff_holds (φ : Formula) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp φ ρ ↔ holds (List.ofFn ρ) φ := by
  induction φ with
  | atom p c => rfl
  | tt | ff => rfl
  | not p ih => exact not_congr ih
  | and p q ihp ihq => exact and_congr ihp ihq
  | or p q ihp ihq => exact or_congr ihp ihq
  | iff p q ihp ihq => exact iff_congr ihp ihq

theorem evalCmp_correct (c : Cmp) (v : Int) : evalCmp c v = true ↔ c.toProp (v : ℝ) := by
  cases c <;> simp [evalCmp, Cmp.toProp]

theorem negCmp_correct (c : Cmp) (x : ℝ) : (negCmp c).toProp x ↔ c.toProp (-x) := by
  cases c <;> simp [negCmp, Cmp.toProp]

@[simp] theorem holds_mkAtom (l : List ℝ) (p : ListPoly) (c : Cmp) :
    holds l (mkAtom p c) ↔ c.toProp (ev l p) := by
  unfold mkAtom
  split
  · rename_i v hv
    rw [ev_constVal hv, ← evalCmp_correct]
    split <;> simp_all [holds]
  · rfl

@[simp] theorem holds_mkNot (l : List ℝ) (p : Formula) : holds l (mkNot p) ↔ ¬ holds l p := by
  unfold mkNot; split <;> simp [holds]

@[simp] theorem holds_mkAnd (l : List ℝ) (p q : Formula) :
    holds l (mkAnd p q) ↔ holds l p ∧ holds l q := by
  unfold mkAnd; split <;> simp [holds]

@[simp] theorem holds_mkOr (l : List ℝ) (p q : Formula) :
    holds l (mkOr p q) ↔ holds l p ∨ holds l q := by
  unfold mkOr; split <;> simp [holds]

@[simp] theorem holds_expandIff (l : List ℝ) (p q : Formula) :
    holds l (Formula.expandIff mkNot mkAnd mkOr p q) ↔ (holds l p ↔ holds l q) := by
  simp only [Formula.expandIff, holds_mkAnd, holds_mkOr, holds_mkNot]; tauto

@[simp] theorem holds_expandIff_ctor (l : List ℝ) (p q : Formula) :
    holds l (Formula.expandIff .not .and .or p q) ↔ (holds l p ↔ holds l q) := by
  simp only [Formula.expandIff, holds]; tauto

@[simp] theorem holds_mkIff (l : List ℝ) (p q : Formula) :
    holds l (mkIff p q) ↔ (holds l p ↔ holds l q) := by
  unfold mkIff; split <;> simp [holds]

@[simp] theorem holds_mkOrList (l : List ℝ) (ps : List Formula) :
    holds l (mkOrList ps) ↔ ∃ p ∈ ps, holds l p := by
  induction ps with
  | nil => simp [mkOrList, holds]
  | cons p ps ih => simp [mkOrList, ih]

/-! # Signs -/

/-- Two reals with the same sign. -/
def SameSign (a b : ℝ) : Prop := (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b)

theorem SameSign.refl (a : ℝ) : SameSign a a := ⟨Iff.rfl, Iff.rfl⟩

theorem SameSign.symm {a b : ℝ} (h : SameSign a b) : SameSign b a := ⟨h.1.symm, h.2.symm⟩

theorem SameSign.trans {a b c : ℝ} (h : SameSign a b) (h' : SameSign b c) : SameSign a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem SameSign.neg_iff {a b : ℝ} (h : SameSign a b) : a < 0 ↔ b < 0 := by
  have h1 := h.1; have h2 := h.2
  constructor
  · intro ha
    rcases lt_trichotomy b 0 with hb | hb | hb
    · exact hb
    · exact absurd (h1.mpr hb) (ne_of_lt ha)
    · exact absurd (h2.mpr hb) (not_lt.mpr ha.le)
  · intro hb
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact ha
    · exact absurd (h1.mp ha) (ne_of_lt hb)
    · exact absurd (h2.mp ha) (not_lt.mpr hb.le)

theorem SameSign.cmp {a b : ℝ} (h : SameSign a b) (c : Cmp) : c.toProp a ↔ c.toProp b := by
  have h1 := h.1; have h2 := h.2; have h3 := h.neg_iff
  cases c <;> simp only [Cmp.toProp]
  · exact h1
  · exact not_congr h1
  · exact h3
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h3, h1]
  · exact h2
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h2, eq_comm, h1, eq_comm]

theorem sameSign_mul_pos {a b : ℝ} (hb : 0 < b) : SameSign (b * a) a := by
  refine ⟨⟨fun h => ?_, fun h => by simp [h]⟩, ⟨fun h => ?_, fun h => mul_pos hb h⟩⟩
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hb.ne'
    · exact h
  · exact pos_of_mul_pos_right h hb.le

theorem sameSign_mul_pos_iff {a b c : ℝ} (hb : 0 < b) (h : SameSign a c) : SameSign (b * a) c :=
  (sameSign_mul_pos hb).trans h

/-- `s` describes the sign of the real `v` at the point `l`. -/
def SignOf (l : List ℝ) (s : Sign) (v : ℝ) : Prop :=
  (holds l s.zero ↔ v = 0) ∧ (holds l s.pos ↔ 0 < v) ∧ (holds l s.neg ↔ v < 0)

theorem SignOf.congr {l : List ℝ} {s : Sign} {v w : ℝ} (h : SignOf l s v) (hvw : SameSign v w) :
    SignOf l s w :=
  ⟨h.1.trans hvw.1, h.2.1.trans hvw.2, h.2.2.trans hvw.neg_iff⟩

theorem SignOf.cmp {l : List ℝ} {s : Sign} {v : ℝ} (h : SignOf l s v) (c : Cmp) :
    holds l (s.cmp c) ↔ c.toProp v := by
  obtain ⟨hz, hp, hn⟩ := h
  cases c <;> simp only [Sign.cmp, holds_mkOr, hz, hp, hn, Cmp.toProp]
  · constructor
    · rintro (h | h) <;> [exact ne_of_gt h; exact ne_of_lt h]
    · intro h; exact (lt_or_gt_of_ne h).symm
  · exact le_iff_lt_or_eq.symm
  · rw [le_iff_lt_or_eq, eq_comm]

theorem signOf_ofPoly (l : List ℝ) (p : ListPoly) : SignOf l (Sign.ofPoly p) (ev l p) := by
  simp [SignOf, Sign.ofPoly, Cmp.toProp]

end Hex.VirtualSubst
