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

/-- The kernel semantics `Kernel.Body.toProp` at a valuation `ρ` agrees with `holds` at
the list point `List.ofFn ρ`. -/
theorem toProp_iff_holds (φ : Formula) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp φ ρ ↔ holds (List.ofFn ρ) φ := by
  induction φ with
  | atom p c => rfl
  | tt | ff => rfl
  | not p ih => exact not_congr ih
  | and p q ihp ihq => exact and_congr ihp ihq
  | or p q ihp ihq => exact or_congr ihp ihq
  | iff p q ihp ihq => exact iff_congr ihp ihq

/-- `evalCmp` decides the comparison of an integer with zero, read in `ℝ`. -/
theorem evalCmp_correct (c : Cmp) (v : Int) : evalCmp c v = true ↔ c.toProp (v : ℝ) := by
  cases c <;> simp [evalCmp, Cmp.toProp]

/-- The comparison `negCmp c` holds at `x` exactly when `c` holds at `-x`. -/
theorem negCmp_correct (c : Cmp) (x : ℝ) : (negCmp c).toProp x ↔ c.toProp (-x) := by
  cases c <;> simp [negCmp, Cmp.toProp]

/-- Constant folding in `mkAtom` preserves truth: `mkAtom p c` holds exactly when `p`
satisfies the comparison `c`. -/
@[simp] theorem holds_mkAtom (l : List ℝ) (p : ListPoly) (c : Cmp) :
    holds l (mkAtom p c) ↔ c.toProp (ev l p) := by
  unfold mkAtom
  split
  · rename_i v hv
    rw [ev_constVal hv, ← evalCmp_correct]
    split <;> simp_all [holds]
  · rfl

/-- `mkNot p` holds exactly when `p` does not. -/
@[simp] theorem holds_mkNot (l : List ℝ) (p : Formula) : holds l (mkNot p) ↔ ¬ holds l p := by
  unfold mkNot; split <;> simp [holds]

/-- `mkAnd p q` holds exactly when both `p` and `q` hold. -/
@[simp] theorem holds_mkAnd (l : List ℝ) (p q : Formula) :
    holds l (mkAnd p q) ↔ holds l p ∧ holds l q := by
  unfold mkAnd; split <;> simp [holds]

/-- `mkOr p q` holds exactly when `p` or `q` holds. -/
@[simp] theorem holds_mkOr (l : List ℝ) (p q : Formula) :
    holds l (mkOr p q) ↔ holds l p ∨ holds l q := by
  unfold mkOr; split <;> simp [holds]

/-- `mkIff p q` holds exactly when `p` and `q` have the same truth value. -/
@[simp] theorem holds_mkIff (l : List ℝ) (p q : Formula) :
    holds l (mkIff p q) ↔ (holds l p ↔ holds l q) := by
  unfold mkIff; split <;> simp [holds]

/-- The disjunction `mkOrList ps` holds exactly when some member of `ps` holds. -/
@[simp] theorem holds_mkOrList (l : List ℝ) (ps : List Formula) :
    holds l (mkOrList ps) ↔ ∃ p ∈ ps, holds l p := by
  induction ps with
  | nil => simp [mkOrList, holds]
  | cons p ps ih => simp [mkOrList, ih]

/-! # Signs -/

/-- Two reals with the same sign. -/
def SameSign (a b : ℝ) : Prop := (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b)

/-- Every real has the same sign as itself. -/
theorem SameSign.refl (a : ℝ) : SameSign a a := ⟨Iff.rfl, Iff.rfl⟩

/-- Having the same sign is symmetric. -/
theorem SameSign.symm {a b : ℝ} (h : SameSign a b) : SameSign b a := ⟨h.1.symm, h.2.symm⟩

/-- Having the same sign is transitive. -/
theorem SameSign.trans {a b c : ℝ} (h : SameSign a b) (h' : SameSign b c) : SameSign a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Reals with the same sign are negative together. -/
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

/-- Reals with the same sign satisfy the same comparisons with zero. -/
theorem SameSign.cmp {a b : ℝ} (h : SameSign a b) (c : Cmp) : c.toProp a ↔ c.toProp b := by
  have h1 := h.1; have h2 := h.2; have h3 := h.neg_iff
  cases c <;> simp only [Cmp.toProp]
  · exact h1
  · exact not_congr h1
  · exact h3
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h3, h1]
  · exact h2
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h2, eq_comm, h1, eq_comm]

/-- Multiplying by a positive real preserves the sign. -/
theorem sameSign_mul_pos {a b : ℝ} (hb : 0 < b) : SameSign (b * a) a := by
  refine ⟨⟨fun h => ?_, fun h => by simp [h]⟩, ⟨fun h => ?_, fun h => mul_pos hb h⟩⟩
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hb.ne'
    · exact h
  · exact pos_of_mul_pos_right h hb.le

/-- If `a` has the sign of `c`, so does `b * a` for positive `b`. -/
theorem SameSign.pos_mul {a b c : ℝ} (hb : 0 < b) (h : SameSign a c) : SameSign (b * a) c :=
  (sameSign_mul_pos hb).trans h

/-- `s` describes the sign of the real `v` at the point `l`. -/
def SignOf (l : List ℝ) (s : Sign) (v : ℝ) : Prop :=
  (holds l s.zero ↔ v = 0) ∧ (holds l s.pos ↔ 0 < v) ∧ (holds l s.neg ↔ v < 0)

/-- A sign description of `v` describes every real with the same sign as `v`. -/
theorem SignOf.congr {l : List ℝ} {s : Sign} {v w : ℝ} (h : SignOf l s v) (hvw : SameSign v w) :
    SignOf l s w :=
  ⟨h.1.trans hvw.1, h.2.1.trans hvw.2, h.2.2.trans hvw.neg_iff⟩

/-- If `s` describes the sign of `v`, then the formula `s.cmp c` holds exactly when `v`
satisfies the comparison `c` with zero. -/
theorem SignOf.cmp {l : List ℝ} {s : Sign} {v : ℝ} (h : SignOf l s v) (c : Cmp) :
    holds l (s.cmp c) ↔ c.toProp v := by
  obtain ⟨hz, hp, hn⟩ := h
  cases c <;> simp only [Sign.cmp, holds_mkOr, hz, hp, hn, Cmp.toProp]
  · constructor
    · rintro (h | h) <;> [exact ne_of_gt h; exact ne_of_lt h]
    · intro h; exact (lt_or_gt_of_ne h).symm
  · exact le_iff_lt_or_eq.symm
  · rw [le_iff_lt_or_eq, eq_comm]

/-- `Sign.ofPoly p` describes the sign of the value of `p` at the point. -/
theorem signOf_ofPoly (l : List ℝ) (p : ListPoly) : SignOf l (Sign.ofPoly p) (ev l p) := by
  simp [SignOf, Sign.ofPoly, Cmp.toProp]

end Hex.VirtualSubst
