/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Correct
public import HexVirtualSubstTheory.Gauss
public import HexRealFormulaTheory.Normalization

@[expose] public section

/-!
Equivalence theorems for the budgeted eliminators: the list-form kernel
entry points, their prefix composition, closed decision, and the public `QF`
and `Prenex` wrappers.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

theorem ofFn_append (ρ : Fin n → ℝ) (x : ℝ) :
    List.ofFn (append ρ x) = List.ofFn ρ ++ [x] := by
  rw [List.ofFn_succ_last]
  congr 1
  · apply List.ofFn_inj.mpr
    funext i; simp [append]
  · simp [append]

theorem bounded_of_offending {n : Nat} {φ : Formula} (h : Formula.offending? n 2 φ = none) :
    Bounded n φ := by
  intro p hp
  unfold Formula.offending? at h
  have h' := Option.map_eq_none_iff.mp h
  have := List.find?_eq_none.mp h' p hp
  simpa using this

namespace Kernel

theorem holds_normalizeAtoms (l : List ℝ) (φ : Formula) :
    holds l (Formula.normalizeAtoms φ) ↔ holds l φ := by
  induction φ with
  | atom p c => simp only [Formula.normalizeAtoms, holds, ev_normalize]
  | tt | ff => rfl
  | not p ih => simp only [Formula.normalizeAtoms, holds, ih]
  | and p q ihp ihq => simp only [Formula.normalizeAtoms, holds, ihp, ihq]
  | or p q ihp ihq => simp only [Formula.normalizeAtoms, holds, ihp, ihq]

theorem elimCore_eq {n : Nat} {φ ψ : Formula} {budget : Budget} {neg : Bool}
    (h : Kernel.elimCore n φ budget neg = .success ψ) :
    φ.Valid (n + 1) ∧
      ((∃ fits, Gauss.eliminate? n budget.maxTerms fits (Formula.normalizeAtoms φ) = some ψ) ∨
        (Bounded n (Formula.normalizeAtoms φ) ∧ ψ = eliminate n (Formula.normalizeAtoms φ))) := by
  unfold Kernel.elimCore at h
  split at h
  · cases h
  · rename_i hv
    refine ⟨not_not.mp hv, ?_⟩
    dsimp only at h
    split at h
    · rename_i ψ' hpiv
      cases h
      split at hpiv
      · exact .inl ⟨_, hpiv⟩
      · cases hpiv
    · split at h
      · cases h
      · rename_i hoff
        split at h
        · cases h
        · cases h; exact .inr ⟨bounded_of_offending hoff, rfl⟩

theorem checkSize_eq {budget : Budget} {ψ χ : Formula}
    (h : Kernel.checkSize budget ψ = .success χ) : χ = ψ := by
  unfold Kernel.checkSize at h
  split_ifs at h
  cases h; rfl

theorem elimCore_sound {n : Nat} {φ ψ : Formula} {budget : Budget} {neg : Bool}
    (h : Kernel.elimCore n φ budget neg = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ ∃ x, RealFormula.Kernel.Body.toProp φ (append ρ x) := by
  have hl : (List.ofFn ρ).length = n := List.length_ofFn
  simp only [toProp_iff_holds, ofFn_append, ← holds_normalizeAtoms _ φ]
  obtain ⟨-, ⟨fits, hp⟩ | ⟨hb, rfl⟩⟩ := elimCore_eq h
  · have hp' : Gauss.eliminate? (List.ofFn ρ).length budget.maxTerms fits
        (Formula.normalizeAtoms φ) = some ψ := by rw [hl]; exact hp
    exact (Gauss.eliminate?_correct _ hp').symm
  · have := eliminate_correct (List.ofFn ρ) _ (by rw [hl]; exact hb)
    simp only [List.length_ofFn] at this
    exact this.symm

/-- `elim_sound` for the list-form eliminator. -/
theorem elim_sound {n : Nat} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.elim n φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ ∃ x, RealFormula.Kernel.Body.toProp φ (append ρ x) := by
  unfold Kernel.elim at h
  split at h
  · rename_i ψ' h'
    rw [checkSize_eq h]
    exact elimCore_sound h' ρ
  · cases h

theorem elimForall_sound {n : Nat} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.elimForall n φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ ∀ x, RealFormula.Kernel.Body.toProp φ (append ρ x) := by
  unfold Kernel.elimForall at h
  split at h
  · rename_i ψ' h'
    rw [checkSize_eq h]
    rw [toProp_iff_holds, holds_mkNot, ← toProp_iff_holds, elimCore_sound h' ρ]
    simp [RealFormula.Kernel.Body.toProp]
  · cases h

/-- Interpretation of a list-form prefix over a matrix of arity `n + qs.length`. -/
def prenexToProp : (n : Nat) → List Quantifier → Formula → (Fin n → ℝ) → Prop
  | _, [], φ, ρ => RealFormula.Kernel.Body.toProp φ ρ
  | n, .existsReal :: qs, φ, ρ => ∃ x, prenexToProp (n + 1) qs φ (append ρ x)
  | n, .forallReal :: qs, φ, ρ => ∀ x, prenexToProp (n + 1) qs φ (append ρ x)

theorem elimQuant_correct {q : Quantifier} {n : Nat} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.elimQuant q n φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n [q] φ ρ := by
  cases q
  · exact elim_sound h ρ
  · exact elimForall_sound h ρ

theorem prenexToProp_cons (q : Quantifier) (n : Nat) (qs : List Quantifier) (φ φ' : Formula)
    (ρ : Fin n → ℝ)
    (h : ∀ ρ' : Fin (n + 1) → ℝ, prenexToProp (n + 1) qs φ ρ' ↔ prenexToProp (n + 1) qs' φ' ρ') :
    prenexToProp n (q :: qs) φ ρ ↔ prenexToProp n (q :: qs') φ' ρ := by
  cases q
  · exact exists_congr fun x => h _
  · exact forall_congr' fun x => h _

theorem qeAux_correct {n : Nat} {qs : List Quantifier} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.qeAux n qs φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n qs φ ρ := by
  induction qs generalizing n ψ with
  | nil => simp only [Kernel.qeAux] at h; cases h; rfl
  | cons q qs ih =>
    simp only [Kernel.qeAux] at h
    cases h' : Kernel.qeAux (n + 1) qs φ budget with
    | success ψ' =>
      simp only [h'] at h
      cases hχ : Kernel.elimQuant q n ψ' budget with
      | success χ =>
        simp only [hχ, Outcome.success.injEq] at h
        subst h
        rw [elimQuant_correct hχ ρ]
        exact prenexToProp_cons q n [] ψ' φ ρ (fun ρ' => ih h' ρ')
      | declined r => simp [hχ] at h
    | residual qs' ψ' r => simp [h'] at h

theorem qeAux_residual {n : Nat} {qs qs' : List Quantifier} {φ ψ : Formula} {budget : Budget}
    {r : Reason} (h : Kernel.qeAux n qs φ budget = .residual qs' ψ r) (ρ : Fin n → ℝ) :
    prenexToProp n qs' ψ ρ ↔ prenexToProp n qs φ ρ := by
  induction qs generalizing n qs' ψ with
  | nil => simp [Kernel.qeAux] at h
  | cons q qs ih =>
    simp only [Kernel.qeAux] at h
    cases h' : Kernel.qeAux (n + 1) qs φ budget with
    | success ψ' =>
      simp only [h'] at h
      cases hχ : Kernel.elimQuant q n ψ' budget with
      | success χ => simp [hχ] at h
      | declined r' =>
        simp only [hχ, Outcome.residual.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact prenexToProp_cons q n [] ψ' φ ρ (fun ρ' => qeAux_correct h' ρ')
    | residual qs'' ψ'' r' =>
      simp only [h', Outcome.residual.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact prenexToProp_cons q n qs'' ψ'' φ ρ (fun ρ' => ih h' ρ')

/-- `qe_correct` for the list-form prefix eliminator. -/
theorem qe_correct {n : Nat} {qs : List Quantifier} {φ ψ : Formula} {budget : Budget}
    (h : Kernel.qe n qs φ budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n qs φ ρ := by
  unfold Kernel.qe at h
  split_ifs at h
  exact qeAux_correct h ρ

/-- `qe_residual` for the list-form prefix eliminator. -/
theorem qe_residual {n : Nat} {qs qs' : List Quantifier} {φ ψ : Formula} {budget : Budget}
    {r : Reason} (h : Kernel.qe n qs φ budget = .residual qs' ψ r) (ρ : Fin n → ℝ) :
    prenexToProp n qs' ψ ρ ↔ prenexToProp n qs φ ρ := by
  unfold Kernel.qe at h
  split_ifs at h
  · exact qeAux_residual h ρ
  · simp only [Outcome.residual.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

theorem ev_nil_point (p : ListPoly) : ev [] p = (p.foldr (fun t s => t.2 + s) 0 : Int) := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [ev_cons, ih, List.foldr_cons]
    have : MvPoly.Kernel.evalMono ([] : List ℝ) t.1 = 1 := by cases t.1 <;> rfl
    rw [this]; push_cast; ring

theorem evalClosed_correct (φ : Formula) (ρ : Fin 0 → ℝ) :
    evalClosed φ = true ↔ RealFormula.Kernel.Body.toProp φ ρ := by
  rw [toProp_iff_holds, List.ofFn_zero]
  induction φ with
  | atom p c => simp [evalClosed, holds, evalCmp_correct, ev_nil_point]
  | tt | ff => simp [evalClosed, holds]
  | not p ih => simp [evalClosed, holds, ← ih]
  | and p q ihp ihq => simp [evalClosed, holds, ← ihp, ← ihq]
  | or p q ihp ihq => simp [evalClosed, holds, ← ihp, ← ihq]

/-- A closed decision of `true` proves the sentence. -/
theorem decide_sound {qs : List Quantifier} {φ : Formula} {budget : Budget}
    (h : Kernel.decide? qs φ budget = some true) (ρ : Fin 0 → ℝ) : prenexToProp 0 qs φ ρ := by
  unfold Kernel.decide? at h
  split at h
  · rename_i ψ hψ
    cases h' : evalClosed ψ <;> rw [h'] at h <;> cases h
    exact (qe_correct hψ ρ).mp ((evalClosed_correct ψ ρ).mp h')
  · cases h

/-- A closed decision of `false` refutes the sentence. -/
theorem decide_false {qs : List Quantifier} {φ : Formula} {budget : Budget}
    (h : Kernel.decide? qs φ budget = some false) (ρ : Fin 0 → ℝ) :
    ¬ prenexToProp 0 qs φ ρ := by
  unfold Kernel.decide? at h
  split at h
  · rename_i ψ hψ
    cases h' : evalClosed ψ <;> rw [h'] at h <;> cases h
    rw [← qe_correct hψ ρ, ← evalClosed_correct ψ ρ, h']
    simp
  · cases h

/-- Interpretation of a tree of arity `n`. -/
def Tree.toProp : (n : Nat) → Tree → (Fin n → ℝ) → Prop
  | _, .body φ, ρ => RealFormula.Kernel.Body.toProp φ ρ
  | n, .not t, ρ => ¬ t.toProp n ρ
  | n, .and s t, ρ => s.toProp n ρ ∧ t.toProp n ρ
  | n, .or s t, ρ => s.toProp n ρ ∨ t.toProp n ρ
  | n, .iff s t, ρ => (s.toProp n ρ ↔ t.toProp n ρ)
  | n, .quant .existsReal t, ρ => ∃ x, t.toProp (n + 1) (append ρ x)
  | n, .quant .forallReal t, ρ => ∀ x, t.toProp (n + 1) (append ρ x)

theorem nested_correct {n : Nat} {t : Tree} {ψ : Formula} {budget : Budget}
    (h : Kernel.nested n t budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ t.toProp n ρ := by
  induction t generalizing n ψ with
  | body φ =>
    simp only [Kernel.nested] at h
    split_ifs at h
    cases h; rfl
  | not t ih =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i h'; cases h
      rw [toProp_iff_holds, holds_mkNot, ← toProp_iff_holds, ih h']; rfl
    · cases h
  | and s t ihs iht =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht; cases h
        rw [toProp_iff_holds, holds_mkAnd, ← toProp_iff_holds, ← toProp_iff_holds, ihs hs,
          iht ht]; rfl
      · cases h
    · cases h
  | or s t ihs iht =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht; cases h
        rw [toProp_iff_holds, holds_mkOr, ← toProp_iff_holds, ← toProp_iff_holds, ihs hs,
          iht ht]; rfl
      · cases h
    · cases h
  | iff s t ihs iht =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i hs
      split at h
      · rename_i ht; cases h
        rw [toProp_iff_holds, holds_mkAnd, holds_mkOr, holds_mkOr, holds_mkNot, holds_mkNot,
          ← toProp_iff_holds, ← toProp_iff_holds, ihs hs, iht ht]
        simp only [Tree.toProp]; tauto
      · cases h
    · cases h
  | quant q t ih =>
    simp only [Kernel.nested] at h
    split at h
    · rename_i ψ' h'
      rw [elimQuant_correct h ρ]
      cases q
      · exact exists_congr fun x => ih h' _
      · exact forall_congr' fun x => ih h' _
    · cases h

/-- A closed scoped decision of `true` proves the tree. -/
theorem decideTree_sound {t : Tree} {budget : Budget}
    (h : Kernel.decideTree t budget = some true) (ρ : Fin 0 → ℝ) : t.toProp 0 ρ := by
  unfold Kernel.decideTree at h
  split at h
  · rename_i ψ hψ
    cases h' : evalClosed ψ <;> rw [h'] at h <;> cases h
    exact (nested_correct hψ ρ).mp ((evalClosed_correct ψ ρ).mp h')
  · cases h

end Kernel

/-- The list-form tree of a scoped formula. -/
def toTree : Scoped n → Kernel.Tree
  | .matrix p => .body p.kernelBody
  | .not p => .not (toTree p)
  | .and p q => .and (toTree p) (toTree q)
  | .or p q => .or (toTree p) (toTree q)
  | .iff p q => .iff (toTree p) (toTree q)
  | .quant q p => .quant q (toTree p)

theorem toTree_correct (p : Scoped n) (ρ : Fin n → ℝ) :
    (toTree p).toProp n ρ ↔ p.toProp ρ := by
  induction p with
  | matrix φ => exact QF.kernel_correct φ ρ
  | not p ih => exact not_congr (ih ρ)
  | and p q ihp ihq => exact and_congr (ihp ρ) (ihq ρ)
  | or p q ihp ihq => exact or_congr (ihp ρ) (ihq ρ)
  | iff p q ihp ihq => exact iff_congr (ihp ρ) (ihq ρ)
  | quant q p ih =>
    cases q
    · exact exists_congr fun x => ih _
    · exact forall_congr' fun x => ih _

/-- A closed nested decision of `true` proves the sentence. -/
theorem decideScoped_correct {p : Scoped 0} {budget : Budget}
    (h : Kernel.decideTree (toTree p) budget = some true) (ρ : Fin 0 → ℝ) :
    p.toPrenex.toProp ρ :=
  (p.toPrenex_correct ρ).mpr ((toTree_correct p ρ).mp (Kernel.decideTree_sound h ρ))

/-- The kernel parts of a prenex formula have the same interpretation. -/
theorem kernelParts_correct (p : Prenex n) (ρ : Fin n → ℝ) :
    p.toProp ρ ↔ Kernel.prenexToProp n (kernelParts p).1 (kernelParts p).2 ρ := by
  induction p with
  | matrix φ => exact (QF.kernel_correct φ ρ).symm
  | quant q p ih =>
    cases q
    · exact exists_congr fun x => ih _
    · exact forall_congr' fun x => ih _

/-- A closed kernel decision of `true` proves the sentence. -/
theorem decide_correct {p : Sentence} {budget : Budget}
    (h : Kernel.decide? (kernelParts p).1 (kernelParts p).2 budget = some true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  (kernelParts_correct p ρ).mpr (Kernel.decide_sound h ρ)

/-- A closed kernel decision of `false` refutes the sentence. -/
theorem decide_false {p : Sentence} {budget : Budget}
    (h : Kernel.decide? (kernelParts p).1 (kernelParts p).2 budget = some false)
    (ρ : Fin 0 → ℝ) : ¬ p.toProp ρ :=
  fun hp => Kernel.decide_false h ρ ((kernelParts_correct p ρ).mp hp)

/-- `elim_sound`: a successful elimination is an equivalence for every valuation. -/
theorem elim_sound {φ : QF (n + 1)} {ψ : QF n} {budget : Budget}
    (h : elim φ budget = .success ψ) (ρ : Fin n → ℝ) :
    ψ.toProp ρ ↔ ∃ x, φ.toProp (append ρ x) := by
  unfold elim at h
  split at h
  · rename_i ψ' h'
    split at h
    · rename_i χ hχ
      cases h
      rw [← RealFormula.Kernel.Body.decode_correct ψ' ψ ρ hχ, Kernel.elim_sound h' ρ]
      exact exists_congr fun x =>
        RealFormula.Kernel.Body.decode_correct _ φ _ (QF.decode_kernelBody φ)
    · cases h
  · cases h

theorem elimQuant_correct {q : Quantifier} {φ : QF (n + 1)} {ψ : QF n} {budget : Budget}
    (h : elimQuant q φ budget = .success ψ) (ρ : Fin n → ℝ) :
    ψ.toProp ρ ↔ (Prenex.quant q (.matrix φ)).toProp ρ := by
  cases q
  · exact elim_sound h ρ
  · simp only [elimQuant] at h
    split at h
    · rename_i ψ' h'
      cases h
      simp only [QF.toProp, elim_sound h' ρ, Prenex.toProp]
      simp
    · cases h

theorem quant_congr (q : Quantifier) {p p' : Prenex (n + 1)}
    (h : ∀ ρ, p.toProp ρ ↔ p'.toProp ρ) (ρ : Fin n → ℝ) :
    (Prenex.quant q p).toProp ρ ↔ (Prenex.quant q p').toProp ρ := by
  cases q
  · exact exists_congr fun x => h _
  · exact forall_congr' fun x => h _

/-- `qe_correct`: a successful elimination is equivalent to the input. -/
theorem qe_correct {p : Prenex n} {ψ : QF n} {budget : Budget}
    (h : qe p budget = .success ψ) (ρ : Fin n → ℝ) : ψ.toProp ρ ↔ p.toProp ρ := by
  induction p with
  | matrix φ => simp only [qe] at h; cases h; rfl
  | quant q p ih =>
    simp only [qe] at h
    cases h' : qe p budget with
    | success ψ' =>
      simp only [h'] at h
      cases hχ : elimQuant q ψ' budget with
      | success χ =>
        simp only [hχ, QeOutcome.success.injEq] at h
        subst h
        rw [elimQuant_correct hχ ρ]
        exact quant_congr q (p := .matrix ψ') (fun ρ' => ih h' ρ') ρ
      | declined r => simp [hχ] at h
    | residual p' r => simp [h'] at h

/-- `qe_residual`: a residual is equivalent to the input. -/
theorem qe_residual {p p' : Prenex n} {r : Reason} {budget : Budget}
    (h : qe p budget = .residual p' r) (ρ : Fin n → ℝ) : p'.toProp ρ ↔ p.toProp ρ := by
  induction p with
  | matrix φ => simp [qe] at h
  | quant q p ih =>
    simp only [qe] at h
    cases h' : qe p budget with
    | success ψ' =>
      simp only [h'] at h
      cases hχ : elimQuant q ψ' budget with
      | success χ => simp [hχ] at h
      | declined r' =>
        simp only [hχ, QeOutcome.residual.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact quant_congr q (p := .matrix ψ') (fun ρ' => qe_correct h' ρ') ρ
    | residual p'' r' =>
      simp only [h', QeOutcome.residual.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact quant_congr q (fun ρ' => ih h' ρ') ρ

/-! # Equivalences for the meta-level API -/

/-- Nested elimination of a scoped formula with free coordinates. -/
theorem nestedScoped_correct {p : Scoped n} {ψ : Formula} {budget : Budget}
    (h : Kernel.nested n (toTree p) budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ p.toPrenex.toProp ρ :=
  (Kernel.nested_correct h ρ).trans ((toTree_correct p ρ).trans (p.toPrenex_correct ρ).symm)

/-- Prenex elimination of a formula with free coordinates. -/
theorem qeParts_correct {p : Prenex n} {ψ : Formula} {budget : Budget}
    (h : Kernel.qe n (kernelParts p).1 (kernelParts p).2 budget = .success ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ p.toProp ρ :=
  (Kernel.qe_correct h ρ).trans (kernelParts_correct p ρ).symm

/-- A prenex residual with free coordinates. -/
theorem qeParts_residual {p : Prenex n} {qs : List Quantifier} {ψ : Formula} {r : Reason}
    {budget : Budget}
    (h : Kernel.qe n (kernelParts p).1 (kernelParts p).2 budget = .residual qs ψ r)
    (ρ : Fin n → ℝ) : Kernel.prenexToProp n qs ψ ρ ↔ p.toProp ρ :=
  (Kernel.qe_residual h ρ).trans (kernelParts_correct p ρ).symm

end Hex.VirtualSubst
