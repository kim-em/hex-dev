/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Certificate
public import HexVirtualSubstTheory.Soundness

@[expose] public section

/-!
Soundness of the certificate checker: an accepted certificate is equivalent to
the exact elimination, so every accepted output is equivalent to its input.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- The sign of a real as `-1`, `0` or `1`. -/
noncomputable def realSign (x : ℝ) : Int := if x = 0 then 0 else if 0 < x then 1 else -1

theorem sameSign_realSign (x : ℝ) : SameSign ((realSign x : Int) : ℝ) x := by
  unfold realSign
  split_ifs with h0 hp
  · simp [h0, SameSign.refl]
  · exact ⟨by simp [h0], by simp [hp]⟩
  · refine ⟨by simp [h0], ?_⟩
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one]
    constructor
    · intro h; norm_num at h
    · intro h; exact absurd h hp

theorem realSign_mem (x : ℝ) : realSign x ∈ [-1, 0, 1] := by
  unfold realSign; split_ifs <;> simp

theorem signEval_iff (l : List ℝ) (φ : Formula) :
    signEval (fun p => realSign (ev l p)) φ = true ↔ holds l φ := by
  induction φ with
  | atom p c =>
    simp only [signEval, holds, evalCmp_correct]
    exact (sameSign_realSign _).cmp c
  | tt | ff => simp [signEval, holds]
  | not p ih => simp [signEval, holds, ← ih]
  | and p q ihp ihq => simp [signEval, holds, ← ihp, ← ihq]
  | or p q ihp ihq => simp [signEval, holds, ← ihp, ← ihq]

theorem signEval_congr {σ τ : ListPoly → Int} (φ : Formula)
    (h : ∀ p ∈ Formula.polys φ, σ p = τ p) : signEval σ φ = signEval τ φ := by
  induction φ with
  | atom p c => simp only [signEval, h p (by simp [Formula.polys])]
  | tt | ff => rfl
  | not p ih => simp only [signEval, ih (by simpa [Formula.polys] using h)]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [Formula.polys, List.mem_append] at h
    simp only [signEval, ihp fun p hp => h p (.inl hp), ihq fun p hp => h p (.inr hp)]

theorem mem_signVectors {v : List Int} (h : ∀ s ∈ v, s ∈ [-1, 0, 1]) :
    v ∈ signVectors v.length := by
  induction v with
  | nil => simp [signVectors]
  | cons s v ih =>
    simp only [List.length_cons, signVectors, List.mem_flatMap]
    refine ⟨v, ih fun t ht => h t (.tail _ ht), ?_⟩
    have := h s (.head _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp

theorem signOf_map (ps : List ListPoly) (τ : ListPoly → Int) {p : ListPoly} (hp : p ∈ ps) :
    signOf ps (ps.map τ) p = τ p := by
  unfold signOf
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases hq : q = p
    · subst hq; simp
    · have hp' : p ∈ qs := (List.mem_cons.mp hp).resolve_left (Ne.symm hq)
      have hb : (q == p) = false := by simpa using hq
      simp only [hb]
      exact ih hp'

/-- `signEquiv_sound`: sign-table equivalence is equivalence at every point. -/
theorem signEquiv_sound {φ ψ : Formula} {maxRows : Nat} (h : signEquiv φ ψ maxRows = true)
    (l : List ℝ) : holds l φ ↔ holds l ψ := by
  unfold signEquiv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  set ps := dedup (Formula.polys φ ++ Formula.polys ψ)
  let τ := fun p => realSign (ev l p)
  have hv := h.2 (ps.map τ) (by
    simpa using mem_signVectors (v := ps.map τ) fun s hs => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
      exact realSign_mem _)
  have agree : ∀ χ, (∀ p ∈ Formula.polys χ, p ∈ ps) →
      signEval (signOf ps (ps.map τ)) χ = signEval τ χ :=
    fun χ hχ => signEval_congr χ fun p hp => signOf_map ps τ (hχ p hp)
  rw [← signEval_iff, ← signEval_iff]
  change signEval τ φ = true ↔ signEval τ ψ = true
  rw [← agree φ (fun p hp => mem_dedup.mpr (List.mem_append_left _ hp)),
    ← agree ψ (fun p hp => mem_dedup.mpr (List.mem_append_right _ hp)), hv]

namespace Kernel

/-- An accepted output is equivalent to the quantified input. -/
theorem checkElim_sound {q : Quantifier} {n : Nat} {φ ψ : Formula} {budget : Budget}
    {maxRows : Nat} (h : checkElim q n φ ψ budget maxRows = true) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n [q] φ ρ := by
  unfold checkElim at h
  split at h
  · rename_i χ hχ
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [← elimQuant_correct hχ ρ]
    rcases h.2 with rfl | h
    · rfl
    rw [toProp_iff_holds, toProp_iff_holds, ← holds_normalizeAtoms _ ψ,
      ← holds_normalizeAtoms _ χ]
    exact (signEquiv_sound h _).symm
  · cases h

theorem checkPrefix_correct {n : Nat} {qs : List Quantifier} {φ ψ : Formula}
    {cert : List Formula} {budget : Budget} {maxRows : Nat}
    (h : checkPrefix n qs φ cert budget maxRows = some ψ) (ρ : Fin n → ℝ) :
    RealFormula.Kernel.Body.toProp ψ ρ ↔ prenexToProp n qs φ ρ := by
  induction qs generalizing n ψ cert with
  | nil =>
    cases cert with
    | nil =>
      simp only [checkPrefix] at h
      split at h
      · cases h; rfl
      · cases h
    | cons _ _ => simp [checkPrefix] at h
  | cons q qs ih =>
    cases cert with
    | nil => simp [checkPrefix] at h
    | cons ψ' rest =>
      simp only [checkPrefix] at h
      split at h
      · rename_i χ hχ
        split at h
        · rename_i hc
          cases h
          rw [checkElim_sound hc ρ]
          exact prenexToProp_cons q n [] χ φ ρ fun ρ' => ih hχ ρ'
        · cases h
      · cases h

theorem decideCert_sound {qs : List Quantifier} {φ : Formula} {cert : List Formula}
    {budget : Budget} {maxRows : Nat} (h : decideCert qs φ cert budget maxRows = some true)
    (ρ : Fin 0 → ℝ) : prenexToProp 0 qs φ ρ := by
  unfold decideCert at h
  obtain ⟨ψ, hψ, he⟩ := Option.map_eq_some_iff.mp h
  exact (checkPrefix_correct hψ ρ).mp ((evalClosed_correct ψ ρ).mp he)

end Kernel

/-- A certificate decision of `true` proves the sentence. -/
theorem decideCert_correct {p : Sentence} {cert : List Formula} {budget : Budget}
    {maxRows : Nat}
    (h : Kernel.decideCert (kernelParts p).1 (kernelParts p).2 cert budget maxRows = some true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  (kernelParts_correct p ρ).mpr (Kernel.decideCert_sound h ρ)

end Hex.VirtualSubst
