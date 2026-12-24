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

/-- `realSign x`, read in `ℝ`, has the same sign as `x`. -/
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

/-- `realSign x` is one of `-1`, `0`, `1`. -/
theorem realSign_mem (x : ℝ) : realSign x ∈ [-1, 0, 1] := by
  unfold realSign; split_ifs <;> simp

/-- Evaluating a formula under the actual signs of its atom polynomials at `l` decides
its truth at `l`. -/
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
  | iff p q ihp ihq =>
    simp only [signEval, holds, ← ihp, ← ihq]
    cases signEval (fun p => realSign (ev l p)) p <;>
      cases signEval (fun p => realSign (ev l p)) q <;> decide

/-- `signEval` depends only on the signs assigned to the atom polynomials of the formula. -/
theorem signEval_congr {σ τ : ListPoly → Int} (φ : Formula)
    (h : ∀ p ∈ Formula.polys φ, σ p = τ p) : signEval σ φ = signEval τ φ := by
  induction φ with
  | atom p c => simp only [signEval, h p (by simp)]
  | tt | ff => rfl
  | not p ih => simp only [signEval, ih (by simpa using h)]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [Formula.polys_and, Formula.polys_or, Formula.polys_iff, List.mem_append] at h
    simp only [signEval, ihp fun p hp => h p (.inl hp), ihq fun p hp => h p (.inr hp)]

/-- Every list with entries in `-1`, `0`, `1` is a sign vector of length `v.length`, that is,
a member of `signVectors v.length`. -/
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

/-- Pairing the polynomials `ps` with the signs `ps.map τ` assigns `τ p` to each member
`p` of `ps`. -/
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

/-! # Rewrite traces -/

/-- A formula holds exactly when each of its top-level conjuncts holds. -/
theorem holds_conjuncts (l : List ℝ) (φ : Formula) :
    holds l φ ↔ ∀ c ∈ conjuncts φ, holds l c := by
  induction φ with
  | and p q ihp ihq =>
    simp only [holds, conjuncts, List.mem_append, ihp, ihq]
    constructor
    · rintro ⟨hp, hq⟩ c (hc | hc)
      exacts [hp c hc, hq c hc]
    · intro h; exact ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩
  | _ => simp [conjuncts]

/-- `modifyAt` preserves truth at `l` when its rewrite does. -/
theorem modifyAt_holds {l : List ℝ} {f : Formula → Option Formula}
    (hf : ∀ ψ ψ', f ψ = some ψ' → (holds l ψ' ↔ holds l ψ)) :
    ∀ (path : List Nat) (φ φ' : Formula), modifyAt f path φ = some φ' →
      (holds l φ' ↔ holds l φ) := by
  intro path
  induction path with
  | nil => intro φ φ' h; exact hf φ φ' h
  | cons i path ih =>
    intro φ φ' h
    rcases i with _ | _ | i <;> cases φ <;> (try simp only [modifyAt] at h) <;>
      first
        | (obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.mp h
           first
             | exact not_congr (ih _ _ hψ)
             | exact and_congr (ih _ _ hψ) Iff.rfl
             | exact and_congr Iff.rfl (ih _ _ hψ)
             | exact or_congr (ih _ _ hψ) Iff.rfl
             | exact or_congr Iff.rfl (ih _ _ hψ)
             | exact iff_congr (ih _ _ hψ) Iff.rfl
             | exact iff_congr Iff.rfl (ih _ _ hψ))
        | cases h

/-- Evaluation of the combination `Σ hᵢ*gᵢ` is the sum of the products of the
evaluations. -/
theorem ev_combination (l : List ℝ) (gs : List (ListPoly × ListPoly)) :
    ev l (combination gs) = (gs.map fun g => ev l g.2 * ev l g.1).sum := by
  rw [combination, ev_mergeRows, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  simp [ev_mul]

/-- An accepted `scaleAtom` rewrite of an atom preserves its truth at every point. -/
theorem scaleAtom_holds {a b : Int} {q : ListPoly} {ψ ψ' : Formula} (l : List ℝ)
    (h : scaleAtom a b q ψ = some ψ') : holds l ψ' ↔ holds l ψ := by
  cases ψ with
  | atom p c =>
    simp only [scaleAtom] at h
    split at h
    · rename_i hc
      obtain ⟨ha, hb, he⟩ := hc
      cases h
      have hv : (a : ℝ) * ev l p = b * ev l q := by
        rw [← ev_smul, ← ev_smul, ← ev_normalize l (ListPoly.smul a p), he, ev_normalize]
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have hq : ev l q = (a / b : ℝ) * ev l p := by field_simp; linarith
      have hbb : (0 : ℝ) < b * b := mul_self_pos.mpr hb'
      have hdiv : (a / b : ℝ) = (a * b : ℝ) / (b * b) := by field_simp
      simp only [holds]
      split
      · rename_i hab
        have hpos : (0 : ℝ) < a / b := by
          rw [hdiv]; exact div_pos (by exact_mod_cast hab) hbb
        rw [hq]
        exact (sameSign_mul_pos hpos).cmp c
      · rename_i hab
        have hab' : a * b < 0 := by
          rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with h | h
          · exact h
          · exact absurd h hab
        have hneg : (0 : ℝ) < -(a / b) := by
          rw [hdiv, neg_pos]; exact div_neg_of_neg_of_pos (by exact_mod_cast hab') hbb
        rw [negCmp_correct, hq, show -(a / b * ev l p) = -(a / b : ℝ) * ev l p by ring]
        exact (sameSign_mul_pos hneg).cmp c
    · cases h
  | _ => simp [scaleAtom] at h

/-- At a point where every guard `gᵢ` vanishes, an accepted `guardAtom` rewrite of an
atom preserves its truth. -/
theorem guardAtom_holds {gs : List (ListPoly × ListPoly)} {q : ListPoly} {ψ ψ' : Formula}
    {l : List ℝ} (hg : ∀ g ∈ gs, ev l g.1 = 0) (h : guardAtom gs q ψ = some ψ') :
    holds l ψ' ↔ holds l ψ := by
  cases ψ with
  | atom p c =>
    simp only [guardAtom] at h
    split at h
    · rename_i he
      cases h
      have hv : ev l p - ev l q = 0 := by
        rw [← ev_sub, ← ev_normalize, he, ev_normalize, ev_combination]
        exact List.sum_eq_zero fun x hx => by
          obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hx
          simp [hg g hg']
      simp only [holds, show ev l q = ev l p by linarith]
    · cases h
  | _ => simp [guardAtom] at h

/-- An accepted rewrite step preserves the truth of the formula at every point. -/
theorem Step.apply_holds (s : Step) {φ φ' : Formula} (h : s.apply φ = some φ') (l : List ℝ) :
    holds l φ' ↔ holds l φ := by
  cases s with
  | fold path =>
    refine modifyAt_holds (fun ψ ψ' hψ => ?_) path φ φ' h
    cases ψ <;> simp only [Option.some.injEq, reduceCtorEq] at hψ
    subst hψ; simp [holds, ev_normalize]
  | scale path a b q => exact modifyAt_holds (fun _ _ hψ => scaleAtom_holds l hψ) path φ φ' h
  | guarded path inner gs q =>
    refine modifyAt_holds (fun ψ ψ' hψ => ?_) path φ φ' h
    cases ψ <;> simp only [reduceCtorEq] at hψ
    rename_i g body
    split at hψ
    · rename_i hall
      simp only [guardsIn] at hall
      obtain ⟨body', hb, rfl⟩ := Option.map_eq_some_iff.mp hψ
      simp only [holds]
      constructor
      · rintro ⟨hG, hB⟩
        refine ⟨hG, ?_⟩
        have hg : ∀ x ∈ gs, ev l x.1 = 0 := fun x hx => by
          have := List.all_eq_true.mp hall x hx
          obtain ⟨c, hc, he⟩ := List.any_eq_true.mp this
          have := (holds_conjuncts l g).mp hG c hc
          rw [eq_of_beq he] at this
          simpa [holds, Cmp.toProp] using this
        exact (modifyAt_holds (fun _ _ h => guardAtom_holds hg h) inner body body' hb).mp hB
      · rintro ⟨hG, hB⟩
        refine ⟨hG, ?_⟩
        have hg : ∀ x ∈ gs, ev l x.1 = 0 := fun x hx => by
          have := List.all_eq_true.mp hall x hx
          obtain ⟨c, hc, he⟩ := List.any_eq_true.mp this
          have := (holds_conjuncts l g).mp hG c hc
          rw [eq_of_beq he] at this
          simpa [holds, Cmp.toProp] using this
        exact (modifyAt_holds (fun _ _ h => guardAtom_holds hg h) inner body body' hb).mpr hB
    · cases hψ

/-- An accepted rewrite trace preserves the truth of the formula at every point. -/
theorem applyTrace_holds {budget : Budget} : ∀ (ss : List Step) {φ φ' : Formula},
    applyTrace budget ss φ = some φ' → ∀ l, holds l φ' ↔ holds l φ
  | [], _, _, h, _ => by cases h; rfl
  | s :: ss, φ, φ', h, l => by
    simp only [applyTrace] at h
    split at h
    · split at h
      · rename_i χ hχ
        split at h
        · exact (applyTrace_holds ss h l).trans (s.apply_holds hχ l)
        · cases h
      · cases h
    · cases h

namespace Kernel

/-- An accepted output is equivalent to the quantified input. -/
theorem checkElim_sound {q : Quantifier} {n : Nat} {φ : Formula} {p : Proposal}
    {budget : Budget} {maxRows : Nat} (h : checkElim q n φ p budget maxRows = true)
    (ρ : Fin n → ℝ) : RealFormula.Kernel.Body.toProp p.output ρ ↔ prenexToProp n [q] φ ρ := by
  unfold checkElim at h
  split at h
  · rename_i χ hχ
    split at h
    · rename_i χ' hχ'
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      replace h := h.2
      rw [← elimQuant_correct hχ ρ, toProp_iff_holds, toProp_iff_holds,
        ← applyTrace_holds _ hχ']
      rcases h with h | h
      · rw [eq_of_beq h]
      rw [← holds_normalizeAtoms _ p.output, ← holds_normalizeAtoms _ χ']
      exact (signEquiv_sound h _).symm
    · cases h
  · cases h

/-- If `checkPrefix` returns `some ψ`, then `ψ` is equivalent, at every valuation of the `n`
free coordinates, to the prenex formula with prefix `qs` and matrix `φ`. -/
theorem checkPrefix_correct {n : Nat} {qs : List Quantifier} {φ ψ : Formula}
    {cert : List Proposal} {budget : Budget} {maxRows : Nat}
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

/-- If `decideCert` returns `some true` on a certificate, the prenex sentence with
prefix `qs` and matrix `φ` holds. -/
theorem decideCert_sound {qs : List Quantifier} {φ : Formula} {cert : List Proposal}
    {budget : Budget} {maxRows : Nat} (h : decideCert qs φ cert budget maxRows = some true)
    (ρ : Fin 0 → ℝ) : prenexToProp 0 qs φ ρ := by
  unfold decideCert at h
  obtain ⟨ψ, hψ, he⟩ := Option.map_eq_some_iff.mp h
  exact (checkPrefix_correct hψ ρ).mp ((evalClosed_correct ψ ρ).mp he)

end Kernel

/-- A certificate decision of `true` proves the sentence. -/
theorem decideCert_correct {p : Sentence} {cert : List Proposal} {budget : Budget}
    {maxRows : Nat}
    (h : Kernel.decideCert (kernelParts p).1 (kernelParts p).2 cert budget maxRows = some true)
    (ρ : Fin 0 → ℝ) : p.toProp ρ :=
  (kernelParts_correct p ρ).mpr (Kernel.decideCert_sound h ρ)

end Hex.VirtualSubst
