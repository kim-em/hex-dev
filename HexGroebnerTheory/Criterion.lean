/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyu Guo, Hao Shen, Kim Morrison
-/

/-
Copyright (c) 2025 Junyu Guo and Hao Shen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyu Guo, Hao Shen
-/

module

public import HexGroebnerTheory.Standard

public section

/-! Buchberger's criterion with strict LCM-bounded representations. A family is a
Gröbner basis of its span when every S-polynomial is a combination of the
family with all products strictly below the pair LCM. This is the form the pair
criteria produce: such representations need not be division remainders.

The proof adapts the proof of `isGroebnerBasis_iff_isRemainder_sPolynomial_zero`
from [Mathlib PR #29203](https://github.com/leanprover-community/mathlib4/pull/29203)
by Junyu Guo and Hao Shen, revision `cb459855cbe79d8550c86a11220b65ab517810a5`
(see `HexGroebnerTheory/Upstream/Groebner.lean`). Only the final degree estimate
changes: the strict LCM bound replaces the S-polynomial degree bound. -/

namespace HexGroebnerTheory
open MvPolynomial MonomialOrder MonomialOrder.IsRemainder MonomialOrder.IsGroebnerBasis
variable {σ : Type*} {k : Type*} [Field k] {m : MonomialOrder σ}

/-- **Buchberger's criterion** with strict LCM bounds (upstream predicate form). -/
private theorem isGroebnerBasis_of_repBelow (G : Set (MvPolynomial σ k))
    (hsPoly : ∀ g₁ ∈ G, ∀ g₂ ∈ G,
      RepBelow m G (lcmSyn m g₁ g₂) (m.sPolynomial g₁ g₂)) :
    m.IsGroebnerBasis G (Ideal.span G) := by
  classical
  rw [isGroebnerBasis_iff_subset_ideal_and_isRemainder_zero']
  exists Ideal.subset_span
  intro p hp
  wlog! hpne0 : p ≠ 0
  · simp [hpne0]
  simp_rw [isRemainder_def'', add_zero, ← map_add, ← m.withBotDegree_mul,
    m.withBotDegree_le_withBotDegree_iff_of_ne_zero _ hpne0]
  refine ⟨?_, by simp⟩
  apply Submodule.mem_span_iff_exists_finset_subset.mp at hp
  obtain ⟨f₀, G'₀, hG', ⟨hG'subsetG, hsumf⟩⟩ := hp
  by_cases! h : G'₀.sup (fun g ↦ (m.toSyn <| m.degree <| g * (f₀ g))) ≤ m.toSyn (m.degree p)
  · exact ⟨f₀, G'₀, hG', hsumf.symm, by simpa using h⟩
  refine WellFounded.induction_bot WellFoundedLT.toWellFoundedRelation.wf
    (a := G'₀.sup fun g ↦ (m.toSyn <| m.degree <| g * (f₀ g))) (bot := m.toSyn (m.degree p))
    (C := fun a ↦ m.toSyn (m.degree p) ≤ a ∧
      ∃ (f : MvPolynomial σ k → MvPolynomial σ k) (G' : Finset (MvPolynomial σ k)),
        ↑G' ⊆ G ∧
        p = ∑ g ∈ G', (f g) * g ∧
        ∀ g ∈ G', (m.toSyn <| m.degree <| g * f g) ≤ a)
    (fun a ha ⟨ha', ⟨f, G', hG'subsetG, hsumf, h_deg_le⟩⟩ ↦ ?_)
    ⟨le_of_lt h, ⟨f₀, G'₀, hG', hsumf.symm, by apply Finset.le_sup⟩⟩ |>.2
  clear! f₀ G'₀
  wlog hf₀support : ∀ g, g ∉ G' → f g = 0 generalizing f
  · specialize this (fun g ↦ if g ∈ G' then f g else 0); simp_all
  apply lt_of_le_of_ne' ha' at ha
  let degFgEqA g := (m.toSyn <| m.degree <| f g * g) = a
  let lt' g := if degFgEqA g then m.leadingTerm (f g) else 0
  have hp := calc
    p = ∑ g ∈ G', f g * g := hsumf
    _ = ∑ g ∈ G' with degFgEqA g, m.leadingTerm (f g) * g +
        ∑ g ∈ G', (f g - lt' g) * g := by
      simp [← Finset.sum_add_distrib, ← add_mul, ← ite_zero_mul, Finset.sum_filter, -ite_mul, lt']
  have h_a_gt_zero : 0 < a := bot_lt_of_lt ha
  obtain ⟨c, h_sum_sPoly⟩ := m.sPolynomial_decomposition' (d := a) (B := G'.filter degFgEqA)
    (fun g ↦ m.leadingTerm (f g) * g) (by simp_intro .. [degFgEqA, Finset.mem_filter]) <| by
      simp only [← sub_eq_iff_eq_add.mpr hp]
      apply lt_of_le_of_lt m.degree_sub_le
      simp? [ha] says simp only [max_lt_iff, ha, true_and]
      apply lt_of_le_of_lt m.degree_sum_le
      simp only [Finset.sup_lt_iff h_a_gt_zero, lt']
      intro g hg
      wlog h : degFgEqA g
      · simpa [h] using lt_of_le_of_ne (mul_comm g _ ▸ h_deg_le g hg) h
      simp? [h] says simp only [h, ↓reduceIte]
      wlog! +distrib h' : f g - m.leadingTerm (f g) ≠ 0 ∧ g ≠ 0
      · obtain h' | h' := h' <;> simp [h_a_gt_zero, h']
      apply lt_of_le_of_lt' (h_deg_le g hg)
      rw [mul_comm g, m.degree_mul_lt_iff_left_lt_of_ne_zero h'.1 h'.2]
      exact m.degree_sub_leadingTerm_lt_degree (m.degree_ne_zero_of_sub_leadingTerm_ne_zero h'.1)
  conv at h_sum_sPoly =>
    rhs
    simp only [m.sPolynomial_leadingTerm_mul', ← G'.filter degFgEqA |>.sum_coe_sort]
  unfold RepBelow lcmSyn at hsPoly
  replace hsPoly (g₁ g₂ : G'.filter degFgEqA) :=
    hsPoly _ (hG'subsetG <| G'.mem_of_mem_filter _ g₁.2) _
      (hG'subsetG <| G'.mem_of_mem_filter _ g₂.2)
  let q (g₁ g₂ : G'.filter degFgEqA) := (hsPoly g₁ g₂).choose
  have hq (g₁ g₂ : G'.filter degFgEqA) := (hsPoly g₁ g₂).choose_spec
  simp_rw [show _ = q _ _ by unfold q; rfl] at hq
  clear_value q
  have h_q_support_subset_G (g₁ g₂) := (hq g₁ g₂).1
  have hbound (g₁ g₂) := (hq g₁ g₂).2.2
  replace hq (g₁ g₂ : G'.filter degFgEqA) := (hq g₁ g₂).2.1
  let G'' : Finset (MvPolynomial σ k) := G' ∪
    (G'.filter degFgEqA).attach.biUnion fun b₁ ↦
      (G'.filter degFgEqA).attach.biUnion fun b₂ ↦ (q b₁ b₂).support
  conv at hq =>
    ext g₁ g₂
    simp [Finsupp.linearCombination_apply_of_mem_supported
        (l := (q g₁ g₂)) (s := G'')
        (hs := by
          simp? [Finsupp.mem_supported, G''] says
            simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_attach, Set.mem_univ,
              Set.iUnion_true, Finsupp.mem_supported, G'']
          apply Set.subset_union_of_subset_right
          exact Set.subset_iUnion₂_of_subset g₁ g₂ subset_rfl)]
  simp_rw [hq _ _] at h_sum_sPoly
  clear hsPoly
  let c' g₁ g₂ := c g₁ g₂ • (m.leadingCoeff (f g₁) * m.leadingCoeff (f g₂))
  simp_rw [Finset.mul_sum, ← mul_assoc, Finset.smul_sum,
    ← smul_mul_assoc, smul_monomial, Finset.sum_comm (t:=G''), ← Finset.sum_mul,
    show _ = c' _ _ by unfold c'; exact rfl] at h_sum_sPoly
  clear_value c'
  convert_to p = _ + ∑ g ∈ G'', (f g - lt' g) * g using 2 at hp
  · exact Finset.sum_subset (by simp [G'']) (by simp_intro .. [hf₀support, lt'])
  simp_rw [h_sum_sPoly, ← Finset.sum_add_distrib, ← add_mul] at hp
  refine ⟨m.toSyn (m.degree p) ⊔ G''.sup fun g ↦ m.toSyn <| m.degree <| ?f' g * g, (?_ : _ < _),
    by simp, ?f', G'', by simp [G'', hG'subsetG, h_q_support_subset_G], by exact hp, ?le_max⟩
  case le_max =>
    intro h g
    rw [mul_comm]
    exact le_trans (Finset.le_sup (f := fun g ↦ m.toSyn <| m.degree <| ?f' g * g) g) le_sup_right
  clear hp h_sum_sPoly
  simp? [ha, Finset.sup_lt_iff h_a_gt_zero, add_mul] says
    simp only [Finset.univ_eq_attach, add_mul, max_lt_iff, ha, Finset.sup_lt_iff h_a_gt_zero,
      true_and]
  intro g hg'
  apply lt_of_le_of_lt degree_add_le
  apply max_lt
  · simp_rw [Finset.sum_mul]
    refine lt_of_le_of_lt m.degree_sum_le <| (Finset.sup_lt_iff h_a_gt_zero).mpr ?_
    simp? [-Finset.mem_filter, -Subtype.forall] says simp only [Finset.mem_attach, forall_const]
    intro g₁
    refine lt_of_le_of_lt m.degree_sum_le <| (Finset.sup_lt_iff h_a_gt_zero).mpr ?_
    simp? [-Finset.mem_filter, -Subtype.forall] says simp only [Finset.mem_attach, forall_const]
    intro g₂
    rw [mul_assoc]
    by_cases hz : q g₁ g₂ g * g = 0
    · rw [hz, mul_zero, m.degree_zero, map_zero]; exact h_a_gt_zero
    apply lt_of_le_of_lt degree_mul_le
    rw [AddEquiv.map_add]
    refine add_lt_of_add_lt_right ?_ (degree_monomial_le _)
    apply lt_of_lt_of_le (add_lt_add_right (hbound g₁ g₂ g hz) _)
    have hfgg₁ := (G'.mem_filter.mp g₁.2).2
    have hfgg₂ := (G'.mem_filter.mp g₂.2).2
    simp [degFgEqA, eq_comm] at hfgg₁ hfgg₂
    rw [← AddEquiv.map_add, tsub_add_cancel_of_le <| sup_le_sup _ _]
    · simp_all
    · simp [m.degree_mul' <|
        ne_zero_of_degree_ne_zero <| m.toSyn.map_ne_zero_iff.mp <| hfgg₁ ▸ h_a_gt_zero.ne']
    · simp [m.degree_mul' <|
        ne_zero_of_degree_ne_zero <| m.toSyn.map_ne_zero_iff.mp <| hfgg₂ ▸ h_a_gt_zero.ne']
  · wlog h : degFgEqA g
    · by_cases hg'G' : g ∈ G'
      · simp [h, lt', lt_of_le_of_ne (mul_comm (f g) g ▸ h_deg_le g hg'G') h]
      · simp [hg'G', h_a_gt_zero, lt', hf₀support]
    simp? [h, lt'] says simp only [h, ↓reduceIte, lt']
    wlog! +distrib hLTgg' : f g - m.leadingTerm (f g) ≠ 0
    · simp [hLTgg', h_a_gt_zero]
    rw [← h] at ⊢ h_a_gt_zero
    apply ne_of_lt at h_a_gt_zero
    rw [ne_eq, eq_comm, toSyn_eq_zero_iff] at h_a_gt_zero
    obtain ⟨gg'_ne_zero, g_ne_zero⟩ := mul_ne_zero_iff.mp (m.ne_zero_of_degree_ne_zero h_a_gt_zero)
    simp [degree_mul hLTgg' g_ne_zero, degree_mul gg'_ne_zero g_ne_zero,
      m.degree_sub_leadingTerm_lt_degree (m.degree_ne_zero_of_sub_leadingTerm_ne_zero hLTgg')]

variable (m) in
/-- **Buchberger's criterion** with strict LCM bounds: strict representations of
all S-polynomials make a family a Gröbner basis of the ideal it generates. -/
theorem groebner_of_repBelow (G : Set (MvPolynomial σ k))
    (h : ∀ g₁ ∈ G, ∀ g₂ ∈ G, RepBelow m G (lcmSyn m g₁ g₂) (m.sPolynomial g₁ g₂)) :
    IsGroebnerBasis m G (Ideal.span G) :=
  (groebner_iff m G _).mpr (isGroebnerBasis_of_repBelow G h)

variable (m) in
/-- S-polynomials of a Gröbner basis have strict representations below their LCMs. -/
theorem repBelow_of_groebner {G : Set (MvPolynomial σ k)} (h : IsGroebnerBasis m G (Ideal.span G))
    {g₁ g₂ : MvPolynomial σ k} (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) :
    RepBelow m G (lcmSyn m g₁ g₂) (m.sPolynomial g₁ g₂) := by
  classical
  have hr := (buchberger_iff m G).mp h ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
  obtain ⟨⟨q, hs, hf, hdeg⟩, -⟩ := (isRemainder_def' _ _ _).mp hr
  refine ⟨q, hs, by simpa using hf, fun g hg => ?_⟩
  have hgG : g ∈ G := hs (Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hg))
  have key : m.toWithBotSyn (m.withBotDegree (q g * g)) ≤
      m.toWithBotSyn (m.withBotDegree (m.sPolynomial g₁ g₂)) := by
    rw [m.withBotDegree_mul, map_add, add_comm]; exact hdeg g hgG
  rw [withBotDegree_le_withBotDegree_iff] at key
  have hS : m.sPolynomial g₁ g₂ ≠ 0 := fun hS => hg (key.2 hS)
  exact key.1.trans_lt (m.degree_sPolynomial_lt_sup_degree hS)

variable (m) in
/-- **Buchberger's criterion** with strict LCM bounds, as an equivalence. -/
theorem groebner_iff_repBelow (G : Set (MvPolynomial σ k)) :
    IsGroebnerBasis m G (Ideal.span G) ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, RepBelow m G (lcmSyn m g₁ g₂) (m.sPolynomial g₁ g₂) :=
  ⟨fun h _ h₁ _ h₂ => repBelow_of_groebner m h h₁ h₂, groebner_of_repBelow m G⟩

end HexGroebnerTheory
