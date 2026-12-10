/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Groebner

public section

/-! Standard representations strictly below a bound, and the algebra of the
pair criteria. An S-polynomial whose representation lies strictly below its LCM
needs no further reduction. Such representations are closed under the
S-polynomial chain identity (Buchberger's chain criterion) and exist for
coprime leading monomials (Buchberger's product criterion). -/

namespace HexGroebnerTheory
open MvPolynomial
variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)

/-- `f` is a combination of members of `G` whose products all lie strictly
below `d` in the monomial order. -/
@[expose] def RepBelow (G : Set (MvPolynomial σ K)) (d : m.syn) (f : MvPolynomial σ K) : Prop :=
  ∃ q : MvPolynomial σ K →₀ MvPolynomial σ K, ↑q.support ⊆ G ∧
    f = Finsupp.linearCombination (MvPolynomial σ K) id q ∧
    ∀ g, q g * g ≠ 0 → m.toSyn (m.degree (q g * g)) < d

/-- The S-polynomial LCM bound of a pair, in the order's additive model. -/
@[expose] noncomputable def lcmSyn (f g : MvPolynomial σ K) : m.syn :=
  m.toSyn (m.degree f ⊔ m.degree g)

namespace RepBelow
variable {m} {G : Set (MvPolynomial σ K)}

/-- Zero has the empty representation below every bound. -/
theorem zero (d : m.syn) : RepBelow m G d 0 :=
  ⟨0, by simp, by simp, by simp⟩

/-- Raising the bound preserves a representation. -/
theorem mono {d d' : m.syn} {f : MvPolynomial σ K} (h : RepBelow m G d f) (hd : d ≤ d') :
    RepBelow m G d' f := by
  obtain ⟨q, hs, hf, hq⟩ := h
  exact ⟨q, hs, hf, fun g hg => (hq g hg).trans_le hd⟩

/-- Representations below a common bound add. -/
theorem add {d : m.syn} {f₁ f₂ : MvPolynomial σ K} (h₁ : RepBelow m G d f₁)
    (h₂ : RepBelow m G d f₂) : RepBelow m G d (f₁ + f₂) := by
  classical
  obtain ⟨q₁, hs₁, hf₁, hq₁⟩ := h₁
  obtain ⟨q₂, hs₂, hf₂, hq₂⟩ := h₂
  refine ⟨q₁ + q₂, ?_, by rw [map_add, hf₁, hf₂], ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
    exacts [hs₁ h, hs₂ h]
  intro g hg
  rw [Finsupp.add_apply, add_mul] at hg ⊢
  by_cases a : q₁ g * g = 0
  · rw [a, zero_add] at hg ⊢; exact hq₂ g hg
  by_cases b : q₂ g * g = 0
  · rw [b, add_zero] at hg ⊢; exact hq₁ g hg
  exact m.degree_add_le.trans_lt (max_lt (hq₁ g a) (hq₂ g b))

/-- Multiplying a representation by `p` shifts its bound by the degree of `p`. -/
theorem mul {d : m.syn} {f : MvPolynomial σ K} (h : RepBelow m G d f) (p : MvPolynomial σ K) :
    RepBelow m G (m.toSyn (m.degree p) + d) (p * f) := by
  classical
  obtain ⟨q, hs, hf, hq⟩ := h
  refine ⟨p • q, fun x hx => hs (Finsupp.support_smul hx), by rw [map_smul, hf, smul_eq_mul], ?_⟩
  intro g hg
  rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc] at hg ⊢
  have hz : q g * g ≠ 0 := fun hz => hg (by rw [hz, mul_zero])
  exact m.toSyn_degree_mul_le.trans_lt (add_lt_add_right (hq g hz) _)

/-- Negation preserves a representation. -/
theorem neg {d : m.syn} {f : MvPolynomial σ K} (h : RepBelow m G d f) :
    RepBelow m G d (-f) := by
  have := h.mul (C (-1))
  rwa [m.degree_C, map_zero, zero_add, C_neg, C_1, neg_one_mul] at this

/-- Representations below a common bound subtract. -/
theorem sub {d : m.syn} {f₁ f₂ : MvPolynomial σ K} (h₁ : RepBelow m G d f₁)
    (h₂ : RepBelow m G d f₂) : RepBelow m G d (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- S-polynomial representations are symmetric. -/
theorem symm {f g : MvPolynomial σ K}
    (h : RepBelow m G (lcmSyn m f g) (m.sPolynomial f g)) :
    RepBelow m G (lcmSyn m g f) (m.sPolynomial g f) := by
  rw [lcmSyn, sup_comm, m.sPolynomial_antisymm]; exact h.neg

end RepBelow

/-- The S-polynomial chain identity for arbitrary nonzero leading coefficients. -/
theorem spoly_chain' (f g h : MvPolynomial σ K)
    (middle : m.degree h ≤ m.degree f ⊔ m.degree g) :
    C (m.leadingCoeff h) * m.sPolynomial f g =
      monomial ((m.degree f ⊔ m.degree g) - (m.degree f ⊔ m.degree h)) (m.leadingCoeff g) *
        m.sPolynomial f h +
      monomial ((m.degree f ⊔ m.degree g) - (m.degree h ⊔ m.degree g)) (m.leadingCoeff f) *
        m.sPolynomial h g := by
  have left : m.degree f ⊔ m.degree h ≤ m.degree f ⊔ m.degree g :=
    sup_le le_sup_left middle
  have right : m.degree h ⊔ m.degree g ≤ m.degree f ⊔ m.degree g :=
    sup_le middle le_sup_right
  simp only [MonomialOrder.sPolynomial_def, mul_sub, ← mul_assoc,
    monomial_mul_monomial, C_mul_monomial,
    tsub_add_tsub_cancel left le_sup_left, tsub_add_tsub_cancel left le_sup_right,
    tsub_add_tsub_cancel right le_sup_left, tsub_add_tsub_cancel right le_sup_right]
  ring_nf

/-- **Buchberger's chain criterion** for strict representations: a middle
polynomial whose leading monomial divides the pair LCM transfers strict
representations of its two pairs to the original pair. Equal LCMs are allowed. -/
theorem RepBelow.chain {G : Set (MvPolynomial σ K)} {f g h : MvPolynomial σ K} (h0 : h ≠ 0)
    (middle : m.degree h ≤ m.degree f ⊔ m.degree g)
    (left : RepBelow m G (lcmSyn m f h) (m.sPolynomial f h))
    (right : RepBelow m G (lcmSyn m h g) (m.sPolynomial h g)) :
    RepBelow m G (lcmSyn m f g) (m.sPolynomial f g) := by
  have hl : m.degree f ⊔ m.degree h ≤ m.degree f ⊔ m.degree g := sup_le le_sup_left middle
  have hr : m.degree h ⊔ m.degree g ≤ m.degree f ⊔ m.degree g := sup_le middle le_sup_right
  have bound : ∀ (a b : σ →₀ ℕ) (c : K), b ≤ a →
      m.toSyn (m.degree (monomial (a - b) c)) + m.toSyn b ≤ m.toSyn a := by
    intro a b c hba
    calc m.toSyn (m.degree (monomial (a - b) c)) + m.toSyn b
        ≤ m.toSyn (a - b) + m.toSyn b := add_le_add_left (m.degree_monomial_le c) _
      _ = m.toSyn a := by rw [← map_add, tsub_add_cancel_of_le hba]
  have sum := ((left.mul (monomial _ (m.leadingCoeff g))).mono
    (bound _ _ _ hl)).add ((right.mul (monomial _ (m.leadingCoeff f))).mono (bound _ _ _ hr))
  rw [← spoly_chain' m f g h middle] at sum
  have := sum.mul (C (m.leadingCoeff h)⁻¹)
  rwa [m.degree_C, map_zero, zero_add, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.mpr h0), C_1, one_mul] at this

/-- **Buchberger's product criterion**: coprime leading monomials give a strict
representation over the pair itself. -/
theorem RepBelow.coprime {G : Set (MvPolynomial σ K)} {f g : MvPolynomial σ K}
    (hf : f ∈ G) (hg : g ∈ G) (disjoint : m.degree f ⊓ m.degree g = 0) :
    RepBelow m G (lcmSyn m f g) (m.sPolynomial f g) := by
  classical
  by_cases fg : f = g
  · subst fg
    rw [show m.sPolynomial f f = 0 by simp [MonomialOrder.sPolynomial]]
    exact RepBelow.zero _
  have lcm : m.degree f ⊔ m.degree g = m.degree f + m.degree g := by
    ext x
    have := DFunLike.congr_fun disjoint x
    simp only [Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [Finsupp.sup_apply, Finsupp.add_apply]
    omega
  set f' := f - m.leadingTerm f
  set g' := g - m.leadingTerm g
  have spoly : m.sPolynomial f g = -g' * f + f' * g := by
    rw [MonomialOrder.sPolynomial_def, lcm, add_tsub_cancel_left, add_tsub_cancel_right]
    simp only [f', g', MonomialOrder.leadingTerm]
    ring
  let q : MvPolynomial σ K →₀ MvPolynomial σ K := Finsupp.single f (-g') + Finsupp.single g f'
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := Finsupp.support_add hx
    simp only [Finset.mem_union] at hx'
    rcases hx' with hx' | hx'
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx')]; exact hf
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx')]; exact hg
  · simp [q, spoly, Finsupp.linearCombination_single]
  · have low : ∀ (a b : MvPolynomial σ K), a - m.leadingTerm a ≠ 0 →
        m.toSyn (m.degree ((a - m.leadingTerm a) * b)) <
          m.toSyn (m.degree a) + m.toSyn (m.degree b) := by
      intro a b ha
      exact m.toSyn_degree_mul_le.trans_lt (add_lt_add_left
        (m.degree_sub_leadingTerm_lt_degree (m.degree_ne_zero_of_sub_leadingTerm_ne_zero ha)) _)
    intro x hx
    rw [lcmSyn, lcm, map_add]
    simp only [q, Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
    by_cases xf : f = x
    · subst xf
      simp only [Ne.symm fg, ↓reduceIte, add_zero] at hx ⊢
      rw [neg_mul, m.degree_neg, add_comm]
      have : g' ≠ 0 := fun h => hx (by rw [h, neg_zero, zero_mul])
      exact low g f this
    · by_cases xg : g = x
      · subst xg
        simp only [xf, ↓reduceIte, zero_add] at hx ⊢
        have : f' ≠ 0 := fun h => hx (by rw [h, zero_mul])
        exact low f g this
      · simp [xf, xg] at hx

end HexGroebnerTheory
