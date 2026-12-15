/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Staircase
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.MvPolynomial.Groebner

public section

/-! # A Gröbner basis certificate from an algebra surjection

Let `G ⊆ I` and let `B` be a finite set of monomials containing the staircase
of `G`, the monomials divisible by no leading monomial of `G`. Division by `G`
shows that the monomials of `B` span `R/I`. If `R/I` maps onto a
`K`-algebra of dimension at least `|B|`, those monomials are linearly
independent modulo `I`, so a member of `I` has a remainder of zero and its
leading monomial is divisible by a leading monomial of `G`: `G` is a Gröbner
basis of `I` (`isGroebnerBasis_of_surjection`).

The algebra used by the certified exit of F4 is `K[t]/(χ)` with
`xᵢ ↦ qᵢ(t)`, which is onto when a polynomial `ℓ` maps to `t`
(`isGroebnerBasis_of_adjoinRoot`). Nothing is assumed of `χ`: it need not be
squarefree or irreducible. -/

namespace HexGroebnerTheory.Macaulay
open MvPolynomial Module

noncomputable section

variable {σ : Type*} {K : Type*} [Field K]

/-- **The surjection certificate.** If `G ⊆ I`, the staircase of `G` lies in the
finite set `B`, and `R/I` maps onto a finite-dimensional `K`-algebra `A` with
`|B| ≤ dim A`, then `G` is a Gröbner basis of `I`. -/
theorem isGroebnerBasis_of_surjection {A : Type*} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (mo : MonomialOrder σ) (G : Set (MvPolynomial σ K))
    (I : Ideal (MvPolynomial σ K)) (hG : G ⊆ I) (B : Finset (σ →₀ ℕ))
    (hB : staircase mo G ⊆ B) (φ : MvPolynomial σ K →ₐ[K] A) (hφ : Function.Surjective φ)
    (hI : ∀ f ∈ I, φ f = 0) (hcard : B.card ≤ finrank K A) :
    IsGroebnerBasis mo G I := by
  classical
  refine ⟨hG, fun h hh h0 => ?_⟩
  by_contra hno
  push Not at hno
  set G' : Set (MvPolynomial σ K) := G \ {0}
  have units : ∀ b ∈ G', IsUnit (mo.leadingCoeff b) := fun b hb =>
    isUnit_iff_ne_zero.mpr (mo.leadingCoeff_ne_zero_iff.mpr hb.2)
  set V := restrictSupport K (B : Set (σ →₀ ℕ))
  -- A remainder by `G'` is supported on the staircase, hence on `B`.
  have hrem : ∀ r : MvPolynomial σ K, (∀ c ∈ r.support, ∀ b ∈ G', ¬ mo.degree b ≤ c) → r ∈ V := by
    intro r hr
    rw [mem_restrictSupport_iff]
    intro c hc
    exact hB fun g hg hg0 => hr c hc g ⟨hg, hg0⟩
  -- The combination part of a division by `G'` lies in `I`.
  have hcomb : ∀ g : G' →₀ MvPolynomial σ K,
      Finsupp.linearCombination _ (fun b : G' => (b : MvPolynomial σ K)) g ∈ I := by
    intro g
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (hG b.2.1)
  let ψ : V →ₗ[K] A := φ.toLinearMap ∘ₗ V.subtype
  have hψ : Function.Surjective ψ := by
    intro a
    obtain ⟨f, rfl⟩ := hφ a
    obtain ⟨g, r, hf, -, hr⟩ := mo.div_set units f
    refine ⟨⟨r, hrem r hr⟩, ?_⟩
    change φ r = φ f
    rw [hf, map_add, hI _ (hcomb g), zero_add]
  have : FiniteDimensional K V := Module.Finite.of_basis (basisRestrictSupport K (B : Set (σ →₀ ℕ)))
  have hV : finrank K V = B.card := by
    rw [finrank_eq_card_basis (basisRestrictSupport K (B : Set (σ →₀ ℕ)))]
    simp
  have hle : finrank K A ≤ finrank K V := LinearMap.finrank_le_finrank_of_surjective hψ
  have hinj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mpr hψ
  -- The remainder of `h` is zero.
  obtain ⟨g, r, hf, hdeg, hr⟩ := mo.div_set units h
  have hr0 : r = 0 := by
    have h1 : ψ ⟨r, hrem r hr⟩ = ψ 0 := by
      change φ r = φ 0
      have := hI h hh
      rw [hf, map_add, hI _ (hcomb g), zero_add] at this
      rw [this, map_zero]
    exact congrArg Subtype.val (hinj h1)
  rw [hr0, add_zero, Finsupp.linearCombination_apply, Finsupp.sum] at hf
  -- Some term of the combination reaches the leading monomial of `h`.
  have hc : (∑ a ∈ g.support, g a • (a : MvPolynomial σ K)).coeff (mo.degree h) ≠ 0 := by
    rw [← hf]; exact mo.leadingCoeff_ne_zero_iff.mpr h0
  rw [coeff_sum] at hc
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [smul_eq_mul, mul_comm] at hb
  have hb0 : (b : MvPolynomial σ K) ≠ 0 := b.2.2
  have hg0 : g b ≠ 0 := by
    rintro e
    rw [e, mul_zero, AddMonoidAlgebra.coeff_zero] at hb
    exact hb rfl
  have h1 : mo.toSyn (mo.degree h) ≤ mo.toSyn (mo.degree ((b : MvPolynomial σ K) * g b)) :=
    mo.le_degree (mem_support_iff.mpr hb)
  have h2 := hdeg b
  have heq : mo.degree ((b : MvPolynomial σ K) * g b) = mo.degree h :=
    mo.toSyn.injective (le_antisymm h2 h1)
  rw [mo.degree_mul hb0 hg0] at heq
  exact hno b b.2.1 hb0 (heq ▸ le_self_add)

/-- **The certificate through `K[t]/(χ)`.** Let `I` be spanned by `S`, `G ⊆ I`
with staircase inside `B`, and `χ ≠ 0` with `|B| ≤ deg χ`. If every member of
`S` vanishes at `xᵢ ↦ qᵢ` modulo `χ`, and `ℓ` maps to `t`, then `G` is a
Gröbner basis of `I`. -/
theorem isGroebnerBasis_of_adjoinRoot (mo : MonomialOrder σ) (G S : Set (MvPolynomial σ K))
    (hG : G ⊆ Ideal.span S) (B : Finset (σ →₀ ℕ)) (hB : staircase mo G ⊆ B)
    {χ : Polynomial K} (hχ : χ ≠ 0) (hcard : B.card ≤ χ.natDegree) (q : σ → AdjoinRoot χ)
    (hS : ∀ f ∈ S, aeval q f = 0) (ℓ : MvPolynomial σ K) (hℓ : aeval q ℓ = AdjoinRoot.root χ) :
    IsGroebnerBasis mo G (Ideal.span S) := by
  let pb := AdjoinRoot.powerBasis hχ
  have : FiniteDimensional K (AdjoinRoot χ) := pb.finite
  have hdim : finrank K (AdjoinRoot χ) = χ.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  refine isGroebnerBasis_of_surjection mo G _ hG B hB (aeval q) ?_ ?_ (by omega)
  · intro a
    obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective a
    refine ⟨Polynomial.aeval ℓ u, ?_⟩
    rw [← Polynomial.aeval_algHom_apply, hℓ, AdjoinRoot.aeval_eq]
  · intro f hf
    refine Submodule.span_induction (fun x hx => hS x hx) (map_zero _) (fun x y _ _ hx hy => ?_)
      (fun a x _ hx => ?_) hf
    · rw [map_add, hx, hy, add_zero]
    · rw [smul_eq_mul, map_mul, hx, mul_zero]

end

end HexGroebnerTheory.Macaulay

/--
info: 'HexGroebnerTheory.Macaulay.isGroebnerBasis_of_adjoinRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Macaulay.isGroebnerBasis_of_adjoinRoot
