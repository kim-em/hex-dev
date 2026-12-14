/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Macaulay
public import HexGroebnerTheory.Groebner

public section

/-! # A Gröbner basis certificate from a staircase count

Let `F` be `n` polynomials in `n` variables with `totalDegree (F i) ≤ d i`. Suppose
every member `g` of `G` lies in the Macaulay space of degree `|LM g|`, that is, it
is a combination of monomial multiples `X^u · F i` with `|u| + d i ≤ |LM g|`.
If the monomials divisible by no leading monomial of `G` form a finite set with
`∏ d i` elements, then `G` is a Gröbner basis of the ideal of `F`
(`isGroebnerBasis_of_staircase`).

The theorem holds for every monomial order and every field. It assumes nothing
about the top-degree forms of `F`: the certificate itself forces them to be a
regular sequence. The bounded-representation hypothesis is what F4 maintains
when no new basis element has a leading monomial of degree below the degree of
its round. -/

namespace HexGroebnerTheory.Macaulay
open MvPolynomial Module

noncomputable section

variable {σ : Type*} {K : Type*} [Field K] {m : ℕ}

/-! ## Closure properties of Macaulay spaces -/

theorem space_mono (f : Fin m → MvPolynomial σ K) (d : Fin m → ℕ) {e e' : ℕ} (h : e ≤ e') :
    space K f d e ≤ space K f d e' :=
  Submodule.span_mono (Set.image_mono fun _ hx => le_trans hx h)

theorem self_mem (f : Fin m → MvPolynomial σ K) (d : Fin m → ℕ) (i : Fin m) :
    f i ∈ space K f d (d i) :=
  Submodule.subset_span ⟨(i, 0), by simp [multipliers], by simp⟩

/-- A monomial multiple of a member of the Macaulay space of degree `e` lies in
the Macaulay space of degree `|w| + e`. -/
theorem monomial_mul_mem (f : Fin m → MvPolynomial σ K) (d : Fin m → ℕ) {e : ℕ}
    (w : σ →₀ ℕ) {p : MvPolynomial σ K} (hp : p ∈ space K f d e) :
    monomial w 1 * p ∈ space K f d (w.degree + e) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    refine Submodule.subset_span ⟨(x.1, w + x.2), ?_, ?_⟩
    · show (w + x.2).degree + d x.1 ≤ w.degree + e
      have : x.2.degree + d x.1 ≤ e := hx
      rw [map_add]; omega
    · simp [← mul_assoc, monomial_mul_monomial]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- A multiple `c · f i` with `totalDegree c + d i ≤ e` lies in the Macaulay space. -/
theorem mul_mem (f : Fin m → MvPolynomial σ K) (d : Fin m → ℕ) {e : ℕ} (i : Fin m)
    (c : MvPolynomial σ K) (h : c.totalDegree + d i ≤ e) : c * f i ∈ space K f d e := by
  classical
  rw [c.as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have : monomial β (c.coeff β) * f i = c.coeff β • (monomial β 1 * f i) := by
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, β), ?_, rfl⟩)
  show β.degree + d i ≤ e
  have := degree_le_totalDegree hβ
  omega

theorem space_le_ideal (f : Fin m → MvPolynomial σ K) (d : Fin m → ℕ) (e : ℕ) :
    space K f d e ≤ (Ideal.span (Set.range f)).restrictScalars K := by
  rw [space, Submodule.span_le]
  rintro _ ⟨x, -, rfl⟩
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x.1, rfl⟩)

/-- Every member of the ideal of `f` lies in some Macaulay space. -/
theorem exists_mem_space (f : Fin m → MvPolynomial σ K) (d : Fin m → ℕ)
    {h : MvPolynomial σ K} (hh : h ∈ Ideal.span (Set.range f)) :
    ∃ e₀, ∀ e, e₀ ≤ e → h ∈ space K f d e := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hh
  refine ⟨Finset.univ.sup fun i => (c i).totalDegree + d i, fun e he => ?_⟩
  refine Submodule.sum_mem _ fun i _ => mul_mem f d i (c i) ?_
  exact le_trans (Finset.le_sup (f := fun i => (c i).totalDegree + d i) (Finset.mem_univ i)) he

/-! ## Distinct leading monomials -/

/-- Nonzero polynomials with pairwise distinct leading monomials are linearly
independent. -/
theorem linearIndependent_of_degree (mo : MonomialOrder σ) {ι : Type*} [Fintype ι]
    {v : ι → MvPolynomial σ K} (hv : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => mo.degree (v i)) : LinearIndependent K v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  set S := Finset.univ.filter fun i => c i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i => mo.toSyn (mo.degree (v i))) hS
  have hcoeff : (∑ i, c i • v i).coeff (mo.degree (v i₀)) = 0 := by rw [hc]; simp
  rw [coeff_sum, Finset.sum_eq_single i₀] at hcoeff
  · have hsm : ∀ (a : K) (p : MvPolynomial σ K) (δ : σ →₀ ℕ), (a • p).coeff δ = a * p.coeff δ :=
      fun a p δ => by simp
    rw [hsm] at hcoeff
    have h1 : c i₀ ≠ 0 := by simpa [S] using hi₀
    have h2 : (v i₀).coeff (mo.degree (v i₀)) ≠ 0 := mo.leadingCoeff_ne_zero_iff.mpr (hv i₀)
    exact mul_ne_zero h1 h2 hcoeff
  · intro j _ hj
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hjS : j ∈ S := by simp [S, hcj]
      have hle := hmax j hjS
      have hne' : mo.toSyn (mo.degree (v j)) ≠ mo.toSyn (mo.degree (v i₀)) := fun h =>
        hj (hinj (mo.toSyn.injective h))
      have hsm : ∀ (a : K) (p : MvPolynomial σ K) (δ : σ →₀ ℕ), (a • p).coeff δ = a * p.coeff δ :=
        fun a p δ => by simp
      rw [hsm, mo.coeff_eq_zero_of_lt (lt_of_le_of_ne hle hne'), mul_zero]
  · simp

/-! ## The certificate -/

/-- The staircase of `G`: the monomials divisible by no leading monomial of a
nonzero member of `G`. -/
@[expose] def staircase (mo : MonomialOrder σ) (G : Set (MvPolynomial σ K)) : Set (σ →₀ ℕ) :=
  {α | ∀ g ∈ G, g ≠ 0 → ¬ mo.degree g ≤ α}

/-- **The staircase certificate.** Let `F` be `n` polynomials in `n` variables with
`totalDegree (F i) ≤ d i`, and let every member `g` of `G` lie in the Macaulay
space of degree `|LM g|`. If the staircase of `G` is finite with `∏ d i`
elements, then `G` is a Gröbner basis of the ideal of `F`. -/
theorem isGroebnerBasis_of_staircase {n : ℕ} (mo : MonomialOrder (Fin n))
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (hF : ∀ i, (F i).totalDegree ≤ d i)
    (G : Set (MvPolynomial (Fin n) K)) (hG : ∀ g ∈ G, g ∈ space K F d (mo.degree g).degree)
    (hfin : (staircase mo G).Finite) (hcard : (staircase mo G).ncard = ∏ i, d i) :
    IsGroebnerBasis mo G (Ideal.span (Set.range F)) := by
  classical
  refine ⟨fun g hg => space_le_ideal F d _ (hG g hg), fun h hh h0 => ?_⟩
  by_contra hno
  push Not at hno
  have hB : mo.degree h ∈ staircase mo G := fun g hg hg0 hle => hno g hg hg0 hle
  set B := staircase mo G
  obtain ⟨e₀, he₀⟩ := exists_mem_space F d hh
  set e := max e₀ (max (∑ i, (d i - 1)) (hfin.toFinset.sup fun α => α.degree))
  have hhe : h ∈ space K F d e := he₀ e (le_max_left _ _)
  have hBe : ∀ α ∈ B, α.degree ≤ e := fun α hα =>
    le_trans (Finset.le_sup (f := fun α => α.degree) (hfin.mem_toFinset.mpr hα))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  set Mon := {α : Fin n →₀ ℕ | α.degree ≤ e}
  have hMon : Mon.Finite := Finsupp.finite_of_degree_le e
  -- the monomials of degree at most `e` outside the staircase, with a witness each
  set T := hMon.toFinset.filter fun α => α ∉ B
  have hwit : ∀ α ∈ T, ∃ g ∈ G, g ≠ 0 ∧ mo.degree g ≤ α := by
    intro α hα
    have : α ∉ B := (Finset.mem_filter.mp hα).2
    simp only [B, staircase, Set.mem_ofPred_eq, not_forall, not_not] at this
    obtain ⟨g, hg, hg0, hle⟩ := this
    exact ⟨g, hg, hg0, hle⟩
  choose! g hg using hwit
  set v : Option T → MvPolynomial (Fin n) K := fun o => match o with
    | none => h
    | some α => monomial (α.1 - mo.degree (g α.1)) 1 * g α.1
  have hdeg : ∀ α : T, mo.degree (v (some α)) = α.1 := by
    intro α
    obtain ⟨-, hg0, hle⟩ := hg α.1 α.2
    simp only [v]
    rw [mo.degree_mul (by simp) hg0, mo.degree_monomial]
    simp only [one_ne_zero, ite_false]
    exact tsub_add_cancel_of_le hle
  have hv0 : ∀ o, v o ≠ 0 := by
    rintro (_ | α)
    · exact h0
    · obtain ⟨-, hg0, -⟩ := hg α.1 α.2
      exact mul_ne_zero (by simp) hg0
  have hinj : Function.Injective fun o => mo.degree (v o) := by
    rintro (_ | α) (_ | β) hab
    · rfl
    · simp only [hdeg] at hab
      exact absurd ((Finset.mem_filter.mp β.2).2) (not_not.mpr (hab ▸ hB))
    · simp only [hdeg] at hab
      exact absurd ((Finset.mem_filter.mp α.2).2) (not_not.mpr (hab.symm ▸ hB))
    · simp only [hdeg] at hab
      exact congrArg some (Subtype.ext hab)
  have hli := linearIndependent_of_degree mo hv0 hinj
  have hmem : ∀ o, v o ∈ space K F d e := by
    rintro (_ | α)
    · exact hhe
    · obtain ⟨hgG, -, hle⟩ := hg α.1 α.2
      have h1 := monomial_mul_mem F d (α.1 - mo.degree (g α.1)) (hG _ hgG)
      refine space_mono F d ?_ h1
      have h2 : (α.1 - mo.degree (g α.1)).degree + (mo.degree (g α.1)).degree = α.1.degree := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      have h3 : α.1.degree ≤ e := (hMon.mem_toFinset.mp (Finset.mem_filter.mp α.2).1)
      omega
  have : FiniteDimensional K (space K F d e) :=
    FiniteDimensional.span_of_finite K ((multipliers_finite d e).image _)
  have hcardle : Fintype.card (Option T) ≤ finrank K (space K F d e) :=
    (LinearIndependent.fintype_card_le_finrank (M := space K F d e)
      (b := fun o => ⟨v o, hmem o⟩) (hli.of_comp (space K F d e).subtype))
  have hbound : finrank K (space K F d e) + ∏ i, d i ≤ Mon.ncard :=
    finrank_add_prod_le F d hF e (le_trans (le_max_left _ _) (le_max_right _ _))
  -- `T` is the complement of `B` in the monomials of degree at most `e`
  have hT : T.card + B.ncard = Mon.ncard := by
    have hBsub : B ⊆ Mon := fun α hα => hBe α hα
    rw [Set.ncard_eq_toFinset_card _ hMon, ← Finset.card_filter_add_card_filter_not
      (s := hMon.toFinset) (fun α => α ∉ B), Set.ncard_eq_toFinset_card _ hfin]
    congr 1
    congr 1
    ext α
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, not_not]
    exact ⟨fun h => ⟨hBsub h, h⟩, fun h => h.2⟩
  simp only [Fintype.card_option, Fintype.card_coe] at hcardle
  omega

end

end HexGroebnerTheory.Macaulay
