/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Echelon
public import HexGroebnerTheory.Reduced

@[expose] public section

/-! Final interreduction of an F4 run. A Gröbner basis with nonzero members is
minimized by discarding every member whose leading monomial is divisible by
the leading monomial of another member (keeping the first of equal leading
monomials). Each remaining member keeps its monic leading term and has its
tail fully reduced by the minimized basis. The result is the reduced Gröbner
basis of the same ideal. -/

noncomputable section
open scoped Classical
open MvPolynomial

namespace HexGroebnerTheory.Reference
variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)

/-- Full reduction of `f` by `G`: cancel the leading term by the first nonzero
member whose leading monomial divides it, or move the leading term to the
result when no member does. -/
def nf (G : List (MvPolynomial σ K)) (f : MvPolynomial σ K) : MvPolynomial σ K :=
  if _h0 : f = 0 then 0 else
  match _h : G.find? (fun g => decide (g ≠ 0 ∧ m.degree g ≤ m.degree f)) with
  | some g =>
    if _h' : f - monomial (m.degree f - m.degree g) (m.leadingCoeff f / m.leadingCoeff g) * g = 0
    then 0
    else nf G (f - monomial (m.degree f - m.degree g) (m.leadingCoeff f / m.leadingCoeff g) * g)
  | none =>
    m.leadingTerm f + if _h' : f - m.leadingTerm f = 0 then 0 else nf G (f - m.leadingTerm f)
termination_by m.toSyn (m.degree f)
decreasing_by
  · have hg := List.find?_some _h
    simp only [decide_eq_true_eq] at hg
    have hc : m.leadingCoeff f / m.leadingCoeff g ≠ 0 :=
      div_ne_zero (m.leadingCoeff_ne_zero_iff.mpr _h0) (m.leadingCoeff_ne_zero_iff.mpr hg.1)
    have hmono : monomial (m.degree f - m.degree g) (m.leadingCoeff f / m.leadingCoeff g) ≠ 0 := by
      simpa using hc
    refine degree_sub_lt m ?_ ?_ _h'
    · simp only [m.degree_mul hmono hg.1, m.degree_monomial, hc, ↓reduceIte,
        tsub_add_cancel_of_le hg.2]
    · rw [m.leadingCoeff_mul, m.leadingCoeff_monomial,
        div_mul_cancel₀ _ (m.leadingCoeff_ne_zero_iff.mpr hg.1)]
  · exact degree_sub_lt m (m.degree_leadingTerm _) (m.leadingCoeff_leadingTerm _) _h'

/-- The normal form of zero is zero. -/
theorem nf_zero (G : List (MvPolynomial σ K)) : nf m G 0 = 0 := by
  rw [nf]; simp

/-- The leading term is supported at the leading monomial. -/
theorem mem_support_leadingTerm {f : MvPolynomial σ K} {c : σ →₀ ℕ}
    (h : c ∈ (m.leadingTerm f).support) : c = m.degree f :=
  Finset.mem_singleton.mp (support_monomial_subset h)

/-- The normal form differs from `f` by an ideal member, has no monomial
divisible by a leading monomial of `G`, and lies below the leading monomial
of `f`. -/
theorem nf_spec (G : List (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    f - nf m G f ∈ Ideal.span {x | x ∈ G} ∧
      (∀ c ∈ (nf m G f).support, ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c) ∧
      ∀ c ∈ (nf m G f).support, m.toSyn c ≤ m.toSyn (m.degree f) := by
  fun_induction nf m G f with
  | case1 => simp
  | case2 f h0 g h h' =>
    refine ⟨?_, by simp, by simp⟩
    rw [sub_zero, sub_eq_zero.mp h']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_of_find?_eq_some h))
  | case3 f h0 g h h' ih =>
    have hg := List.find?_some h
    simp only [decide_eq_true_eq] at hg
    have hc : m.leadingCoeff f / m.leadingCoeff g ≠ 0 :=
      div_ne_zero (m.leadingCoeff_ne_zero_iff.mpr h0) (m.leadingCoeff_ne_zero_iff.mpr hg.1)
    have hmono : monomial (m.degree f - m.degree g) (m.leadingCoeff f / m.leadingCoeff g) ≠ 0 := by
      simpa using hc
    have hlt := degree_sub_lt m (g := monomial (m.degree f - m.degree g)
        (m.leadingCoeff f / m.leadingCoeff g) * g) (f := f)
      (by simp only [m.degree_mul hmono hg.1, m.degree_monomial, hc, ↓reduceIte,
        tsub_add_cancel_of_le hg.2])
      (by rw [m.leadingCoeff_mul, m.leadingCoeff_monomial,
        div_mul_cancel₀ _ (m.leadingCoeff_ne_zero_iff.mpr hg.1)]) h'
    refine ⟨?_, ih.2.1, fun c hc' => (ih.2.2 c hc').trans hlt.le⟩
    have := Ideal.add_mem _ (Ideal.mul_mem_left _ (monomial (m.degree f - m.degree g)
      (m.leadingCoeff f / m.leadingCoeff g))
      (Ideal.subset_span (List.mem_of_find?_eq_some h))) ih.1
    convert this using 1
    ring
  | case4 f h0 h ih =>
    have hirr : ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ m.degree f := fun g hg hg0 hle => by
      have := List.find?_eq_none.mp h g hg
      simp [hg0, hle] at this
    split_ifs with h'
    · rw [add_zero]
      refine ⟨by rw [h']; exact Ideal.zero_mem _, fun c hc => ?_, fun c hc => ?_⟩
      · rw [mem_support_leadingTerm m hc]; exact hirr
      · rw [mem_support_leadingTerm m hc]
    · have ih := ih h'
      have hlt := degree_sub_lt m (m.degree_leadingTerm _) (m.leadingCoeff_leadingTerm _) h'
      refine ⟨?_, fun c hc => ?_, fun c hc => ?_⟩
      · convert ih.1 using 1; ring
      · rcases Finset.mem_union.mp (support_add hc) with hc | hc
        · rw [mem_support_leadingTerm m hc]; exact hirr
        · exact ih.2.1 c hc
      · rcases Finset.mem_union.mp (support_add hc) with hc | hc
        · rw [mem_support_leadingTerm m hc]
        · exact (ih.2.2 c hc).trans hlt.le

/-- Index `i` survives minimization: no other member divides its leading
monomial, except equal leading monomials at later indices. -/
def Kept (G : List (MvPolynomial σ K)) (i : ℕ) : Prop :=
  ¬ ∃ j < G.length, j ≠ i ∧ m.degree (G.getD j 0) ≤ m.degree (G.getD i 0) ∧
    (m.degree (G.getD j 0) ≠ m.degree (G.getD i 0) ∨ j < i)

/-- The minimal basis: members with no proper leading-monomial divisor, the
first of each leading monomial. -/
def minimal (G : List (MvPolynomial σ K)) : List (MvPolynomial σ K) :=
  ((List.range G.length).filter fun i => decide (Kept m G i)).map (G.getD · 0)

/-- A minimal-basis member with monic leading term and fully reduced tail. -/
def reduce (G : List (MvPolynomial σ K)) (g : MvPolynomial σ K) : MvPolynomial σ K :=
  monomial (m.degree g) 1 + (m.leadingCoeff g)⁻¹ • nf m G (g - m.leadingTerm g)

/-- Final interreduction: minimize, then reduce every tail. -/
def interreduce (G : List (MvPolynomial σ K)) : List (MvPolynomial σ K) :=
  (minimal m G).map (reduce m (minimal m G))

/-- Membership in the minimal basis. -/
theorem mem_minimal {G : List (MvPolynomial σ K)} {g : MvPolynomial σ K} :
    g ∈ minimal m G ↔ ∃ i < G.length, Kept m G i ∧ G.getD i 0 = g := by
  simp [minimal, and_assoc]

/-- In-range lookups are members. -/
theorem getD_mem {G : List (MvPolynomial σ K)} {i : ℕ} (h : i < G.length) : G.getD i 0 ∈ G := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- A pointwise-smaller distinct monomial is smaller in the order. -/
theorem toSyn_lt {a b : σ →₀ ℕ} (h : a ≤ b) (hne : a ≠ b) : m.toSyn a < m.toSyn b :=
  lt_of_le_of_ne (m.toSyn_monotone h) (m.toSyn.injective.ne hne)

/-- The minimal basis is a sub-basis, a Gröbner basis of the same ideal, and
its leading monomials are pairwise incomparable. -/
theorem minimal_spec {G : List (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hne : ∀ g ∈ G, g ≠ 0) (hG : IsGroebnerBasis m {x | x ∈ G} I) :
    (∀ g ∈ minimal m G, g ∈ G) ∧ IsGroebnerBasis m {x | x ∈ minimal m G} I ∧
      ∀ g ∈ minimal m G, ∀ h ∈ minimal m G, m.degree h ≤ m.degree g → h = g := by
  have sub : ∀ g ∈ minimal m G, g ∈ G := by
    intro g hg
    obtain ⟨i, hi, -, rfl⟩ := (mem_minimal m).mp hg
    exact getD_mem hi
  refine ⟨sub, ⟨fun g hg => hG.1 (sub g hg), fun f hf hf0 => ?_⟩, ?_⟩
  · obtain ⟨g₀, hg₀, -, hle₀⟩ := hG.2 f hf hf0
    obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hg₀
    let S := (Finset.range G.length).filter fun j => m.degree (G.getD j 0) ≤ m.degree f
    have hS : S.Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, by
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some]⟩⟩
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image
      (fun j => toLex (m.toSyn (m.degree (G.getD j 0)), j)) hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj hmin
    have kept : Kept m G j := by
      rintro ⟨k, hk, hkj, hle, hor⟩
      have := hmin k ⟨hk, hle.trans hj.2⟩
      rw [Prod.Lex.toLex_le_toLex] at this
      rcases hor with hne | hlt
      · have hs := toSyn_lt m hle hne
        rcases this with h | ⟨h, -⟩
        · exact absurd h (not_lt.mpr hs.le)
        · exact absurd h hs.ne'
      · rcases this with h | ⟨h, h'⟩
        · exact absurd h (not_lt.mpr (m.toSyn_monotone hle))
        · omega
    refine ⟨G.getD j 0, (mem_minimal m).mpr ⟨j, hj.1, kept, rfl⟩, ?_, hj.2⟩
    exact hne _ (getD_mem hj.1)
  · intro g hg h hh hle
    obtain ⟨i, hi, ki, rfl⟩ := (mem_minimal m).mp hg
    obtain ⟨j, hj, kj, rfl⟩ := (mem_minimal m).mp hh
    by_cases hij : j = i
    · rw [hij]
    have heq : m.degree (G.getD j 0) = m.degree (G.getD i 0) := by
      by_contra hne
      exact ki ⟨j, hj, hij, hle, Or.inl hne⟩
    have hlt : i < j := by
      by_contra hlt
      exact ki ⟨j, hj, hij, hle, Or.inr (by omega)⟩
    exact absurd ⟨i, hi, Ne.symm hij, heq.symm.le, Or.inr hlt⟩ kj

/-- A reduced member lies in the ideal, keeps the leading monomial with
coefficient one, and its other monomials are irreducible by `G`. -/
theorem reduce_spec {G : List (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hGI : ∀ x ∈ G, x ∈ I) {g : MvPolynomial σ K} (hgI : g ∈ I) (hg : g ≠ 0) :
    reduce m G g ∈ I ∧ m.degree (reduce m G g) = m.degree g ∧
      m.leadingCoeff (reduce m G g) = 1 ∧
      ∀ c ∈ (reduce m G g).support, c = m.degree g ∨ ∀ h ∈ G, h ≠ 0 → ¬ m.degree h ≤ c := by
  set t := g - m.leadingTerm g
  obtain ⟨hmem, hirr, hle⟩ := nf_spec m G t
  have hlc : m.leadingCoeff g ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hg
  set q := (m.leadingCoeff g)⁻¹ • nf m G t
  have hq : ∀ c ∈ q.support, m.toSyn c < m.toSyn (m.degree g) := by
    intro c hc
    have hc' := support_smul hc
    by_cases ht : t = 0
    · rw [ht, nf_zero] at hc'; simp at hc'
    exact (hle c hc').trans_lt (m.degree_sub_leadingTerm_lt_degree
      (m.degree_ne_zero_of_sub_leadingTerm_ne_zero ht))
  have hone : m.degree (monomial (m.degree g) (1 : K)) = m.degree g := by
    simp [m.degree_monomial]
  have hdeg_q : q ≠ 0 → m.toSyn (m.degree q) < m.toSyn (m.degree (monomial (m.degree g) (1 : K))) := by
    intro hq0
    rw [hone]
    exact hq _ (m.degree_mem_support hq0)
  have hred : reduce m G g = monomial (m.degree g) 1 + q := rfl
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · have hsplit : reduce m G g = MvPolynomial.C (m.leadingCoeff g)⁻¹ * (g - (t - nf m G t)) := by
      have : g - (t - nf m G t) = m.leadingTerm g + nf m G t := by simp only [t]; ring
      rw [this, hred, mul_add, MonomialOrder.leadingTerm, C_mul_monomial, inv_mul_cancel₀ hlc]
      simp only [q, smul_eq_C_mul]
    rw [hsplit]
    refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hgI ?_)
    exact (Ideal.span_le.mpr fun x hx => hGI x hx) hmem
  · by_cases hq0 : q = 0
    · rw [hred, hq0, add_zero, hone]
    · rw [hred, m.degree_add_of_lt (hdeg_q hq0), hone]
  · by_cases hq0 : q = 0
    · rw [hred, hq0, add_zero, m.leadingCoeff_monomial]
    · rw [hred, m.leadingCoeff_add_of_lt (hdeg_q hq0), m.leadingCoeff_monomial]
  · rw [hred] at hc
    rcases Finset.mem_union.mp (support_add hc) with hc | hc
    · exact Or.inl (Finset.mem_singleton.mp (support_monomial_subset hc))
    · exact Or.inr (hirr c (support_smul hc))

/-- **Interreduction**: a Gröbner basis with nonzero members becomes the
reduced Gröbner basis of the same ideal. -/
theorem interreduce_spec {G : List (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hne : ∀ g ∈ G, g ≠ 0) (hG : IsGroebnerBasis m {x | x ∈ G} I) :
    IsGroebnerBasis m {x | x ∈ interreduce m G} I ∧ IsReduced m {x | x ∈ interreduce m G} := by
  obtain ⟨sub, hmin, huniq⟩ := minimal_spec m hne hG
  have hI : ∀ x ∈ minimal m G, x ∈ I := fun x hx => hmin.1 hx
  have spec := fun g (hg : g ∈ minimal m G) =>
    reduce_spec m (G := minimal m G) hI (hI g hg) (hne g (sub g hg))
  have mem : ∀ {h}, h ∈ interreduce m G ↔ ∃ g ∈ minimal m G, reduce m (minimal m G) g = h := by
    intro h; simp [interreduce]
  refine ⟨⟨fun h hh => ?_, fun f hf hf0 => ?_⟩, fun h hh => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := mem.mp hh
    exact (spec g hg).1
  · obtain ⟨g, hg, -, hle⟩ := hmin.2 f hf hf0
    obtain ⟨-, hd, hc, -⟩ := spec g hg
    refine ⟨_, mem.mpr ⟨g, hg, rfl⟩, ?_, by rw [hd]; exact hle⟩
    intro h0
    rw [h0, m.leadingCoeff_zero] at hc
    exact zero_ne_one hc
  · obtain ⟨g, hg, rfl⟩ := mem.mp hh
    obtain ⟨-, hd, hc, hsupp⟩ := spec g hg
    refine ⟨fun h0 => by rw [h0, m.leadingCoeff_zero] at hc; exact zero_ne_one hc, hc,
      fun c hcs h' hh' hle => ?_⟩
    obtain ⟨g', hg', rfl⟩ := mem.mp hh'
    obtain ⟨-, hd', -, -⟩ := spec g' hg'
    rw [hd'] at hle
    rcases hsupp c hcs with rfl | hirr
    · rw [huniq g hg g' hg' hle, hd]
      exact ⟨rfl, rfl⟩
    · exact absurd hle (hirr g' hg' (hne g' (sub g' hg')))

end HexGroebnerTheory.Reference
