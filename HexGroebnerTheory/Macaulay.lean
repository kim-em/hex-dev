/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.NoZeroSMulDivisors.Pi

public section

/-! # The complete-intersection bound for filtered Macaulay spaces

For polynomials `f₀, …, f_{m-1}` with `totalDegree fᵢ ≤ dᵢ`, the Macaulay space
of degree `e` is the span of the monomial multiples `X^u · fᵢ` with
`|u| + dᵢ ≤ e`. Its dimension is at most that of the Macaulay space of the pure
powers `x_{ι i}^{dᵢ}` of distinct variables (`finrank_le`). With `n` polynomials
in `n` variables and `e ≥ Σ (dᵢ - 1)`, at least `∏ dᵢ` monomials of degree at
most `e` are missing from its dimension count (`finrank_add_prod_le`).

The proof compares ranks along the family `(1 - t) f + t p` over the fraction
field of `K[t]`. The rank of the Macaulay map can only drop at `t = 0`, and the
rank of the Koszul syzygies `X^w (f_j eᵢ - fᵢ e_j)` can only drop at `t = 1`.
The two ranks sum to at most the number of multipliers, and at the powers the
syzygies account for every multiplier except one per monomial. -/

namespace HexGroebnerTheory.Macaulay
open MvPolynomial Module

noncomputable section

variable {σ : Type*} {m : ℕ}

/-- Multipliers of degree `e`: an index `i` and a monomial `u` with `|u| + d i ≤ e`. -/
@[expose] def multipliers (d : Fin m → ℕ) (e : ℕ) : Set (Fin m × (σ →₀ ℕ)) :=
  {x | x.2.degree + d x.1 ≤ e}

theorem multipliers_finite [Finite σ] (d : Fin m → ℕ) (e : ℕ) :
    (multipliers (σ := σ) d e).Finite := by
  refine ((Set.finite_univ (α := Fin m)).prod (Finsupp.finite_of_degree_le (σ := σ) e)).subset ?_
  intro x hx
  exact ⟨trivial, le_trans (Nat.le_add_right _ _) hx⟩

/-- The Macaulay space of degree `e`: the span of `X^u · f i` over the multipliers. -/
@[expose] def space (R : Type*) [CommRing R] (f : Fin m → MvPolynomial σ R) (d : Fin m → ℕ)
    (e : ℕ) : Submodule R (MvPolynomial σ R) :=
  Submodule.span R ((fun x => monomial x.2 1 * f x.1) '' multipliers d e)

theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem degree_le_totalDegree {R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    {s : σ →₀ ℕ} (h : s ∈ p.support) : s.degree ≤ p.totalDegree :=
  le_totalDegree h

/-! ## Specialisation of linear independence -/

section Specialise
variable {K : Type*} [Field K]

/-- Vectors over `K[t]` whose values at `t = a` are independent are independent. -/
theorem linearIndependent_of_eval {M N : Type*} [AddCommGroup M] [Module (Polynomial K) M]
    [NoZeroSMulDivisors (Polynomial K) M] [AddCommGroup N] [Module K N] (a : K) (ev : M →+ N)
    (hev : ∀ (c : Polynomial K) (x : M), ev (c • x) = c.eval a • ev x)
    {ι : Type*} [Fintype ι] {v : ι → M} (h : LinearIndependent K (ev ∘ v)) :
    LinearIndependent (Polynomial K) v := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  have roots : ∀ g : ι → Polynomial K, ∑ i, g i • v i = 0 → ∀ i, (g i).eval a = 0 := by
    intro g hg
    apply h
    have := congrArg ev hg
    simpa [map_sum, hev] using this
  suffices ∀ N, ∀ g : ι → Polynomial K, (∀ i, (g i).natDegree ≤ N) →
      ∑ i, g i • v i = 0 → ∀ i, g i = 0 by
    intro g hg i
    exact this _ g (fun j => Finset.le_sup (f := fun j => (g j).natDegree) (Finset.mem_univ j)) hg i
  intro N
  induction N with
  | zero =>
    intro g hd hg i
    rw [Polynomial.eq_C_of_natDegree_le_zero (hd i)]
    have := roots g hg i
    rw [Polynomial.eq_C_of_natDegree_le_zero (hd i), Polynomial.eval_C] at this
    simp [this]
  | succ N ih =>
    intro g hd hg i
    have hr := roots g hg
    set q : ι → Polynomial K := fun i => g i /ₘ (Polynomial.X - Polynomial.C a)
    have hq : ∀ i, (Polynomial.X - Polynomial.C a) * q i = g i := fun i =>
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hr i)
    have hsum : (Polynomial.X - Polynomial.C a) • ∑ i, q i • v i = 0 := by
      rw [Finset.smul_sum]
      simpa [← mul_smul, hq] using hg
    have hz : ∑ i, q i • v i = 0 :=
      (smul_eq_zero.mp hsum).resolve_left (Polynomial.X_sub_C_ne_zero a)
    have hqd : ∀ i, (q i).natDegree ≤ N := by
      intro i
      simp only [q]
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C a),
        Polynomial.natDegree_X_sub_C]
      have := hd i
      omega
    rw [← hq i, ih q hqd hz i, mul_zero]

/-- Independence over `K[t]` passes to the fraction field through an injective
`K[t]`-linear map. -/
theorem linearIndependent_fractionRing {M V : Type*} [AddCommGroup M] [Module (Polynomial K) M]
    [AddCommGroup V] [Module (Polynomial K) V] [Module (FractionRing (Polynomial K)) V]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) V]
    (lift : M →ₗ[Polynomial K] V) (hlift : Function.Injective lift)
    {ι : Type*} {v : ι → M} (h : LinearIndependent (Polynomial K) v) :
    LinearIndependent (FractionRing (Polynomial K)) (lift ∘ v) :=
  (LinearIndependent.iff_fractionRing (Polynomial K) (FractionRing (Polynomial K))).mp
    (h.map' lift (LinearMap.ker_eq_bot.mpr hlift))

end Specialise


private theorem noZeroSMulDivisors_mvPolynomial {R : Type*} [CommRing R] [IsDomain R] :
    NoZeroSMulDivisors R (MvPolynomial σ R) :=
  ⟨fun {c x} h => by
    rw [smul_eq_C_mul] at h
    rcases mul_eq_zero.mp h with h | h
    · exact .inl (C_eq_zero.mp h)
    · exact .inr h⟩

attribute [local instance] noZeroSMulDivisors_mvPolynomial

/-! ## The family `(1 - t) f + t p` -/

section Family
variable {K : Type*} [Field K]

/-- Evaluation of the coefficients at `t = a`. -/
abbrev ev (a : K) : MvPolynomial σ (Polynomial K) →+* MvPolynomial σ K :=
  map (Polynomial.evalRingHom a)

theorem ev_smul (a : K) (c : Polynomial K) (x : MvPolynomial σ (Polynomial K)) :
    ev a (c • x) = c.eval a • ev a x := by
  rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]
  rfl

/-- Coefficientwise evaluation at `t = a` of a tuple of polynomials. -/
abbrev evPi (a : K) : (Fin m → MvPolynomial σ (Polynomial K)) →+ (Fin m → MvPolynomial σ K) :=
  AddMonoidHom.compLeft (ev a).toAddMonoidHom (Fin m)

theorem evPi_smul (a : K) (c : Polynomial K) (x : Fin m → MvPolynomial σ (Polynomial K)) :
    evPi a (c • x) = c.eval a • evPi a x := by
  funext k
  exact ev_smul a c (x k)

/-- The inclusion of `K[t]` coefficients into the fraction field. -/
abbrev lift : MvPolynomial σ (Polynomial K) →ₗ[Polynomial K]
    MvPolynomial σ (FractionRing (Polynomial K)) :=
  (mapAlgHom (Algebra.ofId (Polynomial K) (FractionRing (Polynomial K)))).toLinearMap

theorem lift_apply (x : MvPolynomial σ (Polynomial K)) :
    lift x = map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) x := rfl

theorem lift_injective : Function.Injective (lift (σ := σ) (K := K)) :=
  map_injective _ (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)))

/-- The inclusion of `K[t]` coefficients into the fraction field, on tuples. -/
abbrev liftPi : (Fin m → MvPolynomial σ (Polynomial K)) →ₗ[Polynomial K]
    (Fin m → MvPolynomial σ (FractionRing (Polynomial K))) :=
  LinearMap.compLeft lift (Fin m)

theorem liftPi_injective : Function.Injective (liftPi (σ := σ) (K := K) (m := m)) :=
  fun _ _ h => funext fun k => lift_injective (congrFun h k)

/-- The pure powers `x_{ι i}^{d i}`. -/
abbrev powers (ι : Fin m → σ) (d : Fin m → ℕ) (i : Fin m) : MvPolynomial σ K :=
  X (ι i) ^ d i

/-- The family `(1 - t) f + t p` with coefficients in `K[t]`. -/
@[expose] def family (f : Fin m → MvPolynomial σ K) (ι : Fin m → σ) (d : Fin m → ℕ) (i : Fin m) :
    MvPolynomial σ (Polynomial K) :=
  C (1 - Polynomial.X) * map Polynomial.C (f i) + C Polynomial.X * X (ι i) ^ d i

theorem ev_map_C (a : K) (q : MvPolynomial σ K) : ev a (map Polynomial.C q) = q := by
  rw [ev, map_map]
  have : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id K :=
    RingHom.ext fun c => by simp
  rw [this, map_id]

theorem ev_family_zero (f : Fin m → MvPolynomial σ K) (ι : Fin m → σ) (d : Fin m → ℕ)
    (i : Fin m) : ev 0 (family f ι d i) = f i := by
  simp [family, ev_map_C]

theorem ev_family_one (f : Fin m → MvPolynomial σ K) (ι : Fin m → σ) (d : Fin m → ℕ)
    (i : Fin m) : ev 1 (family f ι d i) = powers ι d i := by
  simp [family, ev_map_C]

theorem totalDegree_family (f : Fin m → MvPolynomial σ K) (ι : Fin m → σ) (d : Fin m → ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (i : Fin m) :
    (lift (family f ι d i)).totalDegree ≤ d i := by
  refine le_trans (totalDegree_map_le _ _) ?_
  refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    exact le_trans (totalDegree_map_le _ _) (hf i)
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X_pow _ _).le

end Family

/-! ## The bound -/

section Bound
variable {K : Type*} [Field K] [Fintype σ]

/-- The unit vector of a multiplier: `X^u` in coordinate `i`. -/
abbrev unit (R : Type*) [CommRing R] (x : Fin m × (σ →₀ ℕ)) : Fin m → MvPolynomial σ R :=
  Pi.single x.1 (monomial x.2 1)

/-- The Macaulay map `a ↦ Σ aᵢ gᵢ`. -/
abbrev macaulayMap (R : Type*) [CommRing R] (g : Fin m → MvPolynomial σ R) :
    (Fin m → MvPolynomial σ R) →ₗ[R] MvPolynomial σ R :=
  ∑ i, LinearMap.mulRight R (g i) ∘ₗ LinearMap.proj i

omit [Fintype σ] in
theorem macaulayMap_single {R : Type*} [CommRing R] (g : Fin m → MvPolynomial σ R) (i : Fin m)
    (q : MvPolynomial σ R) : macaulayMap R g (Pi.single i q) = q * g i := by
  classical
  simp only [macaulayMap, LinearMap.sum_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.mulRight_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

omit [Fintype σ] in
/-- A monomial multiple of a polynomial of bounded degree, placed in coordinate `i`,
lies in the span of the unit vectors of the multipliers. -/
theorem single_mem {R : Type*} [CommRing R] (d : Fin m → ℕ) (e : ℕ) (i : Fin m)
    (w : σ →₀ ℕ) (q : MvPolynomial σ R) (k : ℕ) (hq : q.totalDegree ≤ k)
    (he : w.degree + k + d i ≤ e) :
    Pi.single i (monomial w 1 * q) ∈ Submodule.span R (unit R '' multipliers d e) := by
  classical
  have hsum : Pi.single i (monomial w 1 * q) =
      ∑ β ∈ q.support, q.coeff β • unit R (i, w + β) := by
    conv_lhs => rw [q.as_sum]
    rw [Finset.mul_sum]
    have := map_sum (LinearMap.single R (fun _ : Fin m => MvPolynomial σ R) i)
      (fun β => monomial w 1 * monomial β (q.coeff β)) q.support
    simp only [LinearMap.coe_single] at this
    rw [this]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [monomial_mul_monomial, one_mul, unit, ← Pi.single_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [hsum]
  refine Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨(i, w + β), ?_, rfl⟩
  have hb := degree_le_totalDegree hβ
  show (w + β).degree + d i ≤ e
  rw [map_add]
  omega


omit [Fintype σ] in
theorem monomial_mul_X_pow {R : Type*} [CommRing R] (w : σ →₀ ℕ) (s : σ) (k : ℕ) :
    monomial w (1 : R) * X s ^ k = monomial (w + Finsupp.single s k) 1 := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]

omit [Fintype σ] in
open Classical in
theorem unit_coord {R : Type*} [CommRing R] (y x : Fin m × (σ →₀ ℕ)) :
    (unit R y x.1).coeff x.2 = if y = x then 1 else 0 := by
  classical
  obtain ⟨i, u⟩ := y
  obtain ⟨i', u'⟩ := x
  by_cases hi : i = i'
  · subst hi
    by_cases hu : u = u'
    · subst hu; simp
    · simp [hu, coeff_monomial]
  · have : i' ≠ i := Ne.symm hi
    simp [this]
    intro h
    exact absurd h hi

omit [Fintype σ] in
theorem evPi_single (a : K) (i : Fin m) (q : MvPolynomial σ (Polynomial K)) :
    evPi a (Pi.single i q) = Pi.single i (ev a q) := by
  classical
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

omit [Fintype σ] in
theorem liftPi_single (i : Fin m) (q : MvPolynomial σ (Polynomial K)) :
    liftPi (Pi.single i q) = Pi.single i (lift q) := by
  classical
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

omit [Fintype σ] in
/-- Multipliers whose monomial is not divisible by an earlier power. -/
abbrev Rep (ι : Fin m → σ) (d : Fin m → ℕ) (x : Fin m × (σ →₀ ℕ)) : Prop :=
  ∀ k, k < x.1 → x.2 (ι k) < d k

omit [Fintype σ] in
/-- The image monomial `u + d i · [ι i]` of a multiplier at the powers. -/
abbrev image (ι : Fin m → σ) (d : Fin m → ℕ) (x : Fin m × (σ →₀ ℕ)) : σ →₀ ℕ :=
  x.2 + Finsupp.single (ι x.1) (d x.1)

omit [Fintype σ] in
theorem image_injOn {ι : Fin m → σ} (hι : Function.Injective ι) (d : Fin m → ℕ) :
    Set.InjOn (image ι d) {x | Rep ι d x} := by
  classical
  rintro ⟨i, u⟩ hx ⟨i', u'⟩ hy h
  simp only [image] at h
  have key : ∀ {i i' : Fin m} {u u' : σ →₀ ℕ}, Rep ι d (i', u') → i < i' →
      u + Finsupp.single (ι i) (d i) ≠ u' + Finsupp.single (ι i') (d i') := by
    intro i i' u u' hy hlt h
    have := congrArg (· (ι i)) h
    have hne : ι i' ≠ ι i := hι.ne (ne_of_gt hlt)
    simp [hne] at this
    have h2 : u' (ι i) < d i := hy i hlt
    omega
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (key hy hlt)
  · subst heq
    simp only [add_left_inj] at h
    rw [h]
  · exact absurd h.symm (key hx hgt)

/-- Specialisation at `t = 0`: the Macaulay space of `f` has dimension at most that
of the family over the fraction field. -/
theorem finrank_le_family (f : Fin m → MvPolynomial σ K) (ι : Fin m → σ) (d : Fin m → ℕ)
    (e : ℕ) :
    finrank K (space K f d e) ≤ finrank (FractionRing (Polynomial K))
      (space _ (fun i => lift (family f ι d i)) d e) := by
  classical
  set v : Fin m × (σ →₀ ℕ) → MvPolynomial σ K := fun x => monomial x.2 1 * f x.1
  obtain ⟨b, hbt, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := K) (v := v)
    (linearIndepOn_empty K v) (Set.empty_subset (multipliers d e))
  have hbfin : b.Finite := (multipliers_finite d e).subset hbt
  have := hbfin.fintype
  have hsp : space K f d e = Submodule.span K (Set.range fun x : b => v x) := by
    rw [← Set.image_eq_range]
    exact le_antisymm (Submodule.span_le.mpr hspan) (Submodule.span_mono (Set.image_mono hbt))
  have hcard : finrank K (space K f d e) = Fintype.card b := by
    rw [hsp]; exact finrank_span_eq_card hli
  set w : b → MvPolynomial σ (Polynomial K) := fun x => monomial x.1.2 1 * family f ι d x.1.1
  have hw : (ev (σ := σ) (0 : K)).toAddMonoidHom ∘ w = fun x : b => v x := by
    funext x
    simp [w, v, ev_family_zero]
  have hwP : LinearIndependent (Polynomial K) w :=
    linearIndependent_of_eval 0 (ev (σ := σ) (0 : K)).toAddMonoidHom (fun c x => ev_smul 0 c x)
      (by rw [hw]; exact hli)
  have hwL := linearIndependent_fractionRing lift lift_injective hwP
  have : FiniteDimensional (FractionRing (Polynomial K))
      (space _ (fun i => lift (family f ι d i)) d e) :=
    FiniteDimensional.span_of_finite _ ((multipliers_finite d e).image _)
  rw [hcard, ← finrank_span_eq_card hwL]
  refine Submodule.finrank_mono ?_
  rw [Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  refine Submodule.subset_span ⟨x.1, hbt x.2, ?_⟩
  simp [w]

/-- The syzygies of the family: for each multiplier `x` that is not a representative,
`X^w (F_j e_i - F_i e_j)` where `j` is the least index whose power divides the
monomial of `x`. At `t = 1` these are independent kernel vectors, so the kernel of
the Macaulay map of the family has dimension at least the number of
non-representatives. -/
theorem card_le_finrank_ker (f : Fin m → MvPolynomial σ K) {ι : Fin m → σ}
    (hι : Function.Injective ι) (d : Fin m → ℕ) (hf : ∀ i, (f i).totalDegree ≤ d i) (e : ℕ) :
    ((multipliers_finite (σ := σ) d e).toFinset.filter (fun x => ¬ Rep ι d x)).card ≤
      finrank (FractionRing (Polynomial K))
        (LinearMap.ker (macaulayMap _ (fun i => lift (family f ι d i)) ∘ₗ
          (Submodule.span (FractionRing (Polynomial K))
            (unit (FractionRing (Polynomial K)) '' multipliers d e)).subtype)) := by
  classical
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · simp [Finset.eq_empty_of_isEmpty]
  set L := FractionRing (Polynomial K)
  set A := (multipliers_finite (σ := σ) d e).toFinset
  set N := A.filter (fun x => ¬ Rep ι d x)
  set F := family f ι d
  set G : Fin m → MvPolynomial σ L := fun i => lift (F i)
  have hG : ∀ i, (G i).totalDegree ≤ d i := totalDegree_family f ι d hf
  set D := Submodule.span L (unit L '' multipliers d e)
  have : FiniteDimensional L D := FiniteDimensional.span_of_finite L
    ((multipliers_finite d e).image _)
  set ψ := macaulayMap L G ∘ₗ D.subtype
  -- the least index whose power divides the monomial of a non-representative
  have hj : ∀ x ∈ N, ∃ j, d j ≤ x.2 (ι j) ∧ j < x.1 ∧ ∀ k < j, x.2 (ι k) < d k := by
    intro x hx
    have hnot : ¬ Rep ι d x := (Finset.mem_filter.mp hx).2
    simp only [Rep, not_forall, not_lt] at hnot
    obtain ⟨k, hk, hdk⟩ := hnot
    have hne : (Finset.univ.filter fun k => d k ≤ x.2 (ι k)).Nonempty := ⟨k, by simpa using hdk⟩
    set j := (Finset.univ.filter fun k => d k ≤ x.2 (ι k)).min' hne
    have hjmem : d j ≤ x.2 (ι j) := by
      simpa using Finset.min'_mem _ hne
    have hjle : ∀ k, d k ≤ x.2 (ι k) → j ≤ k := fun k hk =>
      Finset.min'_le _ k (by simpa using hk)
    refine ⟨j, hjmem, lt_of_le_of_lt (hjle k hdk) hk, fun k hkj => ?_⟩
    by_contra hc
    exact absurd (hjle k (not_lt.mp hc)) (not_le.mpr hkj)
  choose! J hJ using hj
  set W : Fin m × (σ →₀ ℕ) → σ →₀ ℕ := fun x => x.2 - Finsupp.single (ι (J x)) (d (J x))
  have hW : ∀ x ∈ N, x.2 = W x + Finsupp.single (ι (J x)) (d (J x)) := fun x hx =>
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hJ x hx).1)).symm
  have hdeg : ∀ x ∈ N, (W x).degree + d (J x) + d x.1 ≤ e := by
    intro x hx
    have hxA : x.2.degree + d x.1 ≤ e := by
      have := (Finset.mem_filter.mp hx).1
      simpa [A, multipliers] using this
    have h2 := congrArg Finsupp.degree (hW x hx)
    rw [map_add, Finsupp.degree_single] at h2
    omega
  -- the representative paired with a non-representative
  set R' : Fin m × (σ →₀ ℕ) → Fin m × (σ →₀ ℕ) := fun x =>
    (J x, W x + Finsupp.single (ι x.1) (d x.1))
  have hR' : ∀ x ∈ N, Rep ι d (R' x) := by
    intro x hx k hk
    obtain ⟨-, hjx, hmin⟩ := hJ x hx
    have hkx : ι k ≠ ι x.1 := hι.ne (ne_of_lt (lt_trans hk hjx))
    have hkj : ι k ≠ ι (J x) := hι.ne (ne_of_lt hk)
    have := hmin k hk
    simp only [R', W, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_apply, Ne.symm hkx, Ne.symm hkj, ite_false]
    omega
  -- the syzygies over `K[t]`
  set κ : N → Fin m → MvPolynomial σ (Polynomial K) := fun x =>
    Pi.single x.1.1 (monomial (W x.1) 1 * F (J x.1)) -
      Pi.single (J x.1) (monomial (W x.1) 1 * F x.1.1)
  have hκ1 : ∀ x : N, evPi 1 (κ x) = unit K x.1 - unit K (R' x.1) := by
    intro x
    simp only [κ, map_sub, evPi_single, map_mul, F, ev_family_one]
    rw [show ev (1 : K) (monomial (W x.1) (1 : Polynomial K)) = monomial (W x.1) 1 by simp,
      monomial_mul_X_pow, monomial_mul_X_pow, ← hW x.1 x.2]
  have hindK : LinearIndependent K (fun x : N => unit K x.1 - unit K (R' x.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x'
    have hne : ∀ x : N, R' x.1 ≠ x'.1 := fun x h =>
      (Finset.mem_filter.mp x'.2).2 (h ▸ hR' x.1 x.2)
    set ℓ : (Fin m → MvPolynomial σ K) →+ K :=
      (coeffAddMonoidHom x'.1.2).comp (Pi.evalAddMonoidHom _ x'.1.1)
    have hcoord : ∀ x : N, ℓ (g x • (unit K x.1 - unit K (R' x.1))) =
        if x = x' then g x else 0 := by
      intro x
      have h1 := unit_coord (R := K) x.1 x'.1
      have h2 := unit_coord (R := K) (R' x.1) x'.1
      simp only [hne x, ite_false] at h2
      simp only [ℓ, AddMonoidHom.coe_comp, Function.comp_apply, Pi.evalAddMonoidHom_apply,
        coeffAddMonoidHom_apply, Pi.smul_apply, Pi.sub_apply] at h1 h2 ⊢
      rw [smul_sub, sub_eq_add_neg]
      have h3 : ∀ (c : K) (p : MvPolynomial σ K), (c • p).coeff x'.1.2 = c * p.coeff x'.1.2 :=
        fun c p => by simp
      have h4 : ∀ (p q : MvPolynomial σ K), (p + q).coeff x'.1.2 = p.coeff x'.1.2 + q.coeff x'.1.2 :=
        fun p q => by simp
      have h5 : ∀ (p : MvPolynomial σ K), (-p).coeff x'.1.2 = -p.coeff x'.1.2 :=
        fun p => by simp
      rw [h4, h5, h3, h3, h1, h2]
      by_cases hx : x = x'
      · simp [hx]
      · have : x.1 ≠ x'.1 := fun h => hx (Subtype.ext h)
        simp [hx, this]
    have := congrArg ℓ hg
    rw [map_sum, map_zero] at this
    simp only [hcoord, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this
  have hindP : LinearIndependent (Polynomial K) κ :=
    linearIndependent_of_eval 1 (evPi 1) (evPi_smul 1) (by
      have : (evPi (σ := σ) (m := m) (1 : K)) ∘ κ = fun x : N => unit K x.1 - unit K (R' x.1) :=
        funext hκ1
      rw [this]; exact hindK)
  have hindL := linearIndependent_fractionRing liftPi liftPi_injective hindP
  -- the lifted syzygies lie in the kernel
  have hlift : ∀ x : N, liftPi (κ x) = Pi.single x.1.1 (monomial (W x.1) 1 * G (J x.1)) -
      Pi.single (J x.1) (monomial (W x.1) 1 * G x.1.1) := by
    intro x
    simp [κ, liftPi_single, G]
  have hmemD : ∀ x : N, liftPi (κ x) ∈ D := by
    intro x
    rw [hlift]
    have h := hdeg x.1 x.2
    exact Submodule.sub_mem _
      (single_mem d e _ _ _ _ (hG (J x.1)) (by omega))
      (single_mem d e _ _ _ _ (hG x.1.1) (by omega))
  have hker : ∀ x : N, ψ ⟨liftPi (κ x), hmemD x⟩ = 0 := by
    intro x
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply]
    rw [hlift, map_sub, macaulayMap_single, macaulayMap_single]
    ring
  set y : N → LinearMap.ker ψ := fun x => ⟨⟨liftPi (κ x), hmemD x⟩, hker x⟩
  have hy : LinearIndependent L y := by
    refine LinearIndependent.of_comp (D.subtype ∘ₗ (LinearMap.ker ψ).subtype) ?_
    exact hindL
  have := hy.fintype_card_le_finrank
  simpa [N] using this

/-- **The complete-intersection bound.** Let `ι` pick distinct variables. The
Macaulay space of degree `e` of polynomials `f i` with `totalDegree (f i) ≤ d i`
has dimension at most the number of monomials `u + d i · [ι i]` of the multipliers,
which is the dimension of the Macaulay space of the powers `x_{ι i}^{d i}`. -/
theorem finrank_le_card (f : Fin m → MvPolynomial σ K) (d : Fin m → ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) {ι : Fin m → σ} (hι : Function.Injective ι) (e : ℕ) :
    finrank K (space K f d e) ≤ (image ι d '' multipliers d e).ncard := by
  classical
  set L := FractionRing (Polynomial K)
  set A := (multipliers_finite (σ := σ) d e).toFinset
  have hA : (↑A : Set (Fin m × (σ →₀ ℕ))) = multipliers d e :=
    (multipliers_finite (σ := σ) d e).coe_toFinset
  set G : Fin m → MvPolynomial σ L := fun i => lift (family f ι d i)
  set D := Submodule.span L (unit L '' multipliers d e)
  have : FiniteDimensional L D := FiniteDimensional.span_of_finite L
    ((multipliers_finite (σ := σ) d e).image _)
  set ψ := macaulayMap L G ∘ₗ D.subtype
  have hrange : LinearMap.range ψ = space L G d e := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span, Set.image_image]
    simp only [unit, macaulayMap_single]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hD : finrank L D ≤ A.card := by
    have h := finrank_span_finset_le_card (R := L) (A.image (unit L))
    rw [Finset.coe_image, hA] at h
    exact h.trans Finset.card_image_le
  have ha : finrank K (space K f d e) ≤ finrank L (space L G d e) := finrank_le_family f ι d e
  have hb : (A.filter (fun x => ¬ Rep ι d x)).card ≤ finrank L (LinearMap.ker ψ) :=
    card_le_finrank_ker (K := K) f hι d hf e
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => Rep ι d x)
  have hrep : (A.filter (fun x => Rep ι d x)).card ≤ (image ι d '' multipliers d e).ncard := by
    rw [← hA, ← Finset.coe_image, Set.ncard_coe_finset]
    refine Finset.card_le_card_of_injOn (image ι d) (fun x hx => ?_) ?_
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
    · intro x hx y hy h
      exact image_injOn hι d (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
  rw [hrange] at hrn
  change finrank L (space L G d e) + _ = _ at hrn
  omega

/-- **The complete-intersection bound for `n` polynomials in `n` variables.** In
degree `e ≥ Σ (d i - 1)`, the Macaulay space misses at least `∏ d i` of the
monomials of degree at most `e`. -/
theorem finrank_add_prod_le {n : ℕ} (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (e : ℕ) (he : ∑ i, (d i - 1) ≤ e) :
    finrank K (space K f d e) + ∏ i, d i ≤ {α : Fin n →₀ ℕ | α.degree ≤ e}.ncard := by
  classical
  have h1 := finrank_le_card (σ := Fin n) f d hf (ι := id) Function.injective_id e
  set S := image id d '' multipliers (σ := Fin n) d e
  set box : Set (Fin n →₀ ℕ) := {α | ∀ i, α i < d i}
  have hbox : box.ncard = ∏ i, d i := by
    have : box = (Finsupp.equivFunOnFinite.symm '' (Fintype.piFinset fun i => Finset.range (d i) : Set (Fin n → ℕ))) := by
      ext α
      simp only [box, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
        Finset.mem_range]
      constructor
      · intro h; exact ⟨α, h, by simp⟩
      · rintro ⟨g, hg, rfl⟩ i; simpa using hg i
    rw [this, Set.ncard_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective,
      Set.ncard_coe_finset, Fintype.card_piFinset]
    simp
  have hdisj : Disjoint S box := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ hb
    have := hb x.1
    simp [image] at this
  have hsub : S ∪ box ⊆ {α : Fin n →₀ ℕ | α.degree ≤ e} := by
    rintro α (⟨x, hx, rfl⟩ | hb)
    · show (x.2 + Finsupp.single x.1 (d x.1)).degree ≤ e
      rw [map_add, Finsupp.degree_single]
      exact hx
    · show α.degree ≤ e
      rw [Finsupp.degree_eq_sum]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) he
      have := hb i
      omega
  have hfin : {α : Fin n →₀ ℕ | α.degree ≤ e}.Finite := Finsupp.finite_of_degree_le e
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_union_eq hdisj (hfin.subset (Set.subset_union_left.trans hsub))
    (hfin.subset (Set.subset_union_right.trans hsub)), hbox] at this
  omega

end Bound

end

end HexGroebnerTheory.Macaulay
