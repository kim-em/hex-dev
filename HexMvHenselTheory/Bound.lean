/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHenselTheory.Correspondence
public import HexPolyZTheory.Mignotte
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

public section

/-!
The coefficient bound of the multivariate Hensel lift.

`coeffBound` bounds the coefficients of every shifted factor of a valid
input by the Mignotte bound of the Kronecker image of the shifted target.
The Kronecker substitution sends `x_v` to `X ^ kroneckerWt v`; on the degree
box of the shifted target it is injective on monomials (the Mathlib-free
`kroneckerExponent_inj`), so it preserves the coefficients of every divisor
and the coefficient norm of the target.
-/

namespace HexMvHenselTheory

open Hex
open MvPolynomial

open scoped HexMvPolyTheory

noncomputable section

variable {n : Nat}

/-! # Folds over the canonical support -/

section Fold

variable {k : Nat} {ord : Mono k → Mono k → Ordering} [IsMonomialOrder ord]

/-- Left folds agree when their step functions agree on the elements of the list. -/
private theorem foldl_congr {α β : Type} (f g : α → β → α) (init : α) (L : List β)
    (h : ∀ acc b, b ∈ L → f acc b = g acc b) : L.foldl f init = L.foldl g init := by
  induction L generalizing init with
  | nil => rfl
  | cons b L ih =>
      rw [List.foldl_cons, List.foldl_cons, h init b (by simp)]
      exact ih _ fun acc c hc => h acc c (by simp [hc])

/-- `foldTerms` is the left fold over the monomials of `p` with their coefficients. -/
private theorem foldTerms_eq {α : Type} (f : α → Mono k → Int → α) (init : α)
    (p : MvPoly k Int ord) :
    p.foldTerms f init = p.monomials.foldl (fun acc m => f acc m (MvPoly.coeff m p)) init := by
  rw [MvPoly.foldTerms_eq_foldl_termsList]
  rw [MvPoly.monomials, List.foldl_map]
  apply foldl_congr
  intro acc t ht
  obtain ⟨m, c⟩ := t
  rw [MvPoly.coeff_eq_of_mem_terms p ht]

/-- A natural-number sum fold from `c` is `c` plus the sum of the mapped list. -/
private theorem foldl_add {β : Type} (L : List β) (g : β → ℕ) (c : ℕ) :
    L.foldl (fun acc m => acc + g m) c = c + (L.map g).sum := by
  induction L generalizing c with
  | nil => simp
  | cons x L ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega

/-- A max fold from `c` bounds `c` and every value `g m` for `m` in the list. -/
private theorem le_foldl_max {β : Type} (L : List β) (g : β → ℕ) (c : ℕ) :
    c ≤ L.foldl (fun acc m => max acc (g m)) c ∧
      ∀ m ∈ L, g m ≤ L.foldl (fun acc m => max acc (g m)) c := by
  induction L generalizing c with
  | nil => simp
  | cons x L ih =>
      obtain ⟨h1, h2⟩ := ih (max c (g x))
      refine ⟨(le_max_left _ _).trans h1, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (le_max_right _ _).trans h1
      · exact h2 m hm

end Fold

/-- The squared executable coefficient norm is the sum of squared Mathlib
coefficients. -/
theorem mvCoeffNormSq_eq {cmp : Mono (n + 1) → Mono (n + 1) → Ordering} [IsMonomialOrder cmp]
    (p : MvPoly (n + 1) Int cmp) :
    MvHensel.mvCoeffNormSq p =
      ∑ t ∈ (HexMvPolyTheory.equiv p).support,
        ((HexMvPolyTheory.equiv p).coeff t).natAbs ^ 2 := by
  rw [MvHensel.mvCoeffNormSq, foldTerms_eq, foldl_add, zero_add, HexMvPolyTheory.equiv_apply,
    HexMvPolyTheory.support_toMvPolynomial, Finset.sum_map,
    List.sum_toFinset _ (MvPoly.monomials_nodup p)]
  simp

/-! # Kronecker weights -/

/-- `weightScan` produces one weight per degree bound. -/
private theorem length_weightScan :
    ∀ (L : List ℕ) (c : ℕ), (MvHensel.weightScan L c).length = L.length
  | [], _ => rfl
  | b :: L, c => by simp [MvHensel.weightScan, length_weightScan L]

/-- For a weight list of length `k`, the mixed-radix value `weightedSum W` of the digits `g j`
is `∑ j, g j * W[j]`. -/
private theorem weightedSum_finRange :
    ∀ {k : Nat} (W : List ℕ) (g : Fin k → ℕ), W.length = k →
      MvHensel.weightedSum W ((List.finRange k).map g) = ∑ j, g j * W.getD j 1
  | 0, W, g, _ => by cases W <;> rfl
  | k + 1, [], g, h => by simp at h
  | k + 1, w :: W, g, h => by
      rw [List.finRange_succ, List.map_cons, List.map_map, MvHensel.weightedSum,
        weightedSum_finRange W (g ∘ Fin.succ) (by simpa using h), Fin.sum_univ_succ]
      simp

/-- The Kronecker weight of a variable: one for the main variable and the
mixed-radix weight for a remaining variable. -/
def kroneckerWt (i : Fin (n + 1)) (md : ℕ) (sd : Fin n → ℕ) (v : Fin (n + 1)) : ℕ :=
  Fin.insertNth (α := fun _ => ℕ) i 1 (MvHensel.kroneckerWeight md sd) v

/-- The Kronecker exponent of an exponent vector. -/
def kroneckerExp (i : Fin (n + 1)) (md : ℕ) (sd : Fin n → ℕ) (s : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ v, s v * kroneckerWt i md sd v

/-- The executable Kronecker exponent is `kroneckerExp`. -/
theorem kroneckerExponent_eq (i : Fin (n + 1)) (md : ℕ) (sd : Fin n → ℕ) (u : Mono (n + 1)) :
    MvHensel.kroneckerExponent i md sd u =
      kroneckerExp i md sd (HexMvPolyTheory.monoEquiv u) := by
  rw [MvHensel.kroneckerExponent, MvHensel.kroneckerExponentWith, MvHensel.kroneckerWeights,
    MvHensel.kroneckerBounds, MvHensel.kroneckerDigits, MvHensel.weightScan,
    MvHensel.weightedSum,
    weightedSum_finRange _ _ (by rw [length_weightScan, List.length_map, List.length_finRange]),
    kroneckerExp, Fin.sum_univ_succAbove _ i]
  simp [kroneckerWt, MvHensel.kroneckerWeight, MvHensel.kroneckerWeights,
    MvHensel.kroneckerBounds, MvHensel.weightScan, remainingVar_eq, Mono.degreeOf]

/-- The degree box of the Kronecker substitution. -/
def InBox (i : Fin (n + 1)) (md : ℕ) (sd : Fin n → ℕ) (s : Fin (n + 1) →₀ ℕ) : Prop :=
  s i ≤ md ∧ ∀ j, s (i.succAbove j) ≤ sd j

/-- The Kronecker exponent is injective on the degree box. -/
theorem kroneckerExp_inj {i : Fin (n + 1)} {md : ℕ} {sd : Fin n → ℕ}
    {s t : Fin (n + 1) →₀ ℕ} (hs : InBox i md sd s) (ht : InBox i md sd t)
    (h : kroneckerExp i md sd s = kroneckerExp i md sd t) : s = t := by
  rcases HexMvPolyTheory.monoEquiv.surjective s with ⟨u, rfl⟩
  rcases HexMvPolyTheory.monoEquiv.surjective t with ⟨w, rfl⟩
  rw [← kroneckerExponent_eq, ← kroneckerExponent_eq] at h
  have box : ∀ {x : Mono (n + 1)}, InBox i md sd (HexMvPolyTheory.monoEquiv x) →
      MvHensel.InDegreeBox i md sd x := by
    intro x hx
    refine ⟨by simpa [Mono.degreeOf] using hx.1, fun j => ?_⟩
    rw [remainingVar_eq]
    simpa [Mono.degreeOf] using hx.2 j
  rw [MvHensel.kroneckerExponent_inj i md sd (box hs) (box ht) h]

/-! # The Kronecker substitution -/

/-- The Kronecker substitution `x_v ↦ X ^ kroneckerWt v`. -/
def kronecker (i : Fin (n + 1)) (md : ℕ) (sd : Fin n → ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial ℤ :=
  aeval fun v => Polynomial.X ^ kroneckerWt i md sd v

variable {i : Fin (n + 1)} {md : ℕ} {sd : Fin n → ℕ}

/-- The Kronecker substitution sends the monomial `c * x ^ s` to `C c * X ^ kroneckerExp s`. -/
theorem kronecker_monomial (s : Fin (n + 1) →₀ ℕ) (c : ℤ) :
    kronecker i md sd (monomial s c) = Polynomial.C c * Polynomial.X ^ kroneckerExp i md sd s := by
  rw [kronecker, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Polynomial.algebraMap_eq, kroneckerExp, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← _root_.pow_mul, mul_comm]

/-- The `k`-th coefficient of the Kronecker substitution of `P` is the sum of the coefficients
of `P` at the exponents `t` with `kroneckerExp t = k`. -/
theorem coeff_kronecker (P : MvPolynomial (Fin (n + 1)) ℤ) (k : ℕ) :
    (kronecker i md sd P).coeff k =
      ∑ t ∈ P.support, if k = kroneckerExp i md sd t then P.coeff t else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  simp only [kronecker_monomial, Polynomial.coeff_C_mul_X_pow]

/-- On the degree box the substitution preserves coefficients. -/
theorem coeff_kronecker_of_box {P : MvPolynomial (Fin (n + 1)) ℤ}
    (hP : ∀ t ∈ P.support, InBox i md sd t) {s : Fin (n + 1) →₀ ℕ}
    (hs : InBox i md sd s) :
    (kronecker i md sd P).coeff (kroneckerExp i md sd s) = P.coeff s := by
  rw [coeff_kronecker]
  by_cases hmem : s ∈ P.support
  · rw [Finset.sum_eq_single_of_mem s hmem, ite_eq_left rfl]
    intro t ht hts
    rw [ite_eq_right fun h => absurd (kroneckerExp_inj (hP t ht) hs h.symm) hts]
  · rw [notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun t ht => ?_
    refine ite_eq_right fun h => absurd ?_ hmem
    rw [kroneckerExp_inj hs (hP t ht) h]
    exact ht

/-- Every exponent in the support of the Kronecker substitution of `P` is the Kronecker
exponent of a monomial in the support of `P`. -/
private theorem support_kronecker_subset (P : MvPolynomial (Fin (n + 1)) ℤ) :
    (kronecker i md sd P).support ⊆ P.support.image (kroneckerExp i md sd) := by
  intro k hk
  rw [Polynomial.mem_support_iff, coeff_kronecker] at hk
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Finset.mem_image]
  refine ⟨t, ht, ?_⟩
  by_contra h
  exact hne (ite_eq_right fun h' => absurd h'.symm h)

/-- On the degree box the substitution preserves the Euclidean norm. -/
theorem l2norm_kronecker {P : MvPolynomial (Fin (n + 1)) ℤ}
    (hP : ∀ t ∈ P.support, InBox i md sd t) :
    HexPolyZTheory.l2norm (kronecker i md sd P) =
      Real.sqrt (∑ t ∈ P.support, (P.coeff t : ℝ) ^ 2) := by
  rw [HexPolyZTheory.l2norm]
  congr 1
  rw [Finset.sum_subset (support_kronecker_subset P) fun k _ hk => by
      rw [Polynomial.notMem_support_iff.mp hk]; simp,
    Finset.sum_image fun s hs t ht h => kroneckerExp_inj (hP s hs) (hP t ht) h]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [coeff_kronecker_of_box hP (hP t ht)]

/-- If every monomial of `P` has Kronecker exponent at most `D`, then the Kronecker
substitution of `P` has degree at most `D`. -/
theorem natDegree_kronecker_le {P : MvPolynomial (Fin (n + 1)) ℤ} {D : ℕ}
    (h : ∀ t ∈ P.support, kroneckerExp i md sd t ≤ D) :
    (kronecker i md sd P).natDegree ≤ D := by
  rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  rw [kronecker_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h t ht)

/-- The Kronecker substitution of a nonzero polynomial supported in the degree box is
nonzero. -/
theorem kronecker_ne_zero {P : MvPolynomial (Fin (n + 1)) ℤ}
    (hP : ∀ t ∈ P.support, InBox i md sd t) (h : P ≠ 0) :
    kronecker i md sd P ≠ 0 := by
  obtain ⟨s, hs⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp h)
  intro h0
  have := coeff_kronecker_of_box hP (hP s hs)
  rw [h0, Polynomial.coeff_zero] at this
  exact (mem_support_iff.mp hs) this.symm

/-! # The bound -/

variable {cmp : Mono (n + 1) → Mono (n + 1) → Ordering} [IsMonomialOrder cmp]
  {cmp' : Mono n → Mono n → Ordering} [IsMonomialOrder cmp']

local notation "e" => HexMvPolyTheory.equiv (R := Int) (cmp := cmp)

/-- `MvPoly.degreeOf` corresponds to `MvPolynomial.degreeOf` under the Mathlib equivalence. -/
private theorem degreeOf_eq (v : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    MvPoly.degreeOf v p = (e p).degreeOf v := by
  rw [HexMvPolyTheory.degreeOf_toMvPolynomial, HexMvPolyTheory.equiv_apply]

/-- `coeffBound` bounds every shifted factor of a valid input. -/
theorem boundsFactors_coeffBound {inp : MvHensel.Input n cmp cmp'}
    (h : MvHensel.valid inp = true) :
    MvHensel.BoundsFactors inp (MvHensel.coeffBound inp) := by
  intro fs hfs g hg u
  unfold MvHensel.coeffBound
  simp only
  generalize hi : inp.setup.main = i
  generalize ha : inp.setup.point = a
  generalize hshifted : MvHensel.shift i a inp.target = shifted
  set md := MvPoly.degreeOf i shifted
  set sd : Fin n → ℕ := fun j => MvPoly.degreeOf (MvHensel.remainingVar i j) shifted
  set S := e shifted
  set G := e (MvHensel.shift i a g)
  set D := MvHensel.kroneckerDegreeWith i (MvHensel.kroneckerWeights md sd) shifted
  have hcoeff : MvPoly.coeff u (MvHensel.shift i a g) = G.coeff (HexMvPolyTheory.monoEquiv u) := by
    simp [G, HexMvPolyTheory.equiv_apply]
  rw [hcoeff]
  -- the shifted target is nonzero
  have hT : e inp.target ≠ 0 := by
    intro h0
    apply (MvHensel.valid_spec h).mainDeg
    rw [degreeOf_eq, h0, MvPolynomial.degreeOf_zero]
  have hS : S ≠ 0 := by
    simp only [S, ← hshifted, shift_eq, ne_eq]
    rw [← shiftEquiv_apply, map_eq_zero_iff _ (shiftEquiv i a).injective]
    exact hT
  -- the shifted factor divides the shifted target
  have hdvd : G ∣ S := by
    have h1 : e g ∣ e inp.target := by
      rw [← hfs.2.1, mvProduct_eq]
      exact List.dvd_prod (List.mem_map_of_mem hg)
    simp only [G, S, ← hshifted, shift_eq]
    exact map_dvd (shiftMap i a) h1
  by_cases hG : G = 0
  · rw [hG]
    simp
  obtain ⟨H, hH⟩ := hdvd
  have hH0 : H ≠ 0 := by
    rintro rfl
    exact hS (by rw [hH, mul_zero])
  -- the degree boxes
  have hSbox : ∀ t ∈ S.support, InBox i md sd t := by
    intro t ht
    refine ⟨?_, fun j => ?_⟩
    · rw [show md = S.degreeOf i from degreeOf_eq i shifted]
      exact monomial_le_degreeOf i ht
    · rw [show sd j = S.degreeOf (i.succAbove j) by
        simp only [sd, remainingVar_eq]; exact degreeOf_eq _ shifted]
      exact monomial_le_degreeOf _ ht
  have hGle : ∀ v, G.degreeOf v ≤ S.degreeOf v := by
    intro v
    rw [hH, degreeOf_mul_eq hG hH0]
    exact Nat.le_add_right _ _
  have hGbox : ∀ t ∈ G.support, InBox i md sd t := by
    intro t ht
    refine ⟨?_, fun j => ?_⟩
    · rw [show md = S.degreeOf i from degreeOf_eq i shifted]
      exact (monomial_le_degreeOf i ht).trans (hGle i)
    · rw [show sd j = S.degreeOf (i.succAbove j) by
        simp only [sd, remainingVar_eq]; exact degreeOf_eq _ shifted]
      exact (monomial_le_degreeOf _ ht).trans (hGle _)
  set s := HexMvPolyTheory.monoEquiv u
  by_cases hs : s ∈ G.support
  swap
  · rw [notMem_support_iff.mp hs]
    exact Nat.zero_le _
  -- the Kronecker degree
  have hSdeg : ∀ t ∈ S.support, kroneckerExp i md sd t ≤ D := by
    intro t ht
    rcases HexMvPolyTheory.monoEquiv.surjective t with ⟨w, rfl⟩
    rw [← kroneckerExponent_eq]
    have hD : D = shifted.monomials.foldl (fun acc m =>
        max acc (MvHensel.kroneckerExponentWith i (MvHensel.kroneckerWeights md sd) m)) 0 := by
      simp only [D, MvHensel.kroneckerDegreeWith, foldTerms_eq]
    rw [hD]
    refine (le_foldl_max _
      (fun m => MvHensel.kroneckerExponentWith i (MvHensel.kroneckerWeights md sd) m) 0).2 w ?_
    rw [MvPoly.mem_monomials_iff]
    simpa [S, HexMvPolyTheory.equiv_apply] using ht
  set K := kronecker i md sd
  have hKS : K S ≠ 0 := kronecker_ne_zero hSbox hS
  have hKdvd : K G ∣ K S := map_dvd K ⟨H, hH⟩
  have hKdeg : (K G).natDegree ≤ D :=
    (Polynomial.natDegree_le_of_dvd hKdvd hKS).trans (natDegree_kronecker_le hSdeg)
  have hmig := HexPolyZTheory.mignotte_bound (K S) (K G) hKS hKdvd (kroneckerExp i md sd s)
  rw [coeff_kronecker_of_box hGbox (hGbox s hs), l2norm_kronecker hSbox] at hmig
  -- the norm
  have hnorm : Real.sqrt (∑ t ∈ S.support, (S.coeff t : ℝ) ^ 2) ≤
      (ZPoly.ceilSqrt (MvHensel.mvCoeffNormSq shifted) : ℝ) := by
    have hsum : (∑ t ∈ S.support, (S.coeff t : ℝ) ^ 2) =
        (MvHensel.mvCoeffNormSq shifted : ℝ) := by
      rw [mvCoeffNormSq_eq]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [hsum, ← Real.sqrt_sq (Nat.cast_nonneg (ZPoly.ceilSqrt _))]
    apply Real.sqrt_le_sqrt
    exact_mod_cast ZPoly.le_ceilSqrt_sq _
  have hchoose : ((K G).natDegree.choose (kroneckerExp i md sd s) : ℝ) ≤
      (D.choose (D / 2) : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose _ hKdeg).trans (Nat.choose_le_middle _ _)
  have hfinal : ((G.coeff s).natAbs : ℝ) ≤
      (D.choose (D / 2) : ℝ) * (ZPoly.ceilSqrt (MvHensel.mvCoeffNormSq shifted) : ℝ) :=
    hmig.trans (mul_le_mul hchoose hnorm (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
  rw [HexPolyZTheory.binom_eq_choose]
  exact_mod_cast hfinal


/-- The multivariate Hensel lift, in Mathlib's terms, for a valid input.

* Every certificate `lift` returns is a lift: its factors multiply to the
  target, agree with the images modulo the evaluation ideal, and carry the
  prescribed leading coefficients. It is the only lift, and every shifted
  factor's coefficients lie within `coeffBound`.
* Once the modulus exceeds twice `coeffBound`, `lift` succeeds whenever a lift
  `Fs` exists, and returns `Fs`. -/
theorem lift_spec {inp : MvHensel.Input n cmp cmp'} (hv : MvHensel.valid inp = true) :
    (∀ cert, MvHensel.lift inp = .ok cert →
      IsLift inp (cert.factors.map e) ∧
      (∀ Fs, IsLift inp Fs → cert.factors.map e = Fs) ∧
      ∀ g ∈ cert.factors, ∀ u,
        (MvPoly.coeff u (MvHensel.shift inp.setup.main inp.setup.point g)).natAbs ≤
          MvHensel.coeffBound inp) ∧
    (2 * MvHensel.coeffBound inp < inp.setup.modulus →
      ∀ Fs, IsLift inp Fs → ∃ cert, MvHensel.lift inp = .ok cert ∧ cert.factors.map e = Fs) := by
  have hB := boundsFactors_coeffBound hv
  refine ⟨fun cert hc => ?_, fun hq Fs hF => ?_⟩
  · have hlift := lift_isLift hc
    exact ⟨hlift, fun Fs hF => lift_eq hv hc hF,
      hB cert.factors ((isLiftOf_iff inp _).mpr hlift)⟩
  · have hex : ∃ fs, MvHensel.IsLiftOf inp fs :=
      ⟨Fs.map (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).symm, (isLiftOf_iff inp _).mpr (by
        simpa [List.map_map, Function.comp_def] using hF)⟩
    obtain ⟨cert, hc⟩ := MvHensel.lift_complete hv hB hq hex
    exact ⟨cert, hc, lift_eq hv hc hF⟩

end

end HexMvHenselTheory
