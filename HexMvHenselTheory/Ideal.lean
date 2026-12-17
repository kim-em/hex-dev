/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHenselTheory.Coordinates
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/-!
The evaluation ideal and the box ideal of the multivariate Hensel lift.

The evaluation ideal's residue ring is the univariate polynomial ring in the
main variable (`quotient_evalIdeal`), so lifting along it means what it
appears to mean.  The Mathlib-free congruences `CongrAt` and `BoxCongr` are
stated in shifted coordinates; after undoing the shift they are membership in
the evaluation-ideal power, respectively the box ideal, together with the
working modulus.
-/

namespace HexMvHenselTheory

open Hex
open MvPolynomial

open scoped HexMvPolyTheory

noncomputable section

variable {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering} [IsMonomialOrder cmp]

/-- The evaluation ideal `(x_(i.succAbove j) - a j : j)`. -/
def evalIdeal (i : Fin (n + 1)) (a : Fin n → ℤ) :
    Ideal (MvPolynomial (Fin (n + 1)) ℤ) :=
  Ideal.span (Set.range fun j => X (i.succAbove j) - C (a j))

/-- The box ideal the truncation actually computes with. -/
def boxIdeal (i : Fin (n + 1)) (a : Fin n → ℤ) (d : Fin n → ℕ) :
    Ideal (MvPolynomial (Fin (n + 1)) ℤ) :=
  Ideal.span (Set.range fun j => (X (i.succAbove j) - C (a j)) ^ (d j + 1))

/-! # Monomial ideals together with a modulus -/

section Monomial

variable {σ : Type*}

/-- A monomial whose exponent lies above some exponent in `T` belongs to the ideal spanned by the
monomials of `T`. -/
private theorem monomial_mem_span {T : Set (σ →₀ ℕ)} {s t : σ →₀ ℕ} (ht : t ∈ T)
    (hts : t ≤ s) (c : ℤ) :
    monomial s c ∈ Ideal.span ((fun s => monomial s (1 : ℤ)) '' T) := by
  have : monomial s c = monomial (s - t) c * monomial t 1 := by
    rw [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hts]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, ht, rfl⟩)

/-- Membership in a monomial ideal plus a principal integer ideal is
divisibility of the coefficients outside the monomial ideal. -/
theorem mem_span_monomial_sup (T : Set (σ →₀ ℕ)) (m : ℤ)
    (Q : MvPolynomial σ ℤ) :
    Q ∈ Ideal.span ((fun s => monomial s (1 : ℤ)) '' T) ⊔ Ideal.span {C m} ↔
      ∀ s, (¬ ∃ t ∈ T, t ≤ s) → m ∣ Q.coeff s := by
  constructor
  · intro h s hs
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    have hy0 : y.coeff s = 0 := by
      by_contra hne
      obtain ⟨t, ht, hts⟩ :=
        mem_ideal_span_monomial_image.mp hy s (mem_support_iff.mpr hne)
      exact hs ⟨t, ht, hts⟩
    have hz' : C m ∣ z := Ideal.mem_span_singleton.mp hz
    rw [show (y + z).coeff s = y.coeff s + z.coeff s by simp, hy0, zero_add]
    exact (C_dvd_iff_dvd_coeff m z).mp hz' s
  · intro h
    classical
    let P : (σ →₀ ℕ) → Prop := fun s => ∃ t ∈ T, t ≤ s
    rw [Q.as_sum, ← Finset.sum_filter_add_sum_filter_not Q.support P]
    refine Submodule.add_mem_sup (Ideal.sum_mem _ fun s hs => ?_)
      (Ideal.sum_mem _ fun s hs => ?_)
    · obtain ⟨t, ht, hts⟩ := (Finset.mem_filter.mp hs).2
      exact monomial_mem_span ht hts _
    · obtain ⟨c, hc⟩ := h s (Finset.mem_filter.mp hs).2
      rw [hc, ← C_mul_monomial]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Monomial

/-! # Coordinates at the origin -/

/-- Total degree in the remaining variables. -/
def nonMain (i : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ j, s (i.succAbove j)

/-- A natural-number sum fold from `c` is `c` plus the sum of the mapped list. -/
private theorem foldl_add (f : Fin n → ℕ) (l : List (Fin n)) (c : ℕ) :
    l.foldl (fun d j => d + f j) c = c + (l.map f).sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega

/-- The Mathlib-free non-main degree is `nonMain`. -/
theorem nonMainDegree_eq (i : Fin (n + 1)) (u : Mono (n + 1)) :
    MvHensel.nonMainDegree i u = nonMain i (HexMvPolyTheory.monoEquiv u) := by
  rw [MvHensel.nonMainDegree, foldl_add, zero_add, nonMain, Fin.sum_univ_def]
  simp [remainingVar_eq, Mono.degreeOf]

/-- The total degree in the remaining variables is additive in the exponent. -/
private theorem nonMain_add (i : Fin (n + 1)) (s t : Fin (n + 1) →₀ ℕ) :
    nonMain i (s + t) = nonMain i s + nonMain i t := by
  simp [nonMain, Finset.sum_add_distrib]

/-- A remaining variable has degree one in the remaining variables. -/
private theorem nonMain_single (i : Fin (n + 1)) (j : Fin n) :
    nonMain i (Finsupp.single (i.succAbove j) 1) = 1 := by
  rw [nonMain, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, ite_eq_right fun h => hb (i.succAbove_right_injective h).symm]
  · simp

/-- The total degree in the remaining variables is monotone in the exponent. -/
private theorem nonMain_mono (i : Fin (n + 1)) {s t : Fin (n + 1) →₀ ℕ} (h : s ≤ t) :
    nonMain i s ≤ nonMain i t :=
  Finset.sum_le_sum fun _ _ => h _

/-- The evaluation ideal at the origin is generated by the remaining
variables. -/
theorem evalIdeal_zero (i : Fin (n + 1)) :
    evalIdeal i 0 = Ideal.span (Set.range fun j => (X (i.succAbove j) : MvPolynomial _ ℤ)) := by
  simp [evalIdeal]

/-- Powers of the evaluation ideal at the origin are monomial ideals. -/
theorem evalIdeal_zero_pow (i : Fin (n + 1)) (r : ℕ) :
    evalIdeal i 0 ^ r =
      Ideal.span ((fun s => monomial s (1 : ℤ)) '' {s | r ≤ nonMain i s}) := by
  induction r with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, eq_comm, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ r ih =>
      apply le_antisymm
      · rw [pow_succ, ih, evalIdeal_zero, Ideal.span_mul_span, Ideal.span_le]
        rintro _ ⟨x, ⟨s, hs, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
        show monomial s (1 : ℤ) * X (i.succAbove j) ∈ _
        rw [show (X (i.succAbove j) : MvPolynomial _ ℤ) =
            monomial (Finsupp.single (i.succAbove j) 1) 1 from rfl,
          monomial_mul_monomial, mul_one]
        refine monomial_mem_span (t := s + Finsupp.single (i.succAbove j) 1) ?_ le_rfl 1
        change r + 1 ≤ nonMain i (s + _)
        rw [nonMain_add, nonMain_single]
        exact Nat.succ_le_succ hs
      · rw [Ideal.span_le]
        rintro _ ⟨s, hs, rfl⟩
        have hpos : ∃ j, 0 < s (i.succAbove j) := by
          by_contra h
          push Not at h
          have : nonMain i s = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (h j)
          change r + 1 ≤ nonMain i s at hs
          omega
        obtain ⟨j, hj⟩ := hpos
        let t := s - Finsupp.single (i.succAbove j) 1
        have hst : s = t + Finsupp.single (i.succAbove j) 1 := by
          rw [tsub_add_cancel_of_le]
          rw [Finsupp.single_le_iff]
          exact hj
        have ht : r ≤ nonMain i t := by
          change r + 1 ≤ nonMain i s at hs
          rw [hst, nonMain_add, nonMain_single] at hs
          omega
        show monomial s (1 : ℤ) ∈ _
        rw [hst, monomial_add_single, pow_one, pow_succ, ih]
        refine Ideal.mul_mem_mul (Ideal.subset_span ⟨t, ht, rfl⟩) ?_
        rw [evalIdeal_zero]
        exact Ideal.subset_span ⟨j, rfl⟩

/-- The box ideal at the origin is a monomial ideal. -/
theorem boxIdeal_zero (i : Fin (n + 1)) (d : Fin n → ℕ) :
    boxIdeal i 0 d =
      Ideal.span ((fun s => monomial s (1 : ℤ)) ''
        Set.range fun j => Finsupp.single (i.succAbove j) (d j + 1)) := by
  rw [boxIdeal, ← Set.range_comp]
  congr 1
  ext x
  simp [X_pow_eq_monomial]

/-! # Translation of the ideals to the origin -/

/-- Membership is preserved by mapping along a ring automorphism. -/
private theorem mem_map_equiv {R : Type*} [CommRing R] (f : R ≃+* R) (I : Ideal R) (x : R) :
    x ∈ I ↔ f x ∈ I.map f := by
  rw [← Ideal.comap_symm, Ideal.mem_comap]
  simp

/-- Translation carries the evaluation ideal to the origin. -/
theorem map_evalIdeal (i : Fin (n + 1)) (a : Fin n → ℤ) :
    (evalIdeal i a).map (shiftEquiv i a).toRingEquiv = evalIdeal i 0 := by
  rw [evalIdeal, Ideal.map_span, ← Set.range_comp, evalIdeal]
  congr 2
  funext j
  simp

/-- Translation carries the box ideal to the origin. -/
theorem map_boxIdeal (i : Fin (n + 1)) (a : Fin n → ℤ) (d : Fin n → ℕ) :
    (boxIdeal i a d).map (shiftEquiv i a).toRingEquiv = boxIdeal i 0 d := by
  rw [boxIdeal, Ideal.map_span, ← Set.range_comp, boxIdeal]
  congr 2
  funext j
  simp

/-- Translation maps the ideal generated by the integer `m` to itself. -/
private theorem map_modulus (i : Fin (n + 1)) (a : Fin n → ℤ) (m : ℕ) :
    (Ideal.span {(m : MvPolynomial (Fin (n + 1)) ℤ)}).map
        ((shiftEquiv i a).toRingEquiv :
          MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Fin (n + 1)) ℤ) =
      Ideal.span {C (m : ℤ)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast, ← map_natCast C]

/-- Mapping a translated congruence ideal to the origin. -/
private theorem mem_translate (i : Fin (n + 1)) (a : Fin n → ℤ) (m : ℕ)
    (I J : Ideal (MvPolynomial (Fin (n + 1)) ℤ))
    (hI : I.map (shiftEquiv i a).toRingEquiv = J)
    (p q : MvPoly (n + 1) Int cmp) :
    HexMvPolyTheory.equiv p - HexMvPolyTheory.equiv q ∈
        I ⊔ Ideal.span {(m : MvPolynomial (Fin (n + 1)) ℤ)} ↔
      HexMvPolyTheory.equiv (MvHensel.shift i a p) -
          HexMvPolyTheory.equiv (MvHensel.shift i a q) ∈ J ⊔ Ideal.span {C (m : ℤ)} := by
  rw [mem_map_equiv (shiftEquiv i a).toRingEquiv, Ideal.map_sup, hI, map_modulus,
    map_sub, shift_eq, shift_eq]
  simp only [AlgEquiv.coe_toRingEquiv, shiftEquiv_apply]

/-- Coefficient divisibility of an executable difference. -/
private theorem coeff_forall_iff (P : (Fin (n + 1) →₀ ℕ) → Prop) (m : ℕ)
    (p q : MvPoly (n + 1) Int cmp) :
    (∀ s, P s → (m : ℤ) ∣
        (HexMvPolyTheory.equiv p - HexMvPolyTheory.equiv q).coeff s) ↔
      ∀ u : Mono (n + 1), P (HexMvPolyTheory.monoEquiv u) →
        (MvPoly.coeff u p - MvPoly.coeff u q) % (m : ℤ) = 0 := by
  constructor
  · intro h u hu
    have := h _ hu
    rw [show (HexMvPolyTheory.equiv p - HexMvPolyTheory.equiv q).coeff
        (HexMvPolyTheory.monoEquiv u) = MvPoly.coeff u p - MvPoly.coeff u q by
      simp [HexMvPolyTheory.equiv_apply]] at this
    exact Int.emod_eq_zero_of_dvd this
  · intro h s hs
    rcases HexMvPolyTheory.monoEquiv.surjective s with ⟨u, rfl⟩
    rw [show (HexMvPolyTheory.equiv p - HexMvPolyTheory.equiv q).coeff
        (HexMvPolyTheory.monoEquiv u) = MvPoly.coeff u p - MvPoly.coeff u q by
      simp [HexMvPolyTheory.equiv_apply]]
    exact Int.dvd_of_emod_eq_zero (h u hs)

/-- `CongrAt` in shifted coordinates is congruence modulo the evaluation ideal
power together with the modulus. -/
theorem congrAt_iff (i : Fin (n + 1)) (a : Fin n → ℤ) (k m : ℕ)
    (p q : MvPoly (n + 1) Int cmp) :
    MvHensel.CongrAt i k m (MvHensel.shift i a p) (MvHensel.shift i a q) ↔
      HexMvPolyTheory.equiv p - HexMvPolyTheory.equiv q ∈
        evalIdeal i a ^ (k + 1) ⊔ Ideal.span {(m : MvPolynomial (Fin (n + 1)) ℤ)} := by
  rw [mem_translate i a m _ _ (by rw [Ideal.map_pow, map_evalIdeal]), evalIdeal_zero_pow,
    mem_span_monomial_sup, coeff_forall_iff, MvHensel.CongrAt]
  refine forall_congr' fun u => imp_congr_left ?_
  rw [nonMainDegree_eq]
  constructor
  · rintro h ⟨t, ht, hts⟩
    have := nonMain_mono i hts
    change k + 1 ≤ nonMain i t at ht
    omega
  · intro h
    by_contra hk
    exact h ⟨_, Nat.lt_of_not_le hk, le_rfl⟩

/-- `BoxCongr` in shifted coordinates is congruence modulo the box ideal
together with the modulus. -/
theorem boxCongr_iff (i : Fin (n + 1)) (a : Fin n → ℤ) (d : Fin n → ℕ) (m : ℕ)
    (p q : MvPoly (n + 1) Int cmp) :
    MvHensel.BoxCongr i d m (MvHensel.shift i a p) (MvHensel.shift i a q) ↔
      HexMvPolyTheory.equiv p - HexMvPolyTheory.equiv q ∈
        boxIdeal i a d ⊔ Ideal.span {(m : MvPolynomial (Fin (n + 1)) ℤ)} := by
  rw [mem_translate i a m _ _ (map_boxIdeal i a d), boxIdeal_zero,
    mem_span_monomial_sup, coeff_forall_iff, MvHensel.BoxCongr]
  refine forall_congr' fun u => imp_congr_left ?_
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, not_exists, not_le,
    remainingVar_eq, Mono.degreeOf, HexMvPolyTheory.monoEquiv_apply]
  exact forall_congr' fun j => Nat.lt_succ_iff.symm

/-- Every monomial of non-main degree above `Σ_j d j` lies outside the box,
so a power of the evaluation ideal lies inside the box ideal. -/
theorem evalIdeal_pow_le_boxIdeal (i : Fin (n + 1)) (a : Fin n → ℤ) (d : Fin n → ℕ) :
    evalIdeal i a ^ (∑ j, d j + 1) ≤ boxIdeal i a d := by
  intro x hx
  rw [mem_map_equiv (shiftEquiv i a).toRingEquiv, map_boxIdeal, boxIdeal_zero]
  have hx' := (mem_map_equiv (shiftEquiv i a).toRingEquiv _ x).mp hx
  rw [Ideal.map_pow, map_evalIdeal, evalIdeal_zero_pow] at hx'
  refine (Ideal.span_le.mpr ?_) hx'
  rintro _ ⟨s, hs, rfl⟩
  have hj : ∃ j, d j + 1 ≤ s (i.succAbove j) := by
    by_contra h
    push Not at h
    have : nonMain i s ≤ ∑ j, d j := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (h j)
    change _ ≤ nonMain i s at hs
    omega
  obtain ⟨j, hj⟩ := hj
  exact monomial_mem_span (T := Set.range fun j => Finsupp.single (i.succAbove j) (d j + 1))
    ⟨j, rfl⟩ (Finsupp.single_le_iff.mpr hj) 1

/-! # The residue ring of the evaluation ideal -/

/-- Reinsert a univariate polynomial in the main variable. -/
private def lower (i : Fin (n + 1)) :
    Polynomial ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  Polynomial.aeval (X i)

/-- Evaluating the remaining variables after reinserting a univariate polynomial in `x_i` returns
it. -/
private theorem imageMap_lower (i : Fin (n + 1)) (a : Fin n → ℤ) (f : Polynomial ℤ) :
    imageMap i a (lower i f) = f := by
  change ((imageMap i a).comp (lower i)) f = AlgHom.id ℤ _ f
  congr 1
  apply Polynomial.algHom_ext
  simp [lower]

/-- A polynomial agrees with the reinsertion of its image at `a` modulo the evaluation ideal
at `a`. -/
private theorem sub_lower_mem (i : Fin (n + 1)) (a : Fin n → ℤ)
    (P : MvPolynomial (Fin (n + 1)) ℤ) :
    P - lower i (imageMap i a P) ∈ evalIdeal i a := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
      rw [map_mul, map_mul,
        show p * X k - lower i (imageMap i a p) * lower i (imageMap i a (X k)) =
          (p - lower i (imageMap i a p)) * X k +
            lower i (imageMap i a p) * (X k - lower i (imageMap i a (X k))) by ring]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
      refine Fin.succAboveCases i ?_ (fun j => ?_) k
      · simp [lower]
      · simp only [imageMap_X_succAbove, lower, Polynomial.aeval_C, algebraMap_eq]
        exact Ideal.subset_span ⟨j, rfl⟩

/-- The kernel of evaluating the remaining variables is the evaluation
ideal. -/
theorem ker_imageMap (i : Fin (n + 1)) (a : Fin n → ℤ) :
    RingHom.ker (imageMap i a).toRingHom = evalIdeal i a := by
  apply le_antisymm
  · intro P hP
    have := sub_lower_mem i a P
    rwa [show imageMap i a P = 0 from hP, map_zero, sub_zero] at this
  · rw [evalIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp

/-- The residue ring of the evaluation ideal is the univariate polynomial
ring in the main variable. -/
def quotient_evalIdeal (i : Fin (n + 1)) (a : Fin n → ℤ) :
    (MvPolynomial (Fin (n + 1)) ℤ ⧸ evalIdeal i a) ≃+* Polynomial ℤ :=
  (Ideal.quotEquivOfEq (ker_imageMap i a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (imageMap i a).toRingHom)
      fun f => ⟨lower i f, imageMap_lower i a f⟩)

/-- The residue isomorphism sends a class to the image of a representative. -/
theorem quotient_evalIdeal_mk (i : Fin (n + 1)) (a : Fin n → ℤ)
    (P : MvPolynomial (Fin (n + 1)) ℤ) :
    quotient_evalIdeal i a (Ideal.Quotient.mk _ P) = imageMap i a P := by
  rw [quotient_evalIdeal, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

end

end HexMvHenselTheory
