/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHenselTheory.Irred
public import Mathlib.Algebra.MvPolynomial.Polynomial

public section

/-!
The coordinate maps of the multivariate Hensel lift in Mathlib's language.

For a main variable `i : Fin (n + 1)` the remaining variables are indexed by
`Fin.succAbove i`.  `view i` is the recursive view in the main variable,
`imageMap i a` evaluates the remaining variables at the point `a`, and
`shiftMap i a` translates the remaining variables by `a`.  Each is identified
with its executable counterpart.
-/

namespace HexMvHenselTheory

open Hex
open MvPolynomial

open scoped HexMvPolyTheory

noncomputable section

variable {n : Nat}

/-- The Mathlib-free remaining-variable index is `Fin.succAbove`. -/
theorem remainingVar_eq (i : Fin (n + 1)) (j : Fin n) :
    MvHensel.remainingVar i j = i.succAbove j := by
  apply Fin.ext
  unfold MvHensel.remainingVar
  by_cases h : j.val < i.val
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    rfl

/-- The Mathlib-free removal of the main index inverts `Fin.succAbove`. -/
theorem remainingIndex_succAbove (i : Fin (n + 1)) (j : Fin n)
    (h : i.succAbove j ≠ i) :
    MvHensel.remainingIndex i (i.succAbove j) h = j := by
  have h' : MvHensel.remainingVar i j ≠ i := MvHensel.remainingVar_ne i j
  have := MvHensel.remainingIndex_remainingVar i j h'
  simp only [remainingVar_eq] at this
  exact this

/-- Mathlib's and the computational library's integer `Grind` ring
structures coincide. -/
theorem intRing_eq : CommRing.toGrindCommRing Int = Lean.Grind.instCommRingInt := by
  unfold CommRing.toGrindCommRing Ring.toGrindRing Semiring.toGrindSemiring
    Lean.Grind.instCommRingInt
  dsimp only
  congr
  all_goals first
    | exact proof_irrel_heq _ _
    | (funext n; match n with | 0 => rfl | 1 => rfl | n + 2 => rfl)

/-! # The recursive view in the main variable -/

/-- The recursive view of a polynomial as a univariate polynomial in the
main variable `x_i` with coefficients in the remaining variables, where
`x_(i.succAbove j)` becomes the coefficient variable `X j`. -/
def view (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin n) ℤ) :=
  (renameEquiv ℤ (finSuccEquiv' i)).trans (optionEquivLeft ℤ (Fin n))

/-- The recursive view sends the main variable to the polynomial variable. -/
@[simp] theorem view_X_self (i : Fin (n + 1)) :
    view i (X i) = Polynomial.X := by
  simp [view, finSuccEquiv'_at, optionEquivLeft_X_none]

/-- The recursive view sends a remaining variable to a constant. -/
@[simp] theorem view_X_succAbove (i : Fin (n + 1)) (j : Fin n) :
    view i (X (i.succAbove j)) = Polynomial.C (X j) := by
  simp [view, finSuccEquiv'_succAbove, optionEquivLeft_X_some]

/-- The recursive view is evaluation at the polynomial variable and the
constant coefficient variables. -/
private theorem view_eq_aeval (i : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℤ) :
    view i P = aeval (Fin.insertNth (α := fun _ => Polynomial (MvPolynomial (Fin n) ℤ)) i
      Polynomial.X fun j => Polynomial.C (X j)) P := by
  change (view i).toAlgHom P = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k <;> simp

/-- Monomials of the remaining variables. -/
private theorem prod_X_pow (t : Fin n → ℕ) (c : ℤ) :
    C c * ∏ j, (X j : MvPolynomial (Fin n) ℤ) ^ t j =
      monomial (Finsupp.equivFunOnFinite.symm t) c := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- The univariate view in `x_i` of the monomial `c x^s` is the constant monomial in the remaining
variables times `X ^ s i`. -/
private theorem view_monomial (i : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) (c : ℤ) :
    view i (monomial s c) =
      Polynomial.C (monomial
          (Finsupp.equivFunOnFinite.symm fun j => s (i.succAbove j)) c) *
        Polynomial.X ^ s i := by
  rw [view_eq_aeval, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succAbove _ i, ← prod_X_pow]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    ← Polynomial.C_pow, ← map_prod, Polynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, Polynomial.C_mul]
  ring

/-- Coefficients of the recursive view are coefficients of the source at the
monomial with the main exponent inserted. -/
theorem coeff_view (i : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℤ)
    (k : ℕ) (m : Mono n) :
    ((view i P).coeff k).coeff (HexMvPolyTheory.monoEquiv m) =
      P.coeff (HexMvPolyTheory.monoEquiv (MvPoly.insertVar i k m)) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
      rw [view_monomial, Polynomial.coeff_C_mul_X_pow, coeff_monomial]
      have key :
          s = HexMvPolyTheory.monoEquiv (MvPoly.insertVar i k m) ↔
            k = s i ∧
              Finsupp.equivFunOnFinite.symm (fun j => s (i.succAbove j)) =
                HexMvPolyTheory.monoEquiv m := by
        simp only [Finsupp.ext_iff, HexMvPolyTheory.monoEquiv_apply,
          Finsupp.coe_equivFunOnFinite_symm]
        constructor
        · intro h
          refine ⟨?_, fun j => ?_⟩
          · have := h i
            rw [this]
            exact (MvPoly.degreeOf_insertVar i k m).symm
          · rw [h, ← remainingVar_eq]
            exact MvHensel.Frame.degreeOf_insertVar_remaining i k m j
        · rintro ⟨hk, h⟩ x
          refine Fin.succAboveCases i ?_ (fun j => ?_) x
          · rw [hk]
            exact (MvPoly.degreeOf_insertVar i (s i) m).symm
          · rw [h, ← remainingVar_eq]
            exact (MvHensel.Frame.degreeOf_insertVar_remaining i k m j).symm
      split_ifs with hk hs hs
      · rw [coeff_monomial, ite_eq_left (key.mp hs.symm).2.symm]
      · rw [coeff_monomial, ite_eq_right fun ht => hs (key.mpr ⟨hk, ht.symm⟩).symm]
      · exact absurd (key.mp hs.symm).1 hk
      · simp
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add]
      simp [hp, hq]

variable {cmp : Mono (n + 1) → Mono (n + 1) → Ordering} [IsMonomialOrder cmp]
  {cmp' : Mono n → Mono n → Ordering} [IsMonomialOrder cmp']

/-- Coefficients of the recursive view correspond to the executable ones. -/
theorem coeff_view_eq (i : Fin (n + 1))
    (p : MvPoly (n + 1) Int cmp) (k : ℕ) :
    (view i (HexMvPolyTheory.equiv p)).coeff k =
      HexMvPolyTheory.equiv ((MvPoly.toUnivariate i cmp' p).coeff k) := by
  apply MvPolynomial.ext
  intro d
  rcases HexMvPolyTheory.monoEquiv.surjective d with ⟨m, rfl⟩
  rw [coeff_view, HexMvPolyTheory.equiv_apply, HexMvPolyTheory.equiv_apply,
    HexMvPolyTheory.coeff_toMvPolynomial, HexMvPolyTheory.coeff_toMvPolynomial,
    MvPoly.toUnivariate_coeff]

/-- The recursive view is the coefficientwise image of the executable
recursive view. -/
theorem view_eq_map (i : Fin (n + 1))
    (p : MvPoly (n + 1) Int cmp) :
    view i (HexMvPolyTheory.equiv p) =
      (HexPolyTheory.toPolynomial (MvPoly.toUnivariate i cmp' p)).map
        (HexMvPolyTheory.equiv (R := Int) (cmp := cmp')).toRingHom := by
  ext k
  rw [coeff_view_eq (cmp' := cmp'), Polynomial.coeff_map, HexPolyTheory.coeff_toPolynomial]
  rfl

/-- The executable leading coefficient in the main variable is the leading
coefficient of the recursive view. -/
theorem lcIn_eq (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    HexMvPolyTheory.equiv (MvHensel.lcIn i cmp' p) =
      (view i (HexMvPolyTheory.equiv p)).leadingCoeff := by
  change HexMvPolyTheory.equiv (MvPoly.toUnivariate i cmp' p).leadingCoeff = _
  rw [view_eq_map (cmp' := cmp'), Polynomial.leadingCoeff_map_of_injective
      (HexMvPolyTheory.equiv (R := Int) (cmp := cmp')).injective,
    HexPolyTheory.leadingCoeff_toPolynomial]
  rfl

/-- `lcIn_eq` in the `toMvPolynomial` form that `simp` normalises to. -/
@[simp] theorem toMvPolynomial_lcIn (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    HexMvPolyTheory.toMvPolynomial (MvHensel.lcIn i cmp' p) =
      (view i (HexMvPolyTheory.toMvPolynomial p)).leadingCoeff :=
  by simpa using lcIn_eq (cmp' := cmp') i p

/-! # Evaluation of the remaining variables -/

/-- Evaluate every remaining variable at the point, keeping the main
variable. -/
def imageMap (i : Fin (n + 1)) (a : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial ℤ :=
  aeval (Fin.insertNth (α := fun _ => Polynomial ℤ) i Polynomial.X
    fun j => Polynomial.C (a j))

/-- Evaluation keeps the main variable. -/
@[simp] theorem imageMap_X_self (i : Fin (n + 1)) (a : Fin n → ℤ) :
    imageMap i a (X i) = Polynomial.X := by
  simp [imageMap]

/-- Evaluation sends a remaining variable to its coordinate. -/
@[simp] theorem imageMap_X_succAbove (i : Fin (n + 1)) (a : Fin n → ℤ) (j : Fin n) :
    imageMap i a (X (i.succAbove j)) = Polynomial.C (a j) := by
  simp [imageMap]

/-- Evaluation of the remaining variables factors through the recursive
view. -/
theorem imageMap_eq_map_view (i : Fin (n + 1)) (a : Fin n → ℤ)
    (P : MvPolynomial (Fin (n + 1)) ℤ) :
    imageMap i a P = (view i P).map (aeval a).toRingHom := by
  change imageMap i a P =
    (Polynomial.mapAlgHom (aeval a)).comp (view i).toAlgHom P
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k <;> simp [imageMap]

/-- Horner evaluation with the computational library's integer structure is
Mathlib evaluation. -/
theorem evalHorner_eq {k : Nat} {ord : Mono k → Mono k → Ordering} [IsMonomialOrder ord]
    (a : Fin k → ℤ) (p : MvPoly k Int ord) :
    @MvPoly.evalHorner k ℤ ord _ _ Lean.Grind.instCommRingInt.toCommSemiring a p =
      aeval a (HexMvPolyTheory.equiv p) := by
  have h : @MvPoly.evalHorner k ℤ ord _ _ Lean.Grind.instCommRingInt.toCommSemiring a p =
      MvPoly.evalHorner a p := by
    congr
    exact intRing_eq.symm
  rw [h, HexMvPolyTheory.evalHorner_eq_aeval, HexMvPolyTheory.equiv_apply]

/-- The executable univariate image at a point is `imageMap`. -/
theorem imageAt_eq (i : Fin (n + 1)) (a : Fin n → ℤ) (p : MvPoly (n + 1) Int cmp) :
    HexPolyZTheory.equiv (MvHensel.imageAt i cmp' a p) =
      imageMap i a (HexMvPolyTheory.equiv p) := by
  ext k
  rw [HexPolyZTheory.equiv_apply, HexPolyTheory.coeff_toPolynomial,
    MvHensel.imageAt_coeff, imageMap_eq_map_view, Polynomial.coeff_map,
    coeff_view_eq (cmp' := cmp'), evalHorner_eq]
  rfl

/-- `imageAt_eq` in the `toPolynomial` form that `simp` normalises to. -/
@[simp] theorem toPolynomial_imageAt (i : Fin (n + 1)) (a : Fin n → ℤ)
    (p : MvPoly (n + 1) Int cmp) :
    HexPolyZTheory.toPolynomial (MvHensel.imageAt i cmp' a p) =
      imageMap i a (HexMvPolyTheory.toMvPolynomial p) :=
  by simpa using imageAt_eq (cmp' := cmp') i a p

/-! # Translation of the remaining variables -/

/-- Translate every remaining variable `x_(i.succAbove j)` by `a j`, fixing
the main variable. -/
def shiftMap (i : Fin (n + 1)) (a : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  aeval fun k => X k + C (Fin.insertNth (α := fun _ => ℤ) i 0 a k)

/-- Translation fixes the main variable. -/
@[simp] theorem shiftMap_X_self (i : Fin (n + 1)) (a : Fin n → ℤ) :
    shiftMap i a (X i) = X i := by
  simp [shiftMap]

/-- Translation moves a remaining variable by its coordinate. -/
@[simp] theorem shiftMap_X_succAbove (i : Fin (n + 1)) (a : Fin n → ℤ) (j : Fin n) :
    shiftMap i a (X (i.succAbove j)) = X (i.succAbove j) + C (a j) := by
  simp [shiftMap]

/-- The executable full translation corresponds to Mathlib evaluation. -/
theorem shiftAll_eq {k : Nat} {ord : Mono k → Mono k → Ordering} [IsMonomialOrder ord]
    (b : Fin k → ℤ) (p : MvPoly k Int ord) :
    HexMvPolyTheory.equiv (MvHensel.shiftAll b p) =
      aeval (fun v => X v + C (b v)) (HexMvPolyTheory.equiv p) := by
  let φ : MvPoly k Int ord →+* MvPoly k Int ord :=
    { toFun := MvHensel.shiftAll b
      map_one' := MvHensel.shiftAll_one b
      map_mul' := MvHensel.shiftAll_mul b
      map_zero' := by
        have h := MvHensel.shiftAll_C (ord := ord) b 0
        rwa [MvPoly.C_zero] at h
      map_add' := MvHensel.shiftAll_add b }
  let E := HexMvPolyTheory.equiv (R := Int) (cmp := ord)
  have hcomp : (E.toRingHom.comp φ).comp E.symm.toRingHom =
      (aeval (R := ℤ) (S₁ := MvPolynomial (Fin k) ℤ) fun v => X v + C (b v)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro v
      change E (MvHensel.shiftAll b (E.symm (X v))) = _
      have hX : E.symm (X v) = MvPoly.X v := by
        apply E.injective
        rw [RingEquiv.apply_symm_apply]
        rw [HexMvPolyTheory.equiv_apply]
        exact (HexMvPolyTheory.toMvPolynomial_X (R := ℤ) (cmp := ord) v).symm
      rw [hX, MvHensel.shiftAll_X, map_add]
      simp [E, HexMvPolyTheory.toMvPolynomial_X, HexMvPolyTheory.toMvPolynomial_C]
  have := congrArg (fun F => F (E p)) hcomp
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, AlgHom.toRingHom_eq_coe] at this
  exact this

/-- The executable translation of the remaining variables is `shiftMap`. -/
theorem shift_eq (i : Fin (n + 1)) (a : Fin n → ℤ) (p : MvPoly (n + 1) Int cmp) :
    HexMvPolyTheory.equiv (MvHensel.shift i a p) =
      shiftMap i a (HexMvPolyTheory.equiv p) := by
  rw [MvHensel.shift, shiftAll_eq, shiftMap]
  congr 2
  funext k
  congr 2
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp
  · simp [Fin.succAbove_ne, remainingIndex_succAbove]

/-- `shift_eq` in the `toMvPolynomial` form that `simp` normalises to. -/
@[simp] theorem toMvPolynomial_shift (i : Fin (n + 1)) (a : Fin n → ℤ)
    (p : MvPoly (n + 1) Int cmp) :
    HexMvPolyTheory.toMvPolynomial (MvHensel.shift i a p) =
      shiftMap i a (HexMvPolyTheory.toMvPolynomial p) :=
  by simpa using shift_eq i a p

/-- Translations compose additively: `shiftMap i a ∘ shiftMap i b = shiftMap i (a + b)`. -/
private theorem shiftMap_shiftMap (i : Fin (n + 1)) (a b : Fin n → ℤ)
    (P : MvPolynomial (Fin (n + 1)) ℤ) :
    shiftMap i a (shiftMap i b P) = shiftMap i (a + b) P := by
  change ((shiftMap i a).comp (shiftMap i b)) P = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k <;>
    simp [shiftMap, add_assoc]

/-- The translation is an algebra automorphism with inverse translation by
`-a`. -/
def shiftEquiv (i : Fin (n + 1)) (a : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ ≃ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  AlgEquiv.ofAlgHom (shiftMap i a) (shiftMap i (-a))
    (by
      apply MvPolynomial.algHom_ext
      intro k
      change shiftMap i a (shiftMap i (-a) (X k)) = X k
      rw [shiftMap_shiftMap, add_neg_cancel]
      refine Fin.succAboveCases i ?_ (fun j => ?_) k <;> simp [shiftMap])
    (by
      apply MvPolynomial.algHom_ext
      intro k
      change shiftMap i (-a) (shiftMap i a (X k)) = X k
      rw [shiftMap_shiftMap, neg_add_cancel]
      refine Fin.succAboveCases i ?_ (fun j => ?_) k <;> simp [shiftMap])

/-- The translation automorphism applies as `shiftMap`. -/
@[simp] theorem shiftEquiv_apply (i : Fin (n + 1)) (a : Fin n → ℤ)
    (P : MvPolynomial (Fin (n + 1)) ℤ) :
    shiftEquiv i a P = shiftMap i a P := by
  rw [shiftEquiv, AlgEquiv.ofAlgHom_apply]

end

end HexMvHenselTheory
