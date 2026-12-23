/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Cell
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Basic

/-!
# Certificate cells of a Lazard stack

A Lazard delineation (`TauCeti.LazardDelineation`) is a stack of the real roots of the Lazard
evaluations of a family, not of its ordinary fibres. Its members may be nullified, and the degrees
of their Lazard evaluations may change along the base, so it does not in general give a
`TauCeti.Delineation` of the Lazard evaluations. Certificate cells read only real roots and their
indices (`IsIndexedRoot`), which a Lazard delineation does fix. Each Lazard evaluation is replaced
by its *real-root part* `∏ᵢ (X - θᵢ)^{mᵢ}`, or `0` for the zero member
(`LazardDelineation.realPart`), which has the same real roots and a constant degree, and so, over a
preconnected base, an ordinary delineation with the same root functions
(`HexCADTheory.LazardDelineation.realPartDelineation`).

* `LazardDelineation.isStackCell`: over a preconnected base, a certificate cell valid for the
  Lazard evaluations at one base point is a section or a sector of the Lazard stack over the
  whole base.
-/

@[expose] public section

open Polynomial Set HexCoveringsTheory

namespace HexCADTheory

variable {n : ℕ} {ι : Type*}

/-- The Lazard evaluation of member `k` over a base point, a univariate polynomial in the last
variable. -/
noncomputable def lazardFibre (F : ι → MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ))
    (k : ι) (x : S) : ℝ[X] :=
  (MvPolynomial.optionEquivRight ℝ (Fin n)
    (MvPolynomial.rename finSuccEquivLast (F k))).lazardEval (Polynomial.C ∘ x.val)

/-- The Lazard evaluation of a member is nonzero exactly when the member is. -/
theorem lazardFibre_ne_zero_iff {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    {k : ι} (x : S) : lazardFibre F S k x ≠ 0 ↔ F k ≠ 0 :=
  (MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_zero_iff _).not

/-- Coefficients of products of polynomials with continuous coefficients are continuous. -/
theorem continuous_coeff_mul {X : Type*} [TopologicalSpace X] {p q : X → ℝ[X]}
    (hp : ∀ j, Continuous fun x ↦ (p x).coeff j) (hq : ∀ j, Continuous fun x ↦ (q x).coeff j)
    (j : ℕ) : Continuous fun x ↦ (p x * q x).coeff j := by
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun ab _ ↦ (hp _).mul (hq _)

/-- Coefficients of powers of a polynomial with continuous coefficients are continuous. -/
theorem continuous_coeff_pow {X : Type*} [TopologicalSpace X] {p : X → ℝ[X]}
    (hp : ∀ j, Continuous fun x ↦ (p x).coeff j) (m : ℕ) (j : ℕ) :
    Continuous fun x ↦ (p x ^ m).coeff j := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, coeff_one]
    exact continuous_const
  | succ m ih =>
    simp only [pow_succ]
    exact continuous_coeff_mul ih hp j

/-- Coefficients of finite products of polynomials with continuous coefficients are continuous. -/
theorem continuous_coeff_prod {X κ : Type*} [TopologicalSpace X] (s : Finset κ)
    {p : κ → X → ℝ[X]} (hp : ∀ i j, Continuous fun x ↦ (p i x).coeff j) (j : ℕ) :
    Continuous fun x ↦ (∏ i ∈ s, p i x).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact continuous_coeff_mul (hp a) ih j

/-- The coefficients of `X - C θ` are continuous when `θ` is. -/
theorem continuous_coeff_X_sub_C {X : Type*} [TopologicalSpace X] {θ : X → ℝ}
    (hθ : Continuous θ) (j : ℕ) :
    Continuous fun x ↦ (Polynomial.X - Polynomial.C (θ x)).coeff j := by
  simp only [coeff_sub, coeff_X, coeff_C]
  split_ifs
  · exact continuous_const.sub hθ
  · exact continuous_const.sub continuous_const
  · exact continuous_const.sub hθ
  · exact continuous_const.sub continuous_const

end HexCADTheory

namespace HexCADTheory.LazardDelineation

open TauCeti

open HexCADTheory

variable {n : ℕ} {ι : Type*} {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
  (D : LazardDelineation F S)

/-- The real-root part of the Lazard evaluation of member `k` over `x`: `0` when `F k = 0`, and
otherwise the product of `X - θᵢ(x)` over the stack's roots, to the stack's multiplicities. -/
noncomputable def realPart (k : ι) (x : S) : ℝ[X] :=
  open Classical in
  if F k = 0 then 0
  else ∏ i : Fin D.count, (Polynomial.X - Polynomial.C (D.root i x)) ^ D.multiplicity k i

/-- The real-root part of a nonzero member is the product over the stack's roots. -/
theorem realPart_of_ne_zero {k : ι} (hk : F k ≠ 0) (x : S) :
    realPart D k x =
      ∏ i : Fin D.count, (Polynomial.X - Polynomial.C (D.root i x)) ^ D.multiplicity k i := by
  simp [realPart, hk]

/-- The real-root part of the zero member is zero. -/
theorem realPart_of_eq_zero {k : ι} (hk : F k = 0) (x : S) : realPart D k x = 0 := by
  simp [realPart, hk]

/-- The real-root part of a member is nonzero exactly when the member is. -/
theorem realPart_ne_zero_iff {k : ι} (x : S) : realPart D k x ≠ 0 ↔ F k ≠ 0 := by
  by_cases hk : F k = 0
  · simp [realPart_of_eq_zero D hk, hk]
  · rw [realPart_of_ne_zero D hk]
    simp only [ne_eq, hk, not_false_eq_true, iff_true, Finset.prod_eq_zero_iff, not_exists,
      not_and]
    exact fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)

/-- The multiplicity of the `i`-th root in the real-root part is the stack's multiplicity. -/
theorem rootMultiplicity_realPart (k : ι) (i : Fin D.count) (x : S) :
    (realPart D k x).rootMultiplicity (D.root i x) = D.multiplicity k i := by
  classical
  by_cases hk : F k = 0
  · rw [realPart_of_eq_zero D hk, rootMultiplicity_zero, D.multiplicity_eq_zero hk]
  have hne : ∏ j : Fin D.count,
      (Polynomial.X - Polynomial.C (D.root j x)) ^ D.multiplicity k j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  have hinj : ∀ j, D.root i x = D.root j x ↔ i = j := fun j ↦
    (D.strictMono_root x).injective.eq_iff
  rw [realPart_of_ne_zero D hk, ← count_roots, roots_prod _ _ hne, Multiset.count_bind]
  simp [roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton, hinj,
    List.sum_ofFn]

/-- The roots of the real-root part of a nonzero member are the stack's roots of positive
multiplicity. -/
theorem isRoot_realPart {k : ι} (hk : F k ≠ 0) (x : S) (t : ℝ) :
    (realPart D k x).IsRoot t ↔ ∃ i, D.root i x = t ∧ 0 < D.multiplicity k i := by
  rw [realPart_of_ne_zero D hk, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff',
    sub_eq_zero, Nat.pos_iff_ne_zero]
  exact ⟨fun ⟨i, h, hm⟩ ↦ ⟨i, h.symm, hm⟩, fun ⟨i, h, hm⟩ ↦ ⟨i, h.symm, hm⟩⟩

/-- The natural degree of the real-root part is `0` for the zero member and otherwise the sum of the
stack's multiplicities, so it does not depend on the base point. -/
theorem natDegree_realPart (k : ι) (x : S) :
    (realPart D k x).natDegree = open Classical in
      if F k = 0 then 0 else ∑ i : Fin D.count, D.multiplicity k i := by
  classical
  by_cases hk : F k = 0
  · simp [realPart_of_eq_zero D hk, hk]
  simp only [hk, ↓reduceIte]
  rw [realPart_of_ne_zero D hk, natDegree_prod _ _ (fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

/-- Over a preconnected base, the real-root parts of the Lazard evaluations are delineated by the
root functions of the Lazard stack. This delineates `realPart D`, not the ordinary fibres, so
members may be nullified and their fibre degrees may change along the base. Tau Ceti's
`TauCeti.LazardDelineation.toDelineation` instead delineates the ordinary fibres, assuming that
no nonzero member is nullified and that each fibre degree is constant. -/
noncomputable def realPartDelineation [PreconnectedSpace S] : Delineation (realPart D) :=
  Delineation.ofRoots (θ := D.root) (m := D.multiplicity)
    (fun k j ↦ by
      by_cases hk : F k = 0
      · simp only [realPart_of_eq_zero D hk, coeff_zero]
        exact continuous_const
      · simp only [realPart_of_ne_zero D hk]
        exact continuous_coeff_prod _ (fun i j ↦ continuous_coeff_pow
          (continuous_coeff_X_sub_C ((D.continuous_root i))) _ j) j)
    (fun k ↦ by
      by_cases hk : F k = 0
      · exact Or.inl fun x ↦ realPart_of_eq_zero D hk x
      · exact Or.inr fun x ↦ (realPart_ne_zero_iff D x).2 hk)
    (fun k x y ↦ by rw [natDegree_realPart D, natDegree_realPart D])
    D.continuous_root D.strictMono_root (rootMultiplicity_realPart D)
    (fun k x hk t ht ↦ by
      obtain ⟨i, hi, -⟩ := (isRoot_realPart D ((realPart_ne_zero_iff D x).1 hk) x t).1 ht
      exact ⟨i, hi⟩)
    D.exists_multiplicity_pos

/-- The delineation of the real-root parts has the stack's number of roots. -/
theorem realPartDelineation_count [PreconnectedSpace S] : (realPartDelineation D).count = D.count :=
  Delineation.ofRoots_count _ _ _ _ _ _ _ _

/-- The delineation of the real-root parts has the stack's roots, up to the cast of their count. -/
theorem realPartDelineation_root [PreconnectedSpace S] :
    (realPartDelineation D).root = fun i ↦ D.root (Fin.cast (realPartDelineation_count D) i) :=
  funext fun i ↦ funext fun x ↦ Delineation.ofRoots_root _ _ _ _ _ _ _ _ i x

/-- A nonzero member's real-root part and Lazard evaluation have the same distinct real roots. -/
theorem roots_toFinset_realPart {k : ι} (hk : F k ≠ 0) (x : S) :
    (realPart D k x).roots.toFinset = (lazardFibre F S k x).roots.toFinset := by
  ext t
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
    mem_roots ((realPart_ne_zero_iff D x).2 hk), mem_roots ((lazardFibre_ne_zero_iff x).2 hk),
    isRoot_realPart D hk]
  exact (D.isRoot_iff hk x t).symm

/-- The indexed roots of the real-root part are those of the Lazard evaluation. -/
theorem isIndexedRoot_realPart (k : ι) (x : S) (a : ℕ) (t : ℝ) :
    IsIndexedRoot (realPart D k x) a t ↔ IsIndexedRoot (lazardFibre F S k x) a t := by
  by_cases hk : F k = 0
  · simp only [IsIndexedRoot, realPart_of_eq_zero D hk, ne_eq, not_true_eq_false, false_and,
      false_iff, not_and]
    exact fun h ↦ absurd ((lazardFibre_ne_zero_iff x).1 h) (not_not.2 hk)
  · unfold IsIndexedRoot
    rw [roots_toFinset_realPart D hk, isRoot_realPart D hk, ← D.isRoot_iff hk]
    exact and_congr_left' (by rw [realPart_ne_zero_iff D, lazardFibre_ne_zero_iff])

/-- A point lies strictly above a lower bound of the real-root parts exactly when it lies strictly
above the same bound of the Lazard evaluations; a missing bound imposes nothing. -/
theorem below_realPart (lo : Option (ι × ℕ)) (x : S) (t : ℝ) :
    Below (realPart D) lo x t ↔ Below (lazardFibre F S) lo x t := by
  match lo with
  | none => exact Iff.rfl
  | some (k, a) => simp only [Below, isIndexedRoot_realPart D]

/-- A point lies strictly below an upper bound of the real-root parts exactly when it lies strictly
below the same bound of the Lazard evaluations; a missing bound imposes nothing. -/
theorem above_realPart (hi : Option (ι × ℕ)) (x : S) (t : ℝ) :
    Above (realPart D) hi x t ↔ Above (lazardFibre F S) hi x t := by
  match hi with
  | none => exact Iff.rfl
  | some (k, a) => simp only [Above, isIndexedRoot_realPart D]

/-- A cell has the same set for the real-root parts as for the Lazard evaluations. -/
theorem set_realPart (c : Cell ι) : c.set (realPart D) = c.set (lazardFibre F S) := by
  ext z
  cases c with
  | root k a => exact isIndexedRoot_realPart D k z.1 a z.2
  | sector lo hi =>
    simp only [Cell.mem_set_sector, below_realPart D, above_realPart D]

/-- A cell is valid for the real-root parts exactly when it is valid for the Lazard evaluations. -/
theorem valid_realPart {c : Cell ι} {x₀ : S} :
    c.Valid (realPart D) x₀ ↔ c.Valid (lazardFibre F S) x₀ := by
  cases c with
  | root k a => simp only [Cell.Valid, isIndexedRoot_realPart D]
  | sector lo hi =>
    simp only [Cell.Valid, below_realPart D, above_realPart D]
    refine and_congr_right' (forall_congr' fun k ↦ forall_congr' fun t ↦ ?_)
    by_cases hk : F k = 0
    · simp [realPart_of_eq_zero D hk, (lazardFibre_ne_zero_iff x₀).not_left.2 hk]
    · rw [isRoot_realPart D hk, ← D.isRoot_iff hk]
      simp only [ne_eq, (realPart_ne_zero_iff D x₀).2 hk, (lazardFibre_ne_zero_iff x₀).2 hk,
        not_false_eq_true, forall_true_left]
      rfl

/-- **Cell identification for Lazard stacks.** Over a preconnected base, a certificate cell valid
for the Lazard evaluations at one base point is a section or a sector of the Lazard stack over
the whole base. -/
theorem isStackCell [PreconnectedSpace S] {c : Cell ι} {x₀ : S}
    (hc : c.Valid (lazardFibre F S) x₀) :
    (∃ i, c.set (lazardFibre F S) = sectionSet D.root i) ∨
      ∃ j, c.set (lazardFibre F S) = sectorSet D.root j := by
  rw [← set_realPart D]
  have h := c.isStackCell (realPartDelineation D) ((valid_realPart D).2 hc)
  unfold IsStackCell at h
  rw [realPartDelineation_root D] at h
  generalize (realPartDelineation_count D) = e at h
  generalize (realPartDelineation D).count = m at e h
  subst e
  exact h

end HexCADTheory.LazardDelineation
