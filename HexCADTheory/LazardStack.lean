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
of their Lazard evaluations may change along the base, so it is not a `TauCeti.Delineation` of
the Lazard evaluations. Certificate cells read only real roots and their indices
(`IsIndexedRoot`), which a Lazard delineation does fix. Each Lazard evaluation is replaced by its
*real-root part* `∏ᵢ (X - θᵢ)^{mᵢ}` (`LazardDelineation.realPart`), which has the same real roots
and a constant degree, and so an ordinary delineation with the same root functions
(`LazardDelineation.toDelineation`).

* `LazardDelineation.isStackCell`: a certificate cell valid for the Lazard evaluations at one
  base point is a section or a sector of the Lazard stack over the whole base.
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

theorem lazardFibre_ne_zero_iff {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    {k : ι} (x : S) : lazardFibre F S k x ≠ 0 ↔ F k ≠ 0 :=
  (MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_zero_iff _).not

/-- Coefficients of products of polynomials with continuous coefficients are continuous. -/
theorem continuous_coeff_mul {X : Type*} [TopologicalSpace X] {p q : X → ℝ[X]}
    (hp : ∀ j, Continuous fun x ↦ (p x).coeff j) (hq : ∀ j, Continuous fun x ↦ (q x).coeff j)
    (j : ℕ) : Continuous fun x ↦ (p x * q x).coeff j := by
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun ab _ ↦ (hp _).mul (hq _)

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

namespace TauCeti.LazardDelineation

open HexCADTheory

variable {n : ℕ} {ι : Type*} {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
  (D : LazardDelineation F S)

/-- The real-root part of the Lazard evaluation of member `k` over `x`: the product of
`X - θᵢ(x)` to the multiplicities of the stack. -/
noncomputable def realPart (k : ι) (x : S) : ℝ[X] :=
  open Classical in
  if F k = 0 then 0
  else ∏ i : Fin D.count, (Polynomial.X - Polynomial.C (D.root i x)) ^ D.multiplicity k i

theorem realPart_of_ne_zero {k : ι} (hk : F k ≠ 0) (x : S) :
    D.realPart k x =
      ∏ i : Fin D.count, (Polynomial.X - Polynomial.C (D.root i x)) ^ D.multiplicity k i := by
  simp [realPart, hk]

theorem realPart_of_eq_zero {k : ι} (hk : F k = 0) (x : S) : D.realPart k x = 0 := by
  simp [realPart, hk]

theorem realPart_ne_zero_iff {k : ι} (x : S) : D.realPart k x ≠ 0 ↔ F k ≠ 0 := by
  by_cases hk : F k = 0
  · simp [D.realPart_of_eq_zero hk, hk]
  · rw [D.realPart_of_ne_zero hk]
    simp only [ne_eq, hk, not_false_eq_true, iff_true, Finset.prod_eq_zero_iff, not_exists,
      not_and]
    exact fun i _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)

theorem rootMultiplicity_realPart (k : ι) (i : Fin D.count) (x : S) :
    (D.realPart k x).rootMultiplicity (D.root i x) = D.multiplicity k i := by
  classical
  by_cases hk : F k = 0
  · rw [D.realPart_of_eq_zero hk, rootMultiplicity_zero, D.multiplicity_eq_zero hk]
  have hne : ∏ j : Fin D.count,
      (Polynomial.X - Polynomial.C (D.root j x)) ^ D.multiplicity k j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  have hinj : ∀ j, D.root i x = D.root j x ↔ i = j := fun j ↦
    (D.strictMono_root x).injective.eq_iff
  rw [D.realPart_of_ne_zero hk, ← count_roots, roots_prod _ _ hne, Multiset.count_bind]
  simp [roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton, hinj,
    List.sum_ofFn]

theorem isRoot_realPart {k : ι} (hk : F k ≠ 0) (x : S) (t : ℝ) :
    (D.realPart k x).IsRoot t ↔ ∃ i, D.root i x = t ∧ 0 < D.multiplicity k i := by
  rw [D.realPart_of_ne_zero hk, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff',
    sub_eq_zero, Nat.pos_iff_ne_zero]
  exact ⟨fun ⟨i, h, hm⟩ ↦ ⟨i, h.symm, hm⟩, fun ⟨i, h, hm⟩ ↦ ⟨i, h.symm, hm⟩⟩

theorem natDegree_realPart (k : ι) (x : S) :
    (D.realPart k x).natDegree = open Classical in
      if F k = 0 then 0 else ∑ i : Fin D.count, D.multiplicity k i := by
  classical
  by_cases hk : F k = 0
  · simp [D.realPart_of_eq_zero hk, hk]
  simp only [hk, ↓reduceIte]
  rw [D.realPart_of_ne_zero hk, natDegree_prod _ _ (fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

/-- The real-root parts of the Lazard evaluations are delineated by the root functions of the
Lazard stack. -/
noncomputable def toDelineation [PreconnectedSpace S] : Delineation D.realPart :=
  Delineation.ofRoots (θ := D.root) (m := D.multiplicity)
    (fun k j ↦ by
      by_cases hk : F k = 0
      · simp only [D.realPart_of_eq_zero hk, coeff_zero]
        exact continuous_const
      · simp only [D.realPart_of_ne_zero hk]
        exact continuous_coeff_prod _ (fun i j ↦ continuous_coeff_pow
          (continuous_coeff_X_sub_C ((D.continuous_root i))) _ j) j)
    (fun k ↦ by
      by_cases hk : F k = 0
      · exact Or.inl fun x ↦ D.realPart_of_eq_zero hk x
      · exact Or.inr fun x ↦ (D.realPart_ne_zero_iff x).2 hk)
    (fun k x y ↦ by rw [D.natDegree_realPart, D.natDegree_realPart])
    D.continuous_root D.strictMono_root D.rootMultiplicity_realPart
    (fun k x hk t ht ↦ by
      obtain ⟨i, hi, -⟩ := (D.isRoot_realPart ((D.realPart_ne_zero_iff x).1 hk) x t).1 ht
      exact ⟨i, hi⟩)
    D.exists_multiplicity_pos

theorem toDelineation_count [PreconnectedSpace S] : D.toDelineation.count = D.count :=
  Delineation.ofRoots_count _ _ _ _ _ _ _ _

theorem toDelineation_root [PreconnectedSpace S] :
    D.toDelineation.root = fun i ↦ D.root (Fin.cast D.toDelineation_count i) :=
  funext fun i ↦ funext fun x ↦ Delineation.ofRoots_root _ _ _ _ _ _ _ _ i x

theorem roots_toFinset_realPart {k : ι} (hk : F k ≠ 0) (x : S) :
    (D.realPart k x).roots.toFinset = (lazardFibre F S k x).roots.toFinset := by
  ext t
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
    mem_roots ((D.realPart_ne_zero_iff x).2 hk), mem_roots ((lazardFibre_ne_zero_iff x).2 hk),
    D.isRoot_realPart hk]
  exact (D.isRoot_iff hk x t).symm

theorem isIndexedRoot_realPart (k : ι) (x : S) (a : ℕ) (t : ℝ) :
    IsIndexedRoot (D.realPart k x) a t ↔ IsIndexedRoot (lazardFibre F S k x) a t := by
  by_cases hk : F k = 0
  · simp only [IsIndexedRoot, D.realPart_of_eq_zero hk, ne_eq, not_true_eq_false, false_and,
      false_iff, not_and]
    exact fun h ↦ absurd ((lazardFibre_ne_zero_iff x).1 h) (not_not.2 hk)
  · unfold IsIndexedRoot
    rw [D.roots_toFinset_realPart hk, D.isRoot_realPart hk, ← D.isRoot_iff hk]
    exact and_congr_left' (by rw [D.realPart_ne_zero_iff, lazardFibre_ne_zero_iff])

theorem below_realPart (lo : Option (ι × ℕ)) (x : S) (t : ℝ) :
    Below D.realPart lo x t ↔ Below (lazardFibre F S) lo x t := by
  match lo with
  | none => exact Iff.rfl
  | some (k, a) => simp only [Below, D.isIndexedRoot_realPart]

theorem above_realPart (hi : Option (ι × ℕ)) (x : S) (t : ℝ) :
    Above D.realPart hi x t ↔ Above (lazardFibre F S) hi x t := by
  match hi with
  | none => exact Iff.rfl
  | some (k, a) => simp only [Above, D.isIndexedRoot_realPart]

theorem set_realPart (c : Cell ι) : c.set D.realPart = c.set (lazardFibre F S) := by
  ext z
  cases c with
  | root k a => exact D.isIndexedRoot_realPart k z.1 a z.2
  | sector lo hi =>
    simp only [Cell.mem_set_sector, D.below_realPart, D.above_realPart]

theorem valid_realPart {c : Cell ι} {x₀ : S} :
    c.Valid D.realPart x₀ ↔ c.Valid (lazardFibre F S) x₀ := by
  cases c with
  | root k a => simp only [Cell.Valid, D.isIndexedRoot_realPart]
  | sector lo hi =>
    simp only [Cell.Valid, D.below_realPart, D.above_realPart]
    refine and_congr_right' (forall_congr' fun k ↦ forall_congr' fun t ↦ ?_)
    by_cases hk : F k = 0
    · simp [D.realPart_of_eq_zero hk, (lazardFibre_ne_zero_iff x₀).not_left.2 hk]
    · rw [D.isRoot_realPart hk, ← D.isRoot_iff hk]
      simp only [ne_eq, (D.realPart_ne_zero_iff x₀).2 hk, (lazardFibre_ne_zero_iff x₀).2 hk,
        not_false_eq_true, forall_true_left]
      rfl

/-- **Cell identification for Lazard stacks.** A certificate cell valid for the Lazard
evaluations at one base point is a section or a sector of the Lazard stack over the whole
base. -/
theorem isStackCell [PreconnectedSpace S] {c : Cell ι} {x₀ : S}
    (hc : c.Valid (lazardFibre F S) x₀) :
    (∃ i, c.set (lazardFibre F S) = sectionSet D.root i) ∨
      ∃ j, c.set (lazardFibre F S) = sectorSet D.root j := by
  rw [← D.set_realPart]
  have h := c.isStackCell D.toDelineation (D.valid_realPart.2 hc)
  unfold IsStackCell at h
  rw [D.toDelineation_root] at h
  generalize D.toDelineation_count = e at h
  generalize D.toDelineation.count = m at e h
  subst e
  exact h

end TauCeti.LazardDelineation
