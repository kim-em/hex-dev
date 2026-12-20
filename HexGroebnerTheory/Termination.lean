/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.Data.Finsupp.PWO
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

public section

/-! Termination of basis growth by Dickson's lemma. A basis can gain a leading
monomial outside the monomial ideal of its earlier leading monomials only
finitely often, whatever the coefficient ring. Dickson's lemma is Mathlib's
well-quasi-order on `σ →₀ ℕ` for finite `σ` (`Finsupp.wellQuasiOrderedLE`). -/

namespace HexGroebnerTheory
variable {σ : Type*}

/-- Growth of a set of exponent vectors: `T` contains `S` and some member of `T`
that no member of `S` divides. A batch of insertions is one step. -/
@[expose] def Grows (T S : Set (σ →₀ ℕ)) : Prop :=
  S ⊆ T ∧ ∃ a ∈ T, ∀ b ∈ S, ¬ b ≤ a

/-- Leading-monomial growth terminates: there is no infinite increasing
sequence of sets each containing an exponent vector outside the monomial ideal
of the previous one. The proof is Dickson's lemma. -/
theorem grows_wf [Finite σ] : WellFounded (Grows (σ := σ)) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨S, hS⟩ => ?_⟩
  choose sub a ha hnew using hS
  have mono : ∀ i j, i ≤ j → S i ⊆ S j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact ih.trans (sub j)
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le a
  exact hnew j (a i) (mono (i + 1) j hij (ha i)) hle

/-- Monomial-ideal form of the growth condition: `a` lies outside the ideal
spanned by the monomials of `S` exactly when no member of `S` divides it. -/
theorem monomial_notMem_span_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    (S : Set (σ →₀ ℕ)) (a : σ →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∉
        Ideal.span ((fun s => MvPolynomial.monomial s (1 : R)) '' S) ↔
      ∀ b ∈ S, ¬ b ≤ a := by
  rw [MvPolynomial.mem_ideal_span_monomial_image]
  classical
  simp [MvPolynomial.support_monomial]

variable {R : Type*} [CommSemiring R] (m : MonomialOrder σ)

/-- Polynomial basis growth: `T` contains `S` and a nonzero polynomial whose
leading monomial is divisible by no leading monomial of a nonzero member of `S`.
Appending a batch of rows is one step when one of them has a new leading
monomial. -/
@[expose] def Extends (T S : Set (MvPolynomial σ R)) : Prop :=
  S ⊆ T ∧ ∃ p ∈ T, p ≠ 0 ∧ ∀ g ∈ S, g ≠ 0 → ¬ m.degree g ≤ m.degree p

/-- Basis growth by new leading monomials terminates. This is the termination
measure of Buchberger and F4: each accepted step enlarges the leading monomial
ideal strictly. -/
theorem extends_wf [Finite σ] : WellFounded (Extends (R := R) m) := by
  let lead : Set (MvPolynomial σ R) → Set (σ →₀ ℕ) := fun S => m.degree '' (S \ {0})
  refine Subrelation.wf (r := InvImage Grows lead) ?_ (InvImage.wf lead grows_wf)
  rintro T S ⟨sub, p, hpT, hp, hnew⟩
  refine ⟨Set.image_mono (Set.sdiff_subset_sdiff_left sub), m.degree p, ⟨p, ⟨hpT, hp⟩, rfl⟩, ?_⟩
  rintro _ ⟨g, ⟨hg, hg0⟩, rfl⟩
  exact hnew g hg hg0

end HexGroebnerTheory
