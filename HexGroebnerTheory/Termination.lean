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

/-! Termination of basis growth by Dickson's lemma. Inserting a leading monomial
outside the monomial ideal of the earlier leading monomials can happen only
finitely often, whatever the coefficient field. The proof uses Mathlib's
well-quasi-order on `σ →₀ ℕ` for finite `σ`. -/

namespace HexGroebnerTheory
variable {σ : Type*}

/-- **Dickson's lemma**: every sequence of exponent vectors in finitely many
variables has an earlier term dividing a later one. -/
theorem dickson [Finite σ] (f : ℕ → σ →₀ ℕ) : ∃ i j, i < j ∧ f i ≤ f j :=
  wellQuasiOrdered_le f

/-- One insertion of an exponent vector that no earlier member divides. -/
@[expose] def Grows (T S : Set (σ →₀ ℕ)) : Prop :=
  ∃ a, (∀ b ∈ S, ¬ b ≤ a) ∧ T = insert a S

/-- Leading-monomial insertions terminate: there is no infinite sequence of
insertions each outside the monomial ideal of the previous ones. -/
theorem grows_wf [Finite σ] : WellFounded (Grows (σ := σ)) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨S, hS⟩ => ?_⟩
  choose a ha hins using hS
  have mem : ∀ i j, i < j → a i ∈ S j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hins j]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact Set.mem_insert_of_mem _ (ih h)
      · subst h; exact Set.mem_insert _ _
  obtain ⟨i, j, hij, hle⟩ := dickson a
  exact ha j (a i) (mem i j hij) hle

/-- Monomial-ideal form of the insertion condition: `a` lies outside the ideal
spanned by the monomials of `S` exactly when no member of `S` divides it. -/
theorem not_mem_span_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    (S : Set (σ →₀ ℕ)) (a : σ →₀ ℕ) :
    MvPolynomial.monomial a (1 : R) ∉
        Ideal.span ((fun s => MvPolynomial.monomial s (1 : R)) '' S) ↔
      ∀ b ∈ S, ¬ b ≤ a := by
  rw [MvPolynomial.mem_ideal_span_monomial_image]
  classical
  simp [MvPolynomial.support_monomial]

variable {K : Type*} [Field K] (m : MonomialOrder σ)

/-- Polynomial basis growth: insert a nonzero polynomial whose leading monomial
no nonzero earlier member's leading monomial divides. -/
@[expose] def Extends (T S : Set (MvPolynomial σ K)) : Prop :=
  ∃ p, p ≠ 0 ∧ (∀ g ∈ S, g ≠ 0 → ¬ m.degree g ≤ m.degree p) ∧ T = insert p S

/-- Basis growth by new leading monomials terminates. This is the termination
measure of Buchberger and F4: each accepted polynomial enlarges the leading
monomial ideal strictly. -/
theorem extends_wf [Finite σ] : WellFounded (Extends (K := K) m) := by
  let lead : Set (MvPolynomial σ K) → Set (σ →₀ ℕ) := fun S => m.degree '' {g ∈ S | g ≠ 0}
  refine Subrelation.wf (r := InvImage Grows lead) ?_ (InvImage.wf lead grows_wf)
  intro T S ⟨p, hp, hnew, hT⟩
  refine ⟨m.degree p, ?_, ?_⟩
  · rintro b ⟨g, hg, rfl⟩
    exact hnew g hg.1 hg.2
  · subst hT
    ext b
    simp only [lead, Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨g, ⟨rfl | hg, hg0⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨g, ⟨hg, hg0⟩, rfl⟩
    · rintro (rfl | ⟨g, ⟨hg, hg0⟩, rfl⟩)
      · exact ⟨p, ⟨Or.inl rfl, hp⟩, rfl⟩
      · exact ⟨g, ⟨Or.inr hg, hg0⟩, rfl⟩

end HexGroebnerTheory
