/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Criterion

public section

/-! Pair coverage. Every pair of an indexed basis either has a strict
representation below its LCM, or cites a middle member whose leading monomial
divides the pair LCM and whose two pairs are smaller in a well-founded measure.
Then every pair has a strict representation and the basis is Gröbner.

This is the closure argument behind the Buchberger and Gebauer–Möller criteria.
Reduced pairs and product-criterion pairs are covered directly, and so are
pairs omitted because both chain pairs are already resolved (by
`RepBelow.chain`). Pairs omitted by a proper-LCM chain or by Gebauer–Möller
installation cite a middle member. The measure compares lexicographically the
pair LCM in the monomial order, the larger basis index, and the level fixed at
installation of the larger index, as specified by the dependency contract of
`Hex.Groebner.PairQueue.install`: zero for an equal-LCM group's representative
(even if `M` later omits it), one for another member of its group, and one plus
the prior retirement-chain depth for a pair omitted by retirement.
`B_k` omissions decrease the LCM in both cited pairs; an `M` omission cites a
new pair with smaller LCM and an old pair with smaller maximum index; an `F`
omission cites the representative at the same LCM and index with smaller
level, and a connecting pair with smaller maximum index. The measure is
defined on unordered pairs; `RepBelow.symm` handles the orientation. Showing
that the executable queue meets this contract is the outstanding producer
proof. -/

namespace HexGroebnerTheory
open MvPolynomial
variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)
variable {ι : Type*} (g : ι → MvPolynomial σ K)

/-- Every pair of a covered basis has a strict representation below its LCM. -/
theorem repBelow_of_cover {α : Type*} [Preorder α] [WellFoundedLT α] (μ : ι → ι → α)
    (hg : ∀ i, g i ≠ 0)
    (cover : ∀ i j, i ≠ j →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j)) ∨
      ∃ k, m.degree (g k) ≤ m.degree (g i) ⊔ m.degree (g j) ∧ μ i k < μ i j ∧ μ k j < μ i j)
    (i j : ι) :
    RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j)) := by
  suffices ∀ a, ∀ i j, μ i j = a →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j)) from
    this _ i j rfl
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rintro i j rfl
    by_cases hij : i = j
    · subst hij
      rw [m.sPolynomial_self]
      exact RepBelow.zero _
    rcases cover i j hij with h | ⟨k, hk, hik, hkj⟩
    · exact h
    · exact RepBelow.chain m (hg k) hk (ih _ hik i k rfl) (ih _ hkj k j rfl)

/-- **Pair coverage**: a basis whose pairs are covered under a well-founded
measure is a Gröbner basis of the ideal it generates. -/
theorem groebner_of_cover {α : Type*} [Preorder α] [WellFoundedLT α] (μ : ι → ι → α)
    (hg : ∀ i, g i ≠ 0)
    (cover : ∀ i j, i ≠ j →
      RepBelow m (Set.range g) (lcmSyn m (g i) (g j)) (m.sPolynomial (g i) (g j)) ∨
      ∃ k, m.degree (g k) ≤ m.degree (g i) ⊔ m.degree (g j) ∧ μ i k < μ i j ∧ μ k j < μ i j) :
    IsGroebnerBasis m (Set.range g) (Ideal.span (Set.range g)) := by
  refine groebner_of_repBelow m _ ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact repBelow_of_cover m g μ hg cover i j

/-- A middle leading monomial dividing the pair LCM bounds both cited LCMs. -/
theorem lcmSyn_le {f h : MvPolynomial σ K} (f' : MvPolynomial σ K)
    (middle : m.degree h ≤ m.degree f ⊔ m.degree f') :
    lcmSyn m f h ≤ lcmSyn m f f' ∧ lcmSyn m h f' ≤ lcmSyn m f f' :=
  ⟨m.toSyn_monotone (sup_le le_sup_left middle), m.toSyn_monotone (sup_le middle le_sup_right)⟩

end HexGroebnerTheory
