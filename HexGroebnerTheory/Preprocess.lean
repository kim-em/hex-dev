/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Echelon

@[expose] public section

/-! Symbolic preprocessing of an F4 round. The monomials of the rows are
visited in decreasing order. A monomial that is divisible by a basis leading
monomial, and is not already the leading monomial of a row, gets the reducer row
`monomial (u - deg g) 1 * g`. New rows only introduce smaller monomials, so the
visit order is strictly decreasing and terminates. At the end every row monomial
divisible by a basis leading monomial is the leading monomial of a row. -/

noncomputable section
open scoped Classical
open MvPolynomial

namespace HexGroebnerTheory.Reference
variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)

/-- The monomials occurring in the rows. -/
def monomials (R : List (MvPolynomial σ K)) : Finset (σ →₀ ℕ) :=
  R.toFinset.biUnion support

/-- Membership in the row monomials. -/
theorem mem_monomials {R : List (MvPolynomial σ K)} {w : σ →₀ ℕ} :
    w ∈ monomials R ↔ ∃ r ∈ R, w ∈ r.support := by
  simp [monomials]

/-- Add the reducer row for `u` unless a row already leads with `u`. The
reducer is the first nonzero basis member whose leading monomial divides `u`. -/
def extend (G R : List (MvPolynomial σ K)) (u : σ →₀ ℕ) : List (MvPolynomial σ K) :=
  if ∃ r ∈ R, r ≠ 0 ∧ m.degree r = u then R else
  match G.find? (fun g => decide (g ≠ 0 ∧ m.degree g ≤ u)) with
  | some g => R ++ [monomial (u - m.degree g) 1 * g]
  | none => R

/-- The row monomials strictly below `d`. -/
def below (R : List (MvPolynomial σ K)) (d : m.syn) : Finset (σ →₀ ℕ) :=
  (monomials R).filter fun w => m.toSyn w < d

/-- The largest monomial of a nonempty finite set. -/
def largest (S : Finset (σ →₀ ℕ)) (h : S.Nonempty) : σ →₀ ℕ :=
  m.toSyn.symm ((S.image m.toSyn).max' (h.image _))

/-- The largest monomial is a member. -/
theorem largest_mem (S : Finset (σ →₀ ℕ)) (h : S.Nonempty) : largest m S h ∈ S := by
  obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image m.toSyn))
  rw [largest, ← hw', AddEquiv.symm_apply_apply]
  exact hw

/-- Every member is at most the largest monomial. -/
theorem le_largest {S : Finset (σ →₀ ℕ)} (h : S.Nonempty) {w : σ →₀ ℕ} (hw : w ∈ S) :
    m.toSyn w ≤ m.toSyn (largest m S h) := by
  rw [largest, AddEquiv.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)

/-- Visit the row monomials below `d` in decreasing order, adding reducers. -/
def close (G R : List (MvPolynomial σ K)) (d : m.syn) : List (MvPolynomial σ K) :=
  if h : (below m R d).Nonempty then
    close G (extend m G R (largest m _ h)) (m.toSyn (largest m _ h))
  else R
termination_by d
decreasing_by
  have := largest_mem m _ h
  simp only [below, Finset.mem_filter] at this
  exact this.2

/-- Symbolic preprocessing: visit every row monomial in decreasing order. -/
def preprocess (G R : List (MvPolynomial σ K)) : List (MvPolynomial σ K) :=
  if h : (monomials R).Nonempty then
    close m G (extend m G R (largest m _ h)) (m.toSyn (largest m _ h))
  else R

/-- Every row is a multiple of a basis member. -/
def Multiples (G R : List (MvPolynomial σ K)) : Prop :=
  ∀ r ∈ R, ∃ g ∈ G, ∃ c, r = c * g

/-- Row monomials at or above `d` that a basis leading monomial divides are
leading monomials of rows. -/
def Closed (G R : List (MvPolynomial σ K)) (d : m.syn) : Prop :=
  ∀ w ∈ monomials R, d ≤ m.toSyn w → (∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ w) →
    ∃ r ∈ R, r ≠ 0 ∧ m.degree r = w

/-- Extension keeps the rows, adds only basis multiples and monomials at most
`u`, and supplies a row leading with `u` when a basis member divides it. -/
theorem extend_spec (G R : List (MvPolynomial σ K)) (u : σ →₀ ℕ) :
    (∀ r ∈ R, r ∈ extend m G R u) ∧
    (Multiples G R → Multiples G (extend m G R u)) ∧
    (∀ w ∈ monomials (extend m G R u), w ∈ monomials R ∨ m.toSyn w ≤ m.toSyn u) ∧
    ((∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ u) → ∃ r ∈ extend m G R u, r ≠ 0 ∧ m.degree r = u) := by
  unfold extend
  split_ifs with hu
  · exact ⟨fun _ h => h, id, fun w hw => Or.inl hw, fun _ => hu⟩
  split
  · rename_i g hg
    have hgG := List.mem_of_find?_eq_some hg
    have hg' := List.find?_some hg
    simp only [decide_eq_true_eq] at hg'
    have hmono : (monomial (u - m.degree g) (1 : K)) ≠ 0 := by simp
    have hrow : m.degree (monomial (u - m.degree g) (1 : K) * g) = u := by
      simp only [m.degree_mul hmono hg'.1, m.degree_monomial, one_ne_zero, ↓reduceIte,
        tsub_add_cancel_of_le hg'.2]
    refine ⟨fun r hr => List.mem_append_left _ hr, fun hR r hr => ?_, fun w hw => ?_,
      fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        mul_ne_zero hmono hg'.1, hrow⟩⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hR r hr
      · exact ⟨g, hgG, _, List.mem_singleton.mp hr⟩
    · obtain ⟨r, hr, hw⟩ := mem_monomials.mp hw
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl (mem_monomials.mpr ⟨r, hr, hw⟩)
      · rw [List.mem_singleton.mp hr] at hw
        exact Or.inr (hrow ▸ m.le_degree hw)
  · rename_i hg
    refine ⟨fun _ h => h, id, fun w hw => Or.inl hw, fun ⟨g, hgG, hg0, hgu⟩ => ?_⟩
    have := List.find?_eq_none.mp hg g hgG
    simp [hg0, hgu] at this

/-- One visit: if `u` is the largest unvisited monomial, the extension is closed
from `u` upward. -/
theorem extend_closed {G R : List (MvPolynomial σ K)} {u : σ →₀ ℕ}
    (hR : ∀ w ∈ monomials R, m.toSyn u ≤ m.toSyn w → w ≠ u →
      (∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ w) → ∃ r ∈ R, r ≠ 0 ∧ m.degree r = w) :
    Closed m G (extend m G R u) (m.toSyn u) := by
  obtain ⟨hsub, -, hmon, hnew⟩ := extend_spec m G R u
  intro w hw hle hg
  by_cases hwu : w = u
  · subst hwu; exact hnew hg
  rcases hmon w hw with hw' | hw'
  · obtain ⟨r, hr, h⟩ := hR w hw' hle hwu hg
    exact ⟨r, hsub r hr, h⟩
  · exact absurd (m.toSyn.injective (le_antisymm hw' hle)) hwu

/-- Closing from `d` keeps the rows, adds only basis multiples, and closes every
row monomial. -/
theorem close_spec (G : List (MvPolynomial σ K)) (d : m.syn) (R : List (MvPolynomial σ K))
    (hC : Closed m G R d) :
    (∀ r ∈ R, r ∈ close m G R d) ∧ (Multiples G R → Multiples G (close m G R d)) ∧
      ∀ w ∈ monomials (close m G R d), (∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ w) →
        ∃ r ∈ close m G R d, r ≠ 0 ∧ m.degree r = w := by
  induction d using WellFoundedLT.induction generalizing R with
  | _ d ih =>
    rw [close]
    split_ifs with h
    · set u := largest m _ h
      obtain ⟨hsub, hmult, -, -⟩ := extend_spec m G R u
      have hu := largest_mem m _ h
      simp only [below, Finset.mem_filter] at hu
      have hC' : Closed m G (extend m G R u) (m.toSyn u) := by
        refine extend_closed m fun w hw hle hwu hg => ?_
        by_cases hdw : d ≤ m.toSyn w
        · exact hC w hw hdw hg
        · have : w ∈ below m R d := Finset.mem_filter.mpr ⟨hw, not_le.mp hdw⟩
          exact absurd (m.toSyn.injective (le_antisymm (le_largest m h this) hle)) hwu
      obtain ⟨h1, h2, h3⟩ := ih _ hu.2 _ hC'
      exact ⟨fun r hr => h1 r (hsub r hr), fun hM => h2 (hmult hM), h3⟩
    · refine ⟨fun _ h => h, id, fun w hw hg => hC w hw ?_ hg⟩
      by_contra hlt
      exact h ⟨w, Finset.mem_filter.mpr ⟨hw, not_le.mp hlt⟩⟩

/-- Symbolic preprocessing keeps the rows, adds only basis multiples, and closes
the row monomials under the basis leading monomials. -/
theorem preprocess_spec (G R : List (MvPolynomial σ K)) :
    (∀ r ∈ R, r ∈ preprocess m G R) ∧ (Multiples G R → Multiples G (preprocess m G R)) ∧
      ∀ w ∈ monomials (preprocess m G R), (∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ w) →
        ∃ r ∈ preprocess m G R, r ≠ 0 ∧ m.degree r = w := by
  rw [preprocess]
  split_ifs with h
  · set u := largest m _ h
    obtain ⟨hsub, hmult, -, -⟩ := extend_spec m G R u
    have hC : Closed m G (extend m G R u) (m.toSyn u) :=
      extend_closed m fun w hw hle hwu _ =>
        absurd (m.toSyn.injective (le_antisymm (le_largest m h hw) hle)) hwu
    obtain ⟨h1, h2, h3⟩ := close_spec m G _ _ hC
    exact ⟨fun r hr => h1 r (hsub r hr), fun hM => h2 (hmult hM), h3⟩
  · refine ⟨fun _ h => h, id, fun w hw _ => absurd ⟨w, hw⟩ h⟩

end HexGroebnerTheory.Reference
