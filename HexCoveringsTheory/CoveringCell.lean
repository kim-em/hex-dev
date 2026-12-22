/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringChild

/-!
Cells of a covering-characterization certificate over a base.

A pair `{q, d}` of level members whose Collins projection is sign-invariant on a preconnected base
is delineated over the base (`PairOK`, a singleton when `q = d`). A boundary `(d, a)` that is an
indexed root at one point is then the continuous function `bound` of the base, and the numbers of
distinct roots of `q` below and at or below it are constant. Comparing such counts at the chain
points of a covering shows that a member has no root inside a sector (`not_isRoot_of_cardLo_eq`), so
it is sign-invariant on the sections and sectors of the chain.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings TauCeti Set

namespace HexCoveringsTheory

variable {k : ℕ} {fam : List KPoly} {S : Set (Fin k → ℝ)}

/-- The pair `{q, d}` of level members, a singleton when `q = d`, is delineated over the base. -/
def PairOK (k : ℕ) (fam : List KPoly) (S : Set (Fin k → ℝ)) (q d : ℕ) : Prop :=
  Nonempty (Delineation fun i (x : S) ↦ if i = q ∨ i = d then onBase fam S i x else 0)

/-- Delineation of the pair `{q, d}` does not depend on the order of `q` and `d`. -/
theorem PairOK.symm {q d : ℕ} (h : PairOK k fam S q d) : PairOK k fam S d q := by
  have e : (fun i (x : S) ↦ if i = d ∨ i = q then onBase fam S i x else 0) =
      fun i (x : S) ↦ if i = q ∨ i = d then onBase fam S i x else 0 := by
    funext i x
    simp only [or_comm]
  unfold PairOK
  rw [e]
  exact h

/-- A pair whose Collins projection is sign-invariant on a preconnected base is delineated. -/
theorem PairOK.of_signInvariant [Nonempty S] (hS : IsPreconnected S)
    (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) {q d : ℕ}
    (h : ∀ p ∈ (subMembers k fam (fun i ↦ i = q ∨ i = d)).collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) S) :
    PairOK k fam S q d :=
  nonempty_delineation_of hS harity _ h

/-- The root of index `a` of member `d` over `x`, when there is one. Otherwise the value is `0`,
a fallback that is unreachable by pipeline invariant on the checked uses: the section
sign-invariance proof reads it with the indexed-root fact of `chain_bound` (`CoveringSound.lean`),
and McCallum's `bound_eq_root` applies `bound_eq` at a root that delineation supplies. -/
noncomputable def bound (fam : List KPoly) (S : Set (Fin k → ℝ)) (d a : ℕ) (x : S) : ℝ :=
  open Classical in
  if h : ∃ t, IsIndexedRoot (onBase fam S d x) a t then h.choose else 0

/-- Wherever member `d` has a root `t` of index `a` over `x`, the bound function takes the value `t`
at `x`. -/
theorem bound_eq {d a : ℕ} {x : S} {t : ℝ} (h : IsIndexedRoot (onBase fam S d x) a t) :
    bound fam S d a x = t := by
  have he : ∃ t, IsIndexedRoot (onBase fam S d x) a t := ⟨t, h⟩
  rw [bound, dite_eq_left_of_eq_true (eq_true he)]
  exact he.choose_spec.unique h

/-- **Bound functions.** A boundary `(d, a)` of a delineated pair that is an indexed root at one
point is an indexed root over the whole base, given by the continuous function `bound`, and the
numbers of distinct roots of `q` below and at or below it are constant. -/
theorem PairOK.bound_spec {q d a : ℕ} (h : PairOK k fam S q d) {x₀ : S} {s : ℝ}
    (hs : IsIndexedRoot (onBase fam S d x₀) a s) :
    Continuous (bound fam S d a) ∧ (∀ x, IsIndexedRoot (onBase fam S d x) a (bound fam S d a x)) ∧
      (∀ x y : S, ((onBase fam S q x).roots.toFinset.filter (· < bound fam S d a x)).card =
        ((onBase fam S q y).roots.toFinset.filter (· < bound fam S d a y)).card) ∧
      ∀ x y : S, ((onBase fam S q x).roots.toFinset.filter (· ≤ bound fam S d a x)).card =
        ((onBase fam S q y).roots.toFinset.filter (· ≤ bound fam S d a y)).card := by
  classical
  obtain ⟨D⟩ := h
  have ed (x : S) : (if d = q ∨ d = d then onBase fam S d x else 0) = onBase fam S d x := by simp
  have eq (x : S) : (if q = q ∨ q = d then onBase fam S q x else 0) = onBase fam S q x := by simp
  obtain ⟨i, -, hdesc⟩ := Delineation.exists_root_eq_of_isIndexedRoot D (k := d)
    (by rw [ed]; exact hs)
  have hb : bound fam S d a = D.root i := funext fun x ↦ bound_eq (by rw [← ed]; exact (hdesc x _).2 rfl)
  refine ⟨hb ▸ D.continuous_root i, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hb, ← ed]
    exact (hdesc x _).2 rfl
  · have hx := Delineation.card_filter_lt_root D q i x
    have hy := Delineation.card_filter_lt_root D q i y
    rw [eq] at hx hy
    rw [hb, hx, hy]
  · have hx := Delineation.card_filter_le_root D q i x
    have hy := Delineation.card_filter_le_root D q i y
    rw [eq] at hx hy
    rw [hb, hx, hy]

/-- **Zero members.** A member of a delineated pair that vanishes over one point vanishes over
the whole base. -/
theorem PairOK.eq_zero {q d : ℕ} (h : PairOK k fam S q d) {x : S} (hx : onBase fam S q x = 0)
    (y : S) : onBase fam S q y = 0 := by
  classical
  obtain ⟨D⟩ := h
  have eq (x : S) : (if q = q ∨ q = d then onBase fam S q x else 0) = onBase fam S q x := by simp
  by_contra hy
  have := Delineation.ne_zero_of_ne_zero D (k := q) (x₀ := y) (by rw [eq]; exact hy) x
  rw [eq] at this
  exact this hx

/-- The number of distinct roots of a member of a delineated pair is constant. -/
theorem PairOK.card_roots {q d : ℕ} (h : PairOK k fam S q d) (x y : S) :
    (onBase fam S q x).roots.toFinset.card = (onBase fam S q y).roots.toFinset.card := by
  classical
  obtain ⟨D⟩ := h
  have eq (x : S) : (if q = q ∨ q = d then onBase fam S q x else 0) = onBase fam S q x := by simp
  have hx := Delineation.card_roots_toFinset_eq D q x
  have hy := Delineation.card_roots_toFinset_eq D q y
  rw [eq] at hx hy
  rw [hx, hy]

/-- **Chain order.** Boundaries of a delineated pair ordered over one point are ordered over the
whole base. -/
theorem PairOK.bound_lt {d e a b : ℕ} (h : PairOK k fam S d e) {x₀ x₁ : S} {s t : ℝ}
    (hs : IsIndexedRoot (onBase fam S d x₀) a s) (ht : IsIndexedRoot (onBase fam S e x₁) b t)
    {x' : S} (hlt : bound fam S d a x' < bound fam S e b x') (x : S) :
    bound fam S d a x < bound fam S e b x := by
  classical
  obtain ⟨D⟩ := h
  have ed (x : S) : (if d = d ∨ d = e then onBase fam S d x else 0) = onBase fam S d x := by simp
  have ee (x : S) : (if e = d ∨ e = e then onBase fam S e x else 0) = onBase fam S e x := by simp
  obtain ⟨i, -, hi⟩ := Delineation.exists_root_eq_of_isIndexedRoot D (k := d)
    (by rw [ed]; exact hs)
  obtain ⟨j, -, hj⟩ := Delineation.exists_root_eq_of_isIndexedRoot D (k := e)
    (by rw [ee]; exact ht)
  have hbi : bound fam S d a = D.root i :=
    funext fun x ↦ bound_eq (by rw [← ed]; exact (hi x _).2 rfl)
  have hbj : bound fam S e b = D.root j :=
    funext fun x ↦ bound_eq (by rw [← ee]; exact (hj x _).2 rfl)
  rw [hbi, hbj] at hlt ⊢
  exact (Delineation.root_lt_root_iff D x).2 ((Delineation.root_lt_root_iff D x').1 hlt)

section Sector

variable {X : Type*}

/-- The number of distinct roots of `Q x` at or below the lower end `lo` of a sector; none below
`-∞`. -/
noncomputable def cardLo (lo : Option (X → ℝ)) (Q : X → ℝ[X]) (x : X) : ℕ :=
  match lo with
  | none => 0
  | some r => ((Q x).roots.toFinset.filter (· ≤ r x)).card

/-- The number of distinct roots of `Q x` strictly below the upper end `hi` of a sector; all of
them below `+∞`. -/
noncomputable def cardHi (hi : Option (X → ℝ)) (Q : X → ℝ[X]) (x : X) : ℕ :=
  match hi with
  | none => (Q x).roots.toFinset.card
  | some r => ((Q x).roots.toFinset.filter (· < r x)).card

/-- `cardHi` is at most the size of `(Q x).roots.toFinset`: with a finite upper end it counts the
elements of that set strictly below it, and with no upper end it is the size of the set. -/
theorem cardHi_le (hi : Option (X → ℝ)) (Q : X → ℝ[X]) (x : X) :
    cardHi hi Q x ≤ (Q x).roots.toFinset.card := by
  rcases hi with _ | r
  · exact le_rfl
  · exact Finset.card_filter_le _ _

/-- If the lower end of a sector lies strictly below its upper end wherever both are finite, then
`cardLo ≤ cardHi`: every element of `(Q x).roots.toFinset` at or below the lower end lies strictly
below the upper end. With no lower end `cardLo` is `0`, and with no upper end `cardHi` is the size
of that set. -/
theorem cardLo_le_cardHi {lo hi : Option (X → ℝ)} (hlt : ∀ r ∈ lo, ∀ r' ∈ hi, ∀ x, r x < r' x)
    (Q : X → ℝ[X]) (x : X) : cardLo lo Q x ≤ cardHi hi Q x := by
  rcases lo with _ | r
  · exact Nat.zero_le _
  rcases hi with _ | r'
  · exact Finset.card_filter_le _ _
  · refine Finset.card_le_card fun u hu ↦ ?_
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.trans_lt (hlt r rfl r' rfl x)⟩

/-- **No root inside a sector.** If as many distinct roots of `Q x` lie at or below the lower
end of a sector as strictly below its upper end, none lies inside it. -/
theorem not_isRoot_of_cardLo_eq {lo hi : Option (X → ℝ)} {Q : X → ℝ[X]} {x : X}
    (heq : cardLo lo Q x = cardHi hi Q x) (hQ : Q x ≠ 0) {t : ℝ} (hlo : ∀ r ∈ lo, r x < t)
    (hhi : ∀ r ∈ hi, t < r x) : ¬(Q x).IsRoot t := by
  intro ht
  have htm : t ∈ (Q x).roots.toFinset := by simpa [mem_roots hQ] using ht
  rcases lo with _ | r <;> rcases hi with _ | r' <;> simp only [cardLo, cardHi] at heq
  · exact Finset.card_ne_zero_of_mem htm heq.symm
  · exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨htm, hhi r' rfl⟩) heq.symm
  · have hsub : (Q x).roots.toFinset.filter (· ≤ r x) ⊂ (Q x).roots.toFinset :=
      Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
        ⟨t, htm, by simp [not_le.2 (hlo r rfl)]⟩
    exact absurd heq (Finset.card_lt_card hsub).ne
  · exact not_isRoot_of_card_eq heq hQ (hlo r rfl) (hhi r' rfl) ht

/-- The cylinder region of a sector between optional continuous ends, ordered when both are
finite, over a preconnected space is preconnected. -/
theorem isPreconnected_sector [TopologicalSpace X] [PreconnectedSpace X] {lo hi : Option (X → ℝ)}
    (hclo : ∀ r ∈ lo, Continuous r) (hchi : ∀ r ∈ hi, Continuous r)
    (hlt : ∀ r ∈ lo, ∀ r' ∈ hi, ∀ x, r x < r' x) :
    IsPreconnected {z : X × ℝ | (∀ r ∈ lo, r z.1 < z.2) ∧ ∀ r ∈ hi, z.2 < r z.1} := by
  rcases lo with _ | r <;> rcases hi with _ | r'
  · simpa using isPreconnected_univ
  · simpa using isPreconnected_below (hchi r' rfl)
  · simpa using isPreconnected_above (hclo r rfl)
  · simpa using isPreconnected_between (hclo r rfl) (hchi r' rfl) (hlt r rfl r' rfl)

end Sector

end HexCoveringsTheory
