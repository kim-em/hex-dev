/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Path
public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability

/-!
# The stack of one covering level

A covering of coordinate `k` over a base `S ⊆ ℝᵏ` has a family `fam` of term lists in `k + 1`
variables. `nonempty_delineation` provides a delineation over `S` of the family, or of any
subfamily padded by zeros, from sign-invariance of the Collins projection of
`(fam.map (member k)).toFinset`, the form in which `HexResultantTheory`'s projection
correspondence concludes.

Over such a delineation, counts read at a stack root are counts of stack positions
(`CountOK.stack`), so they hold over the whole base; `not_root_between` and its two ray forms turn
equal counts at two stack roots into the absence of roots between them.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings TauCeti Set

namespace HexCoveringsTheory

/-- A level member in Tau Ceti's form: its last coordinate moved to the front, split at
coordinate `0`. -/
noncomputable def member (k : ℕ) (f : KPoly) : (MvPolynomial (Fin k) ℤ)[X] :=
  MvPolynomial.finSuccEquiv ℤ k (HexMvPolyTheory.toMvPolynomial
    (MvPoly.rename Mono.lex (Cert.toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1))))

/-- The level family over the base `S`. -/
noncomputable abbrev onBase {k : ℕ} (fam : List KPoly) (S : Set (Fin k → ℝ)) : ℕ → S → ℝ[X] :=
  fun i x ↦ famFibre fam i (List.ofFn x.1)

theorem mem_set_onBase {k : ℕ} {fam : List KPoly} {S : Set (Fin k → ℝ)} {c : Cell ℕ} {x : S}
    {t : ℝ} : (x, t) ∈ c.set (onBase fam S) ↔ (List.ofFn x.1, t) ∈ c.set (famFibre fam) := by
  rcases c with _ | ⟨_ | _, _ | _⟩ <;> rfl

/-- A subfamily, or the whole family, of a level whose projection is sign-invariant on a
preconnected base is delineated over the base. -/
theorem nonempty_delineation {k : ℕ} {S : Set (Fin k → ℝ)} [Nonempty S] (hS : IsPreconnected S)
    {fam : List KPoly} (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S)
    (M : ℕ → Prop) [DecidablePred M] :
    Nonempty (Delineation fun i (x : S) ↦ if M i then famFibre fam i (List.ofFn x.1) else 0) := by
  classical
  let F := (((List.range fam.length).filter fun i ↦ decide (M i)).map
    fun i ↦ member k (fam.getD i [])).toFinset
  have hget {i : ℕ} (hi : i < fam.length) : fam.getD i [] = fam[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hsub : F ⊆ (fam.map (member k)).toFinset := by
    intro p hp
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range] at hp ⊢
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hp
    exact ⟨fam[i], List.getElem_mem hi, by rw [hget hi]⟩
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS
    fun q hq ↦ hproj q (Finset.collinsProjection_mono hsub hq)
  have hfib {i : ℕ} (hi : i < fam.length) (x : S) :
      (member k (fam.getD i [])).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.1) =
        famFibre fam i (List.ofFn x.1) := by
    rw [famFibre, hget hi]
    exact map_finSuccEquiv_eq_fibre (harity _ (List.getElem_mem hi)) x.1
  refine ⟨D.ofMembers _ (fun i ↦ ?_) (fun p ↦ ?_)⟩
  · by_cases hi : M i ∧ i < fam.length
    · refine Or.inr ⟨⟨member k (fam.getD i []), ?_⟩, funext fun x ↦ ?_⟩
      · simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨i, ⟨hi.2, hi.1⟩, rfl⟩
      · simp only [hi.1, ite_true]
        exact (hfib hi.2 x).symm
    · refine Or.inl (funext fun x ↦ ?_)
      split
      · have : fam.length ≤ i := not_lt.1 fun h' ↦ hi ⟨‹_›, h'⟩
        simp [famFibre, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
      · rfl
  · obtain ⟨p, hp⟩ := p
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp
    obtain ⟨i, ⟨hi, hMi⟩, rfl⟩ := hp
    exact ⟨i, funext fun x ↦ by simp only [hMi, ite_true]; exact (hfib hi x).symm⟩

section Stack

variable {X : Type*} [TopologicalSpace X] {P : ℕ → X → ℝ[X]} (D : Delineation P)

/-- Counts at a stack root are counts of stack positions. -/
theorem CountOK.stack {g : ℕ} {i : Fin D.count} {x : X} {c : Count}
    (hc : CountOK c (P g x) (D.root i x)) (hz : c.zero = false) :
    c.total = (D.rootIndices g).card ∧ c.below = ((D.rootIndices g).filter (· < i)).card ∧
      c.below + (if c.isRoot then 1 else 0) = ((D.rootIndices g).filter (· ≤ i)).card := by
  obtain ⟨htotal, hbelow, -⟩ := hc.2 (hc.ne_zero hz)
  refine ⟨htotal.trans (D.card_roots_toFinset_eq g x), hbelow.trans (D.card_filter_lt_root g i x),
    ?_⟩
  rw [← hc.card_le hz, D.card_filter_le_root]

theorem not_root_between {g : ℕ} {i j : Fin D.count}
    (hcard : ((D.rootIndices g).filter (· < j)).card ≤ ((D.rootIndices g).filter (· ≤ i)).card)
    {x : X} {t : ℝ} (hg : P g x ≠ 0) (ht : (P g x).IsRoot t) (hlo : D.root i x < t)
    (hhi : t < D.root j x) : False := by
  obtain ⟨i', rfl, hi'⟩ := (D.isRoot_iff hg t).1 ht
  rw [D.root_lt_root_iff] at hlo hhi
  have hmem := D.mem_rootIndices.2 hi'
  have hsub : insert i' ((D.rootIndices g).filter (· ≤ i)) ⊆ (D.rootIndices g).filter (· < j) := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.mem_filter.2 ⟨hmem, hhi⟩
    · obtain ⟨hu, hle⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨hu, hle.trans_lt (hlo.trans hhi)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [not_le.2 hlo])] at this
  omega

theorem not_root_below {g : ℕ} {j : Fin D.count}
    (hcard : ((D.rootIndices g).filter (· < j)).card = 0) {x : X} {t : ℝ} (hg : P g x ≠ 0)
    (ht : (P g x).IsRoot t) (hhi : t < D.root j x) : False := by
  obtain ⟨i', rfl, hi'⟩ := (D.isRoot_iff hg t).1 ht
  rw [D.root_lt_root_iff] at hhi
  rw [Finset.card_eq_zero] at hcard
  have : i' ∈ (D.rootIndices g).filter (· < j) := Finset.mem_filter.2 ⟨D.mem_rootIndices.2 hi', hhi⟩
  simp [hcard] at this

theorem not_root_above {g : ℕ} {i : Fin D.count}
    (hcard : (D.rootIndices g).card ≤ ((D.rootIndices g).filter (· ≤ i)).card) {x : X} {t : ℝ}
    (hg : P g x ≠ 0) (ht : (P g x).IsRoot t) (hlo : D.root i x < t) : False := by
  obtain ⟨i', rfl, hi'⟩ := (D.isRoot_iff hg t).1 ht
  rw [D.root_lt_root_iff] at hlo
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard
  have : i' ∈ (D.rootIndices g).filter (· ≤ i) := by rw [heq]; exact D.mem_rootIndices.2 hi'
  exact absurd (Finset.mem_filter.1 this).2 (not_le.2 hlo)

/-- The root of index `a` of a member, seen at one point, is a fixed stack root. -/
theorem exists_index {β : ℕ × ℕ} {x₀ : X} {s : ℝ} (hs : IsIndexedRoot (P β.1 x₀) β.2 s) :
    ∃ i, D.root i x₀ = s ∧ (∀ x t, IsIndexedRoot (P β.1 x) β.2 t ↔ D.root i x = t) ∧
      (∀ x t, Below P (some β) x t ↔ D.root i x < t) ∧
      ∀ x t, Above P (some β) x t ↔ t < D.root i x := by
  obtain ⟨i, hi, hdesc⟩ := Delineation.exists_root_eq_of_isIndexedRoot D hs
  refine ⟨i, hi, hdesc, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · exact ⟨fun ⟨u, hu, hut⟩ ↦ ((hdesc x u).1 hu).symm ▸ hut, fun h ↦ ⟨_, (hdesc x _).2 rfl, h⟩⟩
  · exact ⟨fun ⟨u, hu, hut⟩ ↦ ((hdesc x u).1 hu).symm ▸ hut, fun h ↦ ⟨_, (hdesc x _).2 rfl, h⟩⟩

/-- A lower bound below a stack root at one point is below it at every point. -/
theorem below_root {lo : Option (ℕ × ℕ)} {i : Fin D.count} {x₀ : X}
    (h : Below P lo x₀ (D.root i x₀)) (x : X) : Below P lo x (D.root i x) := by
  match lo, h with
  | none, _ => trivial
  | some β, ⟨s, hs, hsi⟩ =>
    obtain ⟨i', hi', -, hb, -⟩ := exists_index D hs
    rw [← hi', D.root_lt_root_iff] at hsi
    exact (hb x _).2 ((D.root_lt_root_iff x).2 hsi)

/-- An upper bound above a stack root at one point is above it at every point. -/
theorem above_root {hi : Option (ℕ × ℕ)} {i : Fin D.count} {x₀ : X}
    (h : Above P hi x₀ (D.root i x₀)) (x : X) : Above P hi x (D.root i x) := by
  match hi, h with
  | none, _ => trivial
  | some β, ⟨s, hs, hsi⟩ =>
    obtain ⟨i', hi', -, -, ha⟩ := exists_index D hs
    rw [← hi', D.root_lt_root_iff] at hsi
    exact (ha x _).2 ((D.root_lt_root_iff x).2 hsi)

end Stack

end HexCoveringsTheory
