/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringProjection

/-!
Delineations of the required families of a covering-characterization certificate.

A subfamily of a level whose own Collins projection is sign-invariant on a preconnected base is
delineated over the base (`nonempty_delineation_of`); the required singletons and pairs are such
subfamilies (`nonempty_delineation_single`, `nonempty_delineation_pair`).
-/

@[expose] public section

open Polynomial Hex Hex.Coverings TauCeti Set

namespace HexCoveringsTheory

variable {k : ℕ} {S : Set (Fin k → ℝ)} {fam : List KPoly}

/-- The members of a level at the indices satisfying `M`, in Tau Ceti's form. -/
noncomputable def subMembers (k : ℕ) (fam : List KPoly) (M : ℕ → Prop) [DecidablePred M] :
    Finset (MvPolynomial (Fin k) ℤ)[X] :=
  (((List.range fam.length).filter fun i ↦ decide (M i)).map
    fun i ↦ member k (fam.getD i [])).toFinset

/-- A subfamily of a level whose Collins projection is sign-invariant on a preconnected base is
delineated over the base. -/
theorem nonempty_delineation_of [Nonempty S] (hS : IsPreconnected S)
    (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) (M : ℕ → Prop) [DecidablePred M]
    (hproj : ∀ q ∈ (subMembers k fam M).collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S) :
    Nonempty (Delineation fun i (x : S) ↦ if M i then famFibre fam i (List.ofFn x.1) else 0) := by
  classical
  have hget {i : ℕ} (hi : i < fam.length) : fam.getD i [] = fam[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS hproj
  have hfib {i : ℕ} (hi : i < fam.length) (x : S) :
      (member k (fam.getD i [])).map (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x.1) =
        famFibre fam i (List.ofFn x.1) := by
    rw [famFibre, hget hi]
    exact map_finSuccEquiv_eq_fibre (harity _ (List.getElem_mem hi)) x.1
  refine ⟨Delineation.ofMembers D _ (fun i ↦ ?_) (fun p ↦ ?_)⟩
  · by_cases hi : M i ∧ i < fam.length
    · refine Or.inr ⟨⟨member k (fam.getD i []), ?_⟩, funext fun x ↦ ?_⟩
      · simp only [subMembers, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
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
    simp only [subMembers, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp
    obtain ⟨i, ⟨hi, hMi⟩, rfl⟩ := hp
    exact ⟨i, funext fun x ↦ by simp only [hMi, ite_true]; exact (hfib hi x).symm⟩

theorem subMembers_single {q : ℕ} {f : KPoly} (hf : fam[q]? = some f) :
    subMembers k fam (· = q) = ([f].map (member k)).toFinset := by
  classical
  have hq : q < fam.length := (List.getElem?_eq_some_iff.1 hf).1
  have hget : fam.getD q [] = f := by simp [List.getD_eq_getElem?_getD, hf]
  ext p
  simp only [subMembers, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_singleton]
  constructor
  · rintro ⟨i, ⟨-, rfl⟩, rfl⟩
    exact ⟨f, rfl, by rw [hget]⟩
  · rintro ⟨g, rfl, rfl⟩
    exact ⟨q, ⟨hq, rfl⟩, by rw [hget]⟩

theorem subMembers_pair {q d : ℕ} {f g : KPoly} (hf : fam[q]? = some f) (hg : fam[d]? = some g) :
    subMembers k fam (fun i ↦ i = q ∨ i = d) = ([f, g].map (member k)).toFinset := by
  classical
  have hq : q < fam.length := (List.getElem?_eq_some_iff.1 hf).1
  have hd : d < fam.length := (List.getElem?_eq_some_iff.1 hg).1
  have hgq : fam.getD q [] = f := by simp [List.getD_eq_getElem?_getD, hf]
  have hgd : fam.getD d [] = g := by simp [List.getD_eq_getElem?_getD, hg]
  ext p
  simp only [subMembers, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, ⟨-, rfl | rfl⟩, rfl⟩
    · exact ⟨f, .inl rfl, by rw [hgq]⟩
    · exact ⟨g, .inr rfl, by rw [hgd]⟩
  · rintro ⟨h, rfl | rfl, rfl⟩
    · exact ⟨q, ⟨hq, .inl rfl⟩, by rw [hgq]⟩
    · exact ⟨d, ⟨hd, .inr rfl⟩, by rw [hgd]⟩

end HexCoveringsTheory
