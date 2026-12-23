/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst
public import HexVirtualSubstTheory.Correct
public import HexVirtualSubstTheory.Gauss

@[expose] public section

/-!
Correctness of the restricted elimination set `Kernel.elimSet`.

When `p = 0` is an equation of a top-level conjunct and `p` does not vanish
identically in the eliminated variable, every solution is a root of `p`, so
the finite roots of `p` are an elimination set by themselves.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly Filter

/-- If `Kernel.nonvanishing` accepts `p`, then the quadratic in the last variable
obtained from `p` does not vanish identically at `ρ`: some real `y` makes it nonzero. -/
theorem not_vanish {ρ : List ℝ} {p : ListPoly} (h : Kernel.nonvanishing ρ.length p = true) :
    ¬ ∀ y, qeval ρ (quadratic ρ.length p) y = 0 := by
  intro hz
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz (-1)
  simp only [qeval] at h0 h1 h2
  have hc : ev ρ (quadratic ρ.length p).c = 0 := by linarith
  have ha : ev ρ (quadratic ρ.length p).a = 0 := by linarith
  have hb : ev ρ (quadratic ρ.length p).b = 0 := by linarith
  have key : ∀ c : ListPoly, ev ρ c = 0 →
      (match ListPoly.constVal? c with | some v => v != 0 | none => false) = true → False := by
    intro c hc h
    cases hv : ListPoly.constVal? c with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      have := ev_constVal hv ρ
      rw [hc] at this
      have hv0 : v = 0 := by exact_mod_cast this.symm
      subst hv0
      cases h
  unfold Kernel.nonvanishing at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact key _ ha h
  · exact key _ hb h
  · exact key _ hc h

/-- A test point lies in `Kernel.rootPoints n p` exactly when it is one of the
`boundaries n p`, is a finite root, and its guard is not the literal `false`. -/
theorem mem_rootPoints {n : Nat} {p : ListPoly} {t : TestPoint} :
    t ∈ Kernel.rootPoints n p ↔
      t ∈ boundaries n p ∧ (∃ r, t.point = .root r) ∧ t.guard ≠ .ff := by
  have h : isFalse t.guard = false ↔ ¬ t.guard = .ff := by
    rw [← isFalse_iff]; simp
  simp only [Kernel.rootPoints, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', h]
  constructor
  · rintro ⟨hb, hr, hg⟩
    refine ⟨hb, ?_, hg⟩
    split at hr
    · exact ⟨_, by assumption⟩
    · cases hr
  · rintro ⟨hb, ⟨r, hr⟩, hg⟩
    exact ⟨hb, by rw [hr], hg⟩

/-- The restricted set is a subset of the full one. -/
theorem elimSet_sub {n : Nat} {φ : Formula} {t : TestPoint} (ht : t ∈ Kernel.elimSet n φ) :
    t ∈ testPoints n φ := by
  unfold Kernel.elimSet at ht
  split at ht
  · rename_i p hp
    obtain ⟨hb, -, hg⟩ := mem_rootPoints.mp ht
    have hpe := List.mem_of_find?_eq_some hp
    exact mem_testPoints.mpr
      (.inr ⟨⟨p, Gauss.mem_polys_of_mem_equations false φ hpe, hb⟩, hg⟩)
  · exact ht

/-- Soundness of the restricted elimination set: for `φ` bounded in coordinate `ρ.length`,
if the disjunction over `Kernel.elimSet` of the guarded substitutions holds at `ρ`, then
`φ` holds at `ρ ++ [x]` for some real `x`. -/
theorem elimSet_sound (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ)
    (h : holds ρ (eliminateAt ρ.length (Kernel.elimSet ρ.length φ) φ)) :
    ∃ x, holds (ρ ++ [x]) φ := by
  simp only [eliminateAt, holds_mkOrList, List.mem_map] at h
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := h
  rw [holds_mkAnd] at h
  have he := substitute_eventually ρ t.point
    (testPoints_valid ρ φ (elimSet_sub ht) h.1) φ hφ
  have : ∀ᶠ x in t.point.filter ρ, holds (ρ ++ [x]) φ := by
    filter_upwards [he] with x hx using hx.mpr h.2
  exact this.exists

/-- Completeness of the restricted elimination set: for `φ` bounded in coordinate
`ρ.length`, if `φ` holds at `ρ ++ [x]` for some `x`, then the disjunction over
`Kernel.elimSet` of the guarded substitutions holds at `ρ`. -/
theorem elimSet_complete (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) {x : ℝ}
    (hx : holds (ρ ++ [x]) φ) : holds ρ (eliminateAt ρ.length (Kernel.elimSet ρ.length φ) φ) := by
  unfold Kernel.elimSet
  split
  · rename_i p hp
    have hpe := List.mem_of_find?_eq_some hp
    have hnv := List.find?_some hp
    have hpp := Gauss.mem_polys_of_mem_equations false φ hpe
    have hev := Gauss.ev_of_mem_equations (ρ ++ [x]) false φ (by simpa using hx) p hpe
    rw [ev_quadratic ρ x p (hφ p hpp)] at hev
    obtain ⟨t, ht, r, hr, hg, hrx⟩ := root_point ρ p hev (not_vanish hnv)
    simp only [eliminateAt, holds_mkOrList, List.mem_map]
    refine ⟨_, ⟨t, mem_rootPoints.mpr ⟨ht, ⟨r, hr⟩, guard_ne_ff hg⟩, rfl⟩, ?_⟩
    rw [holds_mkAnd]
    refine ⟨hg, ?_⟩
    have hs := substitute_eventually ρ t.point (boundaries_valid ρ p ht hg) φ hφ
    rw [hr] at hs
    simp only [Point.filter, eventually_pure, hrx] at hs
    rw [hr]
    exact hs.mp hx
  · exact eliminate_complete ρ φ hφ hx

/-- The elimination-set theorem for the restricted set. -/
theorem elimSet_correct (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) :
    (∃ x, holds (ρ ++ [x]) φ) ↔
      holds ρ (eliminateAt ρ.length (Kernel.elimSet ρ.length φ) φ) :=
  ⟨fun ⟨_, hx⟩ => elimSet_complete ρ φ hφ hx, elimSet_sound ρ φ hφ⟩

end Hex.VirtualSubst
