/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Local
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
The elimination-set theorem: for a formula all of whose atoms have degree at
most two in the last coordinate,
`(∃ x, φ(ρ, x)) ↔ ∨ t ∈ testPoints φ, guard t ∧ φ[t/x]`.

Soundness evaluates each guarded point along its filter. Completeness takes a
satisfying `x`: either `x` is an active root, or it lies in an interval
immediately right of the largest active root below it, or below every active
root. Atom signs are constant there, by the intermediate value theorem.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly Filter Topology

/-- Every atom has degree at most two in coordinate `n`. -/
def Bounded (n : Nat) (φ : Formula) : Prop :=
  ∀ p ∈ Formula.polys φ, ListPoly.lastDegree n p ≤ 2

/-- If a conjunction or a disjunction is `Bounded`, so is its left operand. -/
theorem Bounded.left {φ ψ : Formula} (h : Bounded n (φ.and ψ) ∨ Bounded n (φ.or ψ)) :
    Bounded n φ := by
  rcases h with h | h <;> exact fun p hp => h p (by simp [hp])

/-- If a conjunction or a disjunction is `Bounded`, so is its right operand. -/
theorem Bounded.right {φ ψ : Formula} (h : Bounded n (φ.and ψ) ∨ Bounded n (φ.or ψ)) :
    Bounded n ψ := by
  rcases h with h | h <;> exact fun p hp => h p (by simp [hp])

/-- For `p` of degree at most two in the last coordinate, the value of `p` at `ρ ++ [x]` is the
value at `x` of the quadratic `quadratic ρ.length p`, whose coefficients are evaluated at `ρ`. -/
theorem ev_quadratic (ρ : List ℝ) (x : ℝ) (p : ListPoly) (hp : lastDegree ρ.length p ≤ 2) :
    ev (ρ ++ [x]) p = qeval ρ (quadratic ρ.length p) x := by
  rw [ev_split ρ x p hp]; rfl

/-! # Substitution along a test point -/

/-- Virtual substitution of a valid test point `t` into a `Bounded` formula `φ`: eventually along
the filter of `t`, `φ` holds at `ρ ++ [x]` iff `substitute ρ.length t φ` holds at `ρ`. -/
theorem substitute_eventually (ρ : List ℝ) (t : Point) (hv : t.Valid ρ) (φ : Formula)
    (hφ : Bounded ρ.length φ) :
    ∀ᶠ x in t.filter ρ, (holds (ρ ++ [x]) φ ↔ holds ρ (substitute ρ.length t φ)) := by
  induction φ with
  | atom p c =>
    obtain ⟨v, hs, he⟩ := t.sign_correct ρ p hv
    filter_upwards [he] with y hy
    simp only [holds, substitute]
    rw [ev_quadratic ρ y p (hφ p (by simp)), hy.cmp, hs.cmp]
  | tt | ff => exact Eventually.of_forall fun _ => Iff.rfl
  | not p ih =>
    filter_upwards [ih hφ] with y hy
    simp [holds, substitute, hy]
  | and p q ihp ihq =>
    filter_upwards [ihp (Bounded.left (.inl hφ)), ihq (Bounded.right (.inl hφ))] with y hp hq
    simp [holds, substitute, hp, hq]
  | or p q ihp ihq =>
    filter_upwards [ihp (Bounded.left (.inr hφ)), ihq (Bounded.right (.inr hφ))] with y hp hq
    simp [holds, substitute, hp, hq]
  | iff p q ihp ihq =>
    filter_upwards [ihp fun r hr => hφ r (by simp [hr]), ihq fun r hr => hφ r (by simp [hr])]
      with y hp hq
    simp [holds, substitute, hp, hq]

/-! # Structure of the elimination set -/

/-- The members of `TestPoint.pair g r` are the root `r` and the point immediately to its right,
both with guard `g`. -/
theorem mem_pair {t : TestPoint} {g : Formula} {r : Root} :
    t ∈ TestPoint.pair g r ↔ t = ⟨g, .root r⟩ ∨ t = ⟨g, .eps r⟩ := by
  simp [TestPoint.pair]

/-- A boundary point of an atom polynomial whose guard holds at `ρ` is valid at `ρ`. -/
theorem boundaries_valid (ρ : List ℝ) (p : ListPoly) {t : TestPoint}
    (ht : t ∈ boundaries ρ.length p) (hg : holds ρ t.guard) : t.point.Valid ρ := by
  unfold boundaries at ht
  simp only [List.mem_append] at ht
  rcases ht with ht | ht
  · split at ht
    · simp at ht
    · split at ht
      · rcases mem_pair.mp ht with rfl | rfl <;>
          simp only [holds_mkAnd, holds_mkAtom, Cmp.toProp] at hg <;>
          exact ⟨by simp [ev_smul, hg.1], by simp, by simp, .inl hg.1⟩
      · rcases List.mem_append.mp ht with ht | ht <;>
          rcases mem_pair.mp ht with rfl | rfl <;>
          simp only [holds_mkAnd, holds_mkAtom, Cmp.toProp] at hg <;>
          exact ⟨by simp [ev_smul, hg.1], hg.2, by simp, .inl hg.1⟩
  · split at ht
    · simp at ht
    · rcases mem_pair.mp ht with rfl | rfl <;>
        simp only [holds_mkAnd, holds_mkAtom, Cmp.toProp] at hg <;>
        exact ⟨hg.2, by simp, hg.1, .inr hg.2⟩

/-- A member of `testPoints n φ` is either `−∞` with guard `tt`, or a boundary point of some atom
polynomial of `φ` whose guard is not `ff`. -/
theorem mem_testPoints {n : Nat} {φ : Formula} {t : TestPoint} :
    t ∈ testPoints n φ ↔ t = ⟨.tt, .negInf⟩ ∨
      (∃ p ∈ Formula.polys φ, t ∈ boundaries n p) ∧ t.guard ≠ .ff := by
  have h : isFalse t.guard = false ↔ ¬ t.guard = .ff := by
    rw [← isFalse_iff]; simp
  simp [testPoints, mem_dedup, h]

/-- A test point of `φ` whose guard holds at `ρ` is valid at `ρ`. -/
theorem testPoints_valid (ρ : List ℝ) (φ : Formula) {t : TestPoint}
    (ht : t ∈ testPoints ρ.length φ) (hg : holds ρ t.guard) : t.point.Valid ρ := by
  rcases mem_testPoints.mp ht with rfl | ⟨⟨p, _, hp⟩, _⟩
  · trivial
  · exact boundaries_valid ρ p hp hg

/-- Each finite root is accompanied by the interval to its right. -/
def PairClosed (L : List TestPoint) : Prop :=
  ∀ t ∈ L, ∀ r, t.point = .root r → (⟨t.guard, .eps r⟩ : TestPoint) ∈ L

/-- The concatenation of pair-closed lists is pair-closed. -/
theorem PairClosed.append {L M : List TestPoint} (hL : PairClosed L) (hM : PairClosed M) :
    PairClosed (L ++ M) := by
  intro t ht r hr
  rcases List.mem_append.mp ht with h | h
  · exact List.mem_append_left _ (hL t h r hr)
  · exact List.mem_append_right _ (hM t h r hr)

/-- `TestPoint.pair g r` is pair-closed. -/
theorem PairClosed.pair (g : Formula) (r : Root) : PairClosed (TestPoint.pair g r) := by
  intro t ht r' hr
  rcases mem_pair.mp ht with rfl | rfl
  · cases hr; simp [TestPoint.pair]
  · cases hr

/-- The empty list is pair-closed. -/
theorem PairClosed.nil : PairClosed [] := by intro t ht; cases ht

/-- The boundary points of an atom polynomial are pair-closed. -/
theorem boundaries_pairClosed (n : Nat) (p : ListPoly) : PairClosed (boundaries n p) := by
  unfold boundaries
  apply PairClosed.append
  · split
    · exact PairClosed.nil
    · dsimp only
      split
      · exact PairClosed.pair _ _
      · exact (PairClosed.pair _ _).append (PairClosed.pair _ _)
  · split
    · exact PairClosed.nil
    · exact PairClosed.pair _ _

/-- If a finite root `r` is a test point of `φ`, so is the point immediately to its right, with the
same guard. -/
theorem eps_mem_testPoints {n : Nat} {φ : Formula} {t : TestPoint} {r : Root}
    (ht : t ∈ testPoints n φ) (hr : t.point = .root r) :
    (⟨t.guard, .eps r⟩ : TestPoint) ∈ testPoints n φ := by
  rcases mem_testPoints.mp ht with rfl | ⟨⟨p, hp, hb⟩, hg⟩
  · cases hr
  · exact mem_testPoints.mpr (.inr ⟨⟨p, hp, boundaries_pairClosed n p t hb r hr⟩, hg⟩)

/-! # Soundness -/

/-- Soundness of the elimination set: for `Bounded` `φ`, if `eliminate ρ.length φ` holds at `ρ`,
then `φ` holds at `ρ ++ [x]` for some `x`. -/
theorem eliminate_sound (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ)
    (h : holds ρ (eliminate ρ.length φ)) : ∃ x, holds (ρ ++ [x]) φ := by
  simp only [eliminate, eliminateAt, holds_mkOrList, List.mem_map] at h
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := h
  rw [holds_mkAnd] at h
  have he := substitute_eventually ρ t.point (testPoints_valid ρ φ ht h.1) φ hφ
  have : ∀ᶠ x in t.point.filter ρ, holds (ρ ++ [x]) φ := by
    filter_upwards [he] with x hx using hx.mpr h.2
  exact this.exists

/-! # Completeness -/

/-- Values of the finite roots whose guards hold. -/
def activeRoots (ρ : List ℝ) (φ : Formula) : Set ℝ :=
  {z | ∃ t ∈ testPoints ρ.length φ, ∃ r, t.point = .root r ∧ holds ρ t.guard ∧ r.real ρ = z}

/-- There are finitely many active roots. -/
theorem activeRoots_finite (ρ : List ℝ) (φ : Formula) : (activeRoots ρ φ).Finite := by
  let f : TestPoint → ℝ := fun t => match t.point with
    | .root r => r.real ρ
    | _ => 0
  apply ((testPoints ρ.length φ).map f).finite_toSet.subset
  rintro z ⟨t, ht, r, hr, _, rfl⟩
  exact List.mem_map.mpr ⟨t, ht, by simp [f, hr]⟩

/-- A formula that holds is not `ff`. -/
theorem guard_ne_ff {ρ : List ℝ} {g : Formula} (h : holds ρ g) : g ≠ .ff := by
  rintro rfl; exact h

/-- The value of a finite boundary root of an atom polynomial of `φ`, whose guard holds at `ρ`, is
an active root. -/
theorem mem_boundaries_root (ρ : List ℝ) (φ : Formula) {p : ListPoly}
    (hp : p ∈ Formula.polys φ) {t : TestPoint} (ht : t ∈ boundaries ρ.length p) {r : Root}
    (hr : t.point = .root r) (hg : holds ρ t.guard) : r.real ρ ∈ activeRoots ρ φ :=
  ⟨t, mem_testPoints.mpr (.inr ⟨⟨p, hp, ht⟩, guard_ne_ff hg⟩), r, hr, hg, rfl⟩

/-- Every real root of a polynomial that does not vanish identically is the value of
one of its finite boundary roots whose guard holds. -/
theorem root_point (ρ : List ℝ) (p : ListPoly) {x : ℝ}
    (hx : qeval ρ (quadratic ρ.length p) x = 0)
    (hnz : ¬ ∀ y, qeval ρ (quadratic ρ.length p) y = 0) :
    ∃ t ∈ boundaries ρ.length p, ∃ r, t.point = .root r ∧ holds ρ t.guard ∧ r.real ρ = x := by
  set n := ρ.length
  set q := quadratic n p with hq
  have hqa : q.a = coeff n 2 p := rfl
  have hqb : q.b = coeff n 1 p := rfl
  have hqc : q.c = coeff n 0 p := rfl
  unfold qeval at hx hnz
  by_cases ha : ev ρ q.a = 0
  · by_cases hb : ev ρ q.b = 0
    · exfalso; apply hnz; intro y
      have : ev ρ q.c = 0 := by simpa [ha, hb] using hx
      simp [ha, hb, this]
    · have hbne : q.b.isEmpty = false := by
        cases h : q.b with
        | nil => simp [h] at hb
        | cons _ _ => rfl
      let r : Root := ⟨neg q.c, [], q.b, [], q.a, p⟩
      let g := mkAnd (mkAtom q.a .eq) (mkAtom q.b .ne)
      have ht : (⟨g, .root r⟩ : TestPoint) ∈ boundaries n p := by
        simp only [boundaries, ← hq, hbne, Bool.false_eq_true, ↓reduceIte, List.mem_append]
        exact .inr (mem_pair.mpr (.inl rfl))
      have hg : holds ρ g := by simp [g, Cmp.toProp, ha, hb]
      have hreal : r.real ρ = x := by
        simp only [Root.real, r, ev_neg, ev_nil, zero_mul, add_zero]
        field_simp
        linarith [show ev ρ q.b * x + ev ρ q.c = 0 by simpa [ha] using hx]
      exact ⟨_, ht, r, rfl, hg, hreal⟩
  · have hane : q.a.isEmpty = false := by
      cases h : q.a with
      | nil => simp [h] at ha
      | cons _ _ => rfl
    set D := sub (mul q.b q.b) (smul 4 (mul q.a q.c)) with hD
    have hDv : ev ρ D = (2 * ev ρ q.a * x + ev ρ q.b) ^ 2 := by
      simp only [hD, ev_sub, ev_mul, ev_smul]; push_cast
      linear_combination (-4 * ev ρ q.a) * hx
    have hD0 : 0 ≤ ev ρ D := by rw [hDv]; positivity
    let g := mkAnd (mkAtom q.a .ne) (mkAtom D .ge)
    have hg : holds ρ g := by simp [g, Cmp.toProp, ha, hD0]
    have hsq := Real.sqrt_sq_eq_abs (2 * ev ρ q.a * x + ev ρ q.b)
    rw [← hDv] at hsq
    have h2a : 2 * ev ρ q.a ≠ 0 := by simpa using ha
    by_cases hDe : D.isEmpty
    · let r : Root := ⟨neg q.b, [], smul 2 q.a, [], [], p⟩
      have ht : (⟨g, .root r⟩ : TestPoint) ∈ boundaries n p := by
        simp only [boundaries, ← hq, hane, Bool.false_eq_true, ↓reduceIte, List.mem_append]
        refine .inl ?_
        simp only [← hD, hDe, ↓reduceIte]
        exact mem_pair.mpr (.inl rfl)
      have h0 : 2 * ev ρ q.a * x + ev ρ q.b = 0 := by
        have := ev_isEmpty hDe ρ; rw [hDv] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
      have hreal : r.real ρ = x := by
        simp only [Root.real, r, ev_neg, ev_nil, zero_mul, add_zero, ev_smul]
        push_cast
        field_simp
        linarith
      exact ⟨_, ht, r, rfl, hg, hreal⟩
    · have hDe' : D.isEmpty = false := by simpa using hDe
      rcases abs_choice (2 * ev ρ q.a * x + ev ρ q.b) with hs | hs
      · let r : Root := ⟨neg q.b, const n 1, smul 2 q.a, D, [], p⟩
        have ht : (⟨g, .root r⟩ : TestPoint) ∈ boundaries n p := by
          simp only [boundaries, ← hq, hane, Bool.false_eq_true, ↓reduceIte, List.mem_append]
          refine .inl ?_
          simp only [← hD, hDe', Bool.false_eq_true, ↓reduceIte, List.mem_append]
          exact .inl (mem_pair.mpr (.inl rfl))
        have hreal : r.real ρ = x := by
          simp only [Root.real, r, ev_neg, ev_const, ev_smul, hsq, hs]
          push_cast
          field_simp
          ring
        exact ⟨_, ht, r, rfl, hg, hreal⟩
      · let r : Root := ⟨neg q.b, const n (-1), smul 2 q.a, D, [], p⟩
        have ht : (⟨g, .root r⟩ : TestPoint) ∈ boundaries n p := by
          simp only [boundaries, ← hq, hane, Bool.false_eq_true, ↓reduceIte, List.mem_append]
          refine .inl ?_
          simp only [← hD, hDe', Bool.false_eq_true, ↓reduceIte, List.mem_append]
          exact .inr (mem_pair.mpr (.inl rfl))
        have hreal : r.real ρ = x := by
          simp only [Root.real, r, ev_neg, ev_const, ev_smul, hsq, hs]
          push_cast
          field_simp
          ring
        exact ⟨_, ht, r, rfl, hg, hreal⟩

/-- Every real root of a polynomial that does not vanish identically is an active root. -/
theorem root_covered (ρ : List ℝ) (φ : Formula) {p : ListPoly} (hp : p ∈ Formula.polys φ)
    {x : ℝ} (hx : qeval ρ (quadratic ρ.length p) x = 0)
    (hnz : ¬ ∀ y, qeval ρ (quadratic ρ.length p) y = 0) : x ∈ activeRoots ρ φ := by
  obtain ⟨t, ht, r, hr, hg, rfl⟩ := root_point ρ p hx hnz
  exact mem_boundaries_root ρ φ hp ht hr hg

/-- A polynomial of degree at most two is continuous in `x`. -/
theorem qeval_continuous (ρ : List ℝ) (q : Quadratic) : Continuous (qeval ρ q) := by
  unfold qeval; fun_prop

/-- A polynomial without a zero on `[a, b]` has the same sign at both ends. -/
theorem sameSign_of_noRoot (ρ : List ℝ) (q : Quadratic) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ y ∈ Set.Icc a b, qeval ρ q y ≠ 0) : SameSign (qeval ρ q a) (qeval ρ q b) := by
  have ha := h a ⟨le_rfl, hab⟩
  have hb := h b ⟨hab, le_rfl⟩
  have hc := (qeval_continuous ρ q).continuousOn (s := Set.Icc a b)
  refine ⟨⟨fun h => absurd h ha, fun h => absurd h hb⟩, ⟨fun hpa => ?_, fun hpb => ?_⟩⟩
  · by_contra hn
    have hnb : qeval ρ q b < 0 := lt_of_le_of_ne (not_lt.mp hn) hb
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab hc ⟨hnb.le, hpa.le⟩
    exact h c hc hc0
  · by_contra hn
    have hna : qeval ρ q a < 0 := lt_of_le_of_ne (not_lt.mp hn) ha
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hc ⟨hna.le, hpb.le⟩
    exact h c hc hc0

/-- If every atom polynomial of `φ` has the same sign at `ρ ++ [x]` and at `ρ ++ [y]`, then `φ`
holds at one iff it holds at the other. -/
theorem holds_congr (ρ : List ℝ) (φ : Formula) {x y : ℝ}
    (h : ∀ p ∈ Formula.polys φ, SameSign (ev (ρ ++ [x]) p) (ev (ρ ++ [y]) p)) :
    holds (ρ ++ [x]) φ ↔ holds (ρ ++ [y]) φ := by
  induction φ with
  | atom p c => exact (h p (by simp)).cmp c
  | tt | ff => exact Iff.rfl
  | not p ih => exact not_congr (ih h)
  | and p q ihp ihq =>
    exact and_congr (ihp fun r hr => h r (by simp [hr]))
      (ihq fun r hr => h r (by simp [hr]))
  | or p q ihp ihq =>
    exact or_congr (ihp fun r hr => h r (by simp [hr]))
      (ihq fun r hr => h r (by simp [hr]))
  | iff p q ihp ihq =>
    exact iff_congr (ihp fun r hr => h r (by simp [hr]))
      (ihq fun r hr => h r (by simp [hr]))

/-- On an interval `[y, x]` containing no active root, truth is constant. -/
theorem holds_of_noRoot (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) {x y : ℝ}
    (hyx : y ≤ x) (h : ∀ z ∈ Set.Icc y x, z ∉ activeRoots ρ φ) :
    holds (ρ ++ [y]) φ ↔ holds (ρ ++ [x]) φ := by
  apply holds_congr
  intro p hp
  rw [ev_quadratic ρ y p (hφ p hp), ev_quadratic ρ x p (hφ p hp)]
  by_cases hz : ∀ z, qeval ρ (quadratic ρ.length p) z = 0
  · rw [hz, hz]; exact SameSign.refl 0
  · exact sameSign_of_noRoot ρ _ hyx fun z hz' h0 => h z hz' (root_covered ρ φ hp h0 hz)

/-- Completeness of the elimination set: for `Bounded` `φ`, if `φ` holds at `ρ ++ [x]`, then
`eliminate ρ.length φ` holds at `ρ`. -/
theorem eliminate_complete (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) {x : ℝ}
    (hx : holds (ρ ++ [x]) φ) : holds ρ (eliminate ρ.length φ) := by
  simp only [eliminate, eliminateAt, holds_mkOrList, List.mem_map]
  -- A guarded point along whose filter the formula eventually agrees with `x`.
  suffices ∃ t ∈ testPoints ρ.length φ, holds ρ t.guard ∧
      ∀ᶠ y in t.point.filter ρ, (holds (ρ ++ [y]) φ ↔ holds (ρ ++ [x]) φ) by
    obtain ⟨t, ht, hg, he⟩ := this
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    rw [holds_mkAnd]
    refine ⟨hg, ?_⟩
    have hs := substitute_eventually ρ t.point (testPoints_valid ρ φ ht hg) φ hφ
    obtain ⟨y, hy1, hy2⟩ := (hs.and he).exists
    exact hy1.mp (hy2.mpr hx)
  by_cases hxR : x ∈ activeRoots ρ φ
  · obtain ⟨t, ht, r, hr, hg, hrx⟩ := hxR
    refine ⟨t, ht, hg, ?_⟩
    rw [hr]
    simp only [Point.filter, eventually_pure, hrx]
  set B := activeRoots ρ φ ∩ Set.Iio x
  have hB : B.Finite := (activeRoots_finite ρ φ).subset Set.inter_subset_left
  by_cases hne : B.Nonempty
  · obtain ⟨m, hmB, hmax⟩ := hB.exists_maximal hne
    obtain ⟨⟨t, ht, r, hr, hg, hrm⟩, hmx⟩ := hmB
    refine ⟨⟨t.guard, .eps r⟩, eps_mem_testPoints ht hr, hg, ?_⟩
    simp only [Point.filter, hrm]
    filter_upwards [Ioc_mem_nhdsGT hmx] with y hy
    refine holds_of_noRoot ρ φ hφ hy.2 fun z hz hzR => ?_
    rcases (hz.2).lt_or_eq with hzx | rfl
    · have := hmax ⟨hzR, hzx⟩ (le_of_lt (lt_of_lt_of_le hy.1 hz.1))
      exact absurd this (not_le.mpr (lt_of_lt_of_le hy.1 hz.1))
    · exact hxR hzR
  · refine ⟨⟨.tt, .negInf⟩, mem_testPoints.mpr (.inl rfl), trivial, ?_⟩
    simp only [Point.filter]
    filter_upwards [eventually_le_atBot x] with y hy
    refine holds_of_noRoot ρ φ hφ hy fun z hz hzR => ?_
    rcases (hz.2).lt_or_eq with hzx | rfl
    · exact hne ⟨z, hzR, hzx⟩
    · exact hxR hzR

/-- The elimination-set theorem: if every term in every atom of `φ` has exponent at most two in
coordinate `ρ.length` (`Bounded`), the test-point formula `eliminate ρ.length φ` holds at `ρ`
exactly when `φ` holds at `ρ ++ [x]` for some real `x`. -/
theorem eliminate_correct (ρ : List ℝ) (φ : Formula) (hφ : Bounded ρ.length φ) :
    (∃ x, holds (ρ ++ [x]) φ) ↔ holds ρ (eliminate ρ.length φ) :=
  ⟨fun ⟨_, hx⟩ => eliminate_complete ρ φ hφ hx, eliminate_sound ρ φ hφ⟩

end Hex.VirtualSubst
