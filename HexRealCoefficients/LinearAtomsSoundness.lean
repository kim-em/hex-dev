/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.LinearAtoms
public import HexRealCoefficients.PolynomialSoundness

/-! Soundness of the linear-atom certificate of `LinearAtoms`. When the bounds
contain the valuation, the merge walk of a checked certificate emits only pairs
of intersecting cells from the decompositions of the line cut out by the
isolated roots and by the rational points, these pairs cover the real line, and
every polynomial of the formula has its exact sign on each pair. A true verdict of the quantifier fold therefore proves the quantified
source formula (`check_sound`), and a false verdict refutes it
(`check_refutes`). -/

public section

namespace Hex.RCF.RealCoefficients.LinearAtoms
open Hex Hex.RealFormula Hex.OrderedFn.Oracle Hex.RealClosure HexPolyTheory.Interpret

attribute [local instance 2500] MvPoly.instZero MvPoly.instOneOfLawfulBEq
  MvPoly.instAddOfLawfulBEq
  MvPoly.instMulOfAddOfLawfulBEq MvPoly.instNegOfLawfulBEq MvPoly.instSubOfAddOfNegOfLawfulBEq
  MvPoly.instNatCast

/-- The polynomials of `ofPolys ps` are `ps`. -/
theorem polys_ofPolys (ps : List (RealFormula.Poly m)) : (ofPolys ps).polys = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ofPolys, ih]

/-! Cells as intervals with optional bounds. -/

/-- An open cell is the set strictly between its present neighbouring points. -/
theorem region_open {m : Nat} (R : Fin m → ℝ) (c : Fin (m + 1)) (x : ℝ) :
    Cell.Region R (.open c) x ↔
      (∀ h : 0 < c.val, R ⟨c.val - 1, by omega⟩ < x) ∧ (∀ h : c.val < m, x < R ⟨c.val, h⟩) := by
  by_cases hzero : m = 0
  · subst hzero
    have hc : c.val = 0 := by omega
    simp [Cell.Region]
  by_cases hleft : c.val = 0
  · simp only [Cell.Region, hzero, hleft, dite_false, dite_true]
    constructor
    · intro hx
      exact ⟨fun h => absurd h (by omega), fun _ => hx⟩
    · intro hx
      exact hx.2 (by omega)
  by_cases hright : c.val = m
  · simp only [Cell.Region, hzero, hright, dite_false, dite_true]
    constructor
    · intro hx
      refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      simpa [hright] using hx
    · intro hx
      simpa [hright] using hx.1 (by omega)
  · simp only [Cell.Region, hzero, hleft, hright, dite_false]
    constructor
    · intro hx
      exact ⟨fun _ => hx.1, fun _ => hx.2⟩
    · intro hx
      exact ⟨hx.1 (by omega), hx.2 (by omega)⟩

/-- Finitely many lower bounds below finitely many upper bounds leave room
for a point. -/
theorem exists_between_lists (lows highs : List ℝ)
    (h : ∀ l ∈ lows, ∀ u ∈ highs, l < u) :
    ∃ x, (∀ l ∈ lows, l < x) ∧ ∀ u ∈ highs, x < u := by
  classical
  by_cases hl : lows = []
  · subst hl
    by_cases hh : highs = []
    · subst hh
      exact ⟨0, by simp, by simp⟩
    · let t := highs.toFinset
      have ht : t.Nonempty := List.toFinset_nonempty_iff _ |>.mpr hh
      refine ⟨t.min' ht - 1, by simp, fun u hu => ?_⟩
      have := t.min'_le u (List.mem_toFinset.mpr hu)
      linarith
  · let s := lows.toFinset
    have hs : s.Nonempty := List.toFinset_nonempty_iff _ |>.mpr hl
    by_cases hh : highs = []
    · subst hh
      refine ⟨s.max' hs + 1, fun l hl' => ?_, by simp⟩
      have := s.le_max' l (List.mem_toFinset.mpr hl')
      linarith
    · let t := highs.toFinset
      have ht : t.Nonempty := List.toFinset_nonempty_iff _ |>.mpr hh
      have hlt : s.max' hs < t.min' ht := by
        have hmax : s.max' hs ∈ s := s.max'_mem hs
        have hmin : t.min' ht ∈ t := t.min'_mem ht
        exact h _ (List.mem_toFinset.mp hmax) _ (List.mem_toFinset.mp hmin)
      obtain ⟨x, hx1, hx2⟩ := exists_between hlt
      refine ⟨x, fun l hl' => ?_, fun u hu => ?_⟩
      · exact lt_of_le_of_lt (s.le_max' l (List.mem_toFinset.mpr hl')) hx1
      · exact lt_of_lt_of_le hx2 (t.min'_le u (List.mem_toFinset.mpr hu))

/-! Separation by one merge walk. -/

/-- An accepted walk places every interval weakly on one side of every point. -/
theorem sides_spec (fuel : Nat) (last : Option Rat) (is : List DyadicInterval) (qs : List Rat)
    (sorted : qs.Pairwise (· < ·)) (above : ∀ p ∈ last, ∀ q ∈ qs, p ≤ q)
    (accepted : sides fuel last is qs = true) :
    ∀ I ∈ is, (∀ q ∈ qs, I.upper.toRat ≤ q ∨ q ≤ I.lower.toRat) ∧
      ∀ p ∈ last, p ≤ I.lower.toRat := by
  induction fuel generalizing last is qs with
  | zero => simp [sides] at accepted
  | succ fuel ih =>
    cases is with
    | nil => simp
    | cons I is =>
      cases qs with
      | nil =>
        simp only [sides, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at accepted
        obtain ⟨hlast, rest⟩ := accepted
        have later := ih last is [] List.Pairwise.nil (by simp) rest
        intro J hJ
        rcases List.mem_cons.mp hJ with rfl | hJ
        · exact ⟨by simp, fun p hp => hlast p hp⟩
        · exact later J hJ
      | cons q qs =>
        have tail := List.pairwise_cons.mp sorted
        by_cases hq : q ≤ I.lower.toRat
        · simp only [sides, hq, decide_true, ite_true] at accepted
          have later := ih (some q) (I :: is) qs tail.2
            (fun p hp q' hq' => by
              rw [Option.mem_def, Option.some_inj] at hp
              exact hp ▸ le_of_lt (tail.1 q' hq')) accepted
          intro J hJ
          obtain ⟨hrest, hq'⟩ := later J hJ
          have hqJ := hq' q rfl
          refine ⟨fun q' hq'' => ?_, fun p hp => ?_⟩
          · rcases List.mem_cons.mp hq'' with rfl | hq''
            · exact Or.inr hqJ
            · exact hrest q' hq''
          · exact le_trans (above p hp q (by simp)) hqJ
        · simp only [sides, hq, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true,
            Option.all_eq_true, decide_eq_true_eq] at accepted
          obtain ⟨⟨hlast, hup⟩, rest⟩ := accepted
          have later := ih last is (q :: qs) sorted above rest
          intro J hJ
          rcases List.mem_cons.mp hJ with rfl | hJ
          · refine ⟨fun q' hq' => Or.inl ?_, fun p hp => hlast p hp⟩
            rcases List.mem_cons.mp hq' with rfl | hq'
            · exact hup
            · exact le_trans hup (le_of_lt (tail.1 q' hq'))
          · exact later J hJ

/-- A list accepted by `ascending` is strictly increasing. -/
theorem pairwise_of_ascending : ∀ {qs : List Rat}, ascending qs = true → qs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | p :: q :: qs, h => by
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := pairwise_of_ascending h.2
    refine List.Pairwise.cons (fun x hx => ?_) tail
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp tail).1 x hx)

/-- When `separated` accepts sorted points, every point lies on or above the upper endpoint
or on or below the lower endpoint of every interval. -/
theorem separated_spec {intervals : Array DyadicInterval} {points : Array Rat}
    (sorted : points.toList.Pairwise (· < ·)) (apart : separated intervals points = true)
    (i : Fin intervals.size) (j : Fin points.size) :
    intervals[i].upper.toRat ≤ points[j] ∨ points[j] ≤ intervals[i].lower.toRat :=
  (sides_spec _ none _ _ sorted (by simp) apart intervals[i] (by simp)).1 points[j] (by simp)

/-! Comparisons between root intervals and rational points. -/

section Compare

variable {intervals : Array DyadicInterval} {points : Array Rat}
variable (A : Fin intervals.size → ℝ)
variable (inside : ∀ i, HexRealRootsTheory.Dyadic.toReal intervals[i].lower < A i ∧
  A i < HexRealRootsTheory.Dyadic.toReal intervals[i].upper)
variable (apart : ∀ (i : Fin intervals.size) (j : Fin points.size),
  intervals[i].upper.toRat ≤ points[j] ∨ points[j] ≤ intervals[i].lower.toRat)

/-- The real rational points. -/
@[expose] noncomputable def real (points : Array Rat) (j : Fin points.size) : ℝ :=
  ((points[j] : ℚ) : ℝ)

include inside apart in
/-- If each root `A i` lies strictly inside its interval and each point is on or above the
upper endpoint or on or below the lower endpoint of every interval, then an interval's upper
endpoint is at most a point exactly when the root it isolates is below that point. -/
theorem upper_le_iff (i : Fin intervals.size) (j : Fin points.size) :
    intervals[i].upper.toRat ≤ points[j] ↔ A i < real points j := by
  have side := apart i j
  have hl := (inside i).1
  have hu := (inside i).2
  simp only [HexRealRootsTheory.toReal_eq_cast_toRat] at hl hu
  constructor
  · intro hle
    have : ((intervals[i].upper.toRat : ℚ) : ℝ) ≤ ((points[j] : ℚ) : ℝ) := by exact_mod_cast hle
    exact lt_of_lt_of_le hu this
  · intro hlt
    rcases side with hle | hge
    · exact hle
    · have hge : ((points[j] : ℚ) : ℝ) ≤ ((intervals[i].lower.toRat : ℚ) : ℝ) := by
        exact_mod_cast hge
      exact absurd (lt_trans hlt (lt_of_le_of_lt hge hl)) (lt_irrefl _)

include inside apart in
/-- If each root `A i` lies strictly inside its interval and each point is on or above the
upper endpoint or on or below the lower endpoint of every interval, then an interval's upper
endpoint exceeds a point exactly when the root it isolates is above that point. -/
theorem not_upper_le_iff (i : Fin intervals.size) (j : Fin points.size) :
    ¬ intervals[i].upper.toRat ≤ points[j] ↔ real points j < A i := by
  have side := apart i j
  have hl := (inside i).1
  have hu := (inside i).2
  simp only [HexRealRootsTheory.toReal_eq_cast_toRat] at hl hu
  rw [upper_le_iff A inside apart]
  constructor
  · intro hnot
    rcases side with hle | hge
    · have hle : ((intervals[i].upper.toRat : ℚ) : ℝ) ≤ ((points[j] : ℚ) : ℝ) := by
        exact_mod_cast hle
      exact absurd (lt_of_lt_of_le hu hle) hnot
    · have hge : ((points[j] : ℚ) : ℝ) ≤ ((intervals[i].lower.toRat : ℚ) : ℝ) := by
        exact_mod_cast hge
      exact lt_of_le_of_lt hge hl
  · intro hlt hlt'
    exact absurd (lt_trans hlt hlt') (lt_irrefl _)

/-- The present lower bounds of the open cells `a` and `c`. -/
noncomputable def lows (a : Fin (intervals.size + 1)) (c : Fin (points.size + 1)) : List ℝ :=
  (if h : 0 < a.val then [A ⟨a.val - 1, by omega⟩] else []) ++
    (if h : 0 < c.val then [real points ⟨c.val - 1, by omega⟩] else [])

/-- The present upper bounds of the open cells `a` and `c`. -/
noncomputable def highs (a : Fin (intervals.size + 1)) (c : Fin (points.size + 1)) : List ℝ :=
  (if h : a.val < intervals.size then [A ⟨a.val, h⟩] else []) ++
    (if h : c.val < points.size then [real points ⟨c.val, h⟩] else [])

/-- The members of `lows A a c`: the root below cell `a` and the point below cell `c`,
when present. -/
theorem mem_lows {a : Fin (intervals.size + 1)} {c : Fin (points.size + 1)} {l : ℝ} : l ∈ lows A a c ↔
    (∃ h : 0 < a.val, l = A ⟨a.val - 1, by omega⟩) ∨
      ∃ h : 0 < c.val, l = real points ⟨c.val - 1, by omega⟩ := by
  simp only [lows, List.mem_append]
  constructor
  · rintro (hl | hl) <;> [left; right] <;> split at hl <;>
      simp only [List.mem_singleton, List.not_mem_nil] at hl <;> exact ⟨by assumption, hl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp [h]

/-- The members of `highs A a c`: the root above cell `a` and the point above cell `c`,
when present. -/
theorem mem_highs {a : Fin (intervals.size + 1)} {c : Fin (points.size + 1)} {u : ℝ} : u ∈ highs A a c ↔
    (∃ h : a.val < intervals.size, u = A ⟨a.val, h⟩) ∨
      ∃ h : c.val < points.size, u = real points ⟨c.val, h⟩ := by
  simp only [highs, List.mem_append]
  constructor
  · rintro (hl | hl) <;> [left; right] <;> split at hl <;>
      simp only [List.mem_singleton, List.not_mem_nil] at hl <;> exact ⟨by assumption, hl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp [h]

/-- A point lies in two open cells exactly when it lies above their lower
bounds and below their upper bounds. -/
theorem open_iff (a : Fin (intervals.size + 1)) (c : Fin (points.size + 1)) (x : ℝ) :
    Cell.Region A (.open a) x ∧ Cell.Region (real points) (.open c) x ↔
      (∀ l ∈ lows A a c, l < x) ∧ ∀ u ∈ highs A a c, x < u := by
  rw [region_open, region_open]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun l hl => ?_, fun u hu => ?_⟩
    · rcases (mem_lows A).mp hl with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact h1 h
      · exact h3 h
    · rcases (mem_highs A).mp hu with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact h2 h
      · exact h4 h
  · rintro ⟨hl, hu⟩
    exact ⟨⟨fun h => hl _ ((mem_lows A).mpr (Or.inl ⟨h, rfl⟩)),
        fun h => hu _ ((mem_highs A).mpr (Or.inl ⟨h, rfl⟩))⟩,
      fun h => hl _ ((mem_lows A).mpr (Or.inr ⟨h, rfl⟩)),
        fun h => hu _ ((mem_highs A).mpr (Or.inr ⟨h, rfl⟩))⟩

/-- The walk's comparison of the next interval with the next point. -/
theorem rootNext_true {a : Fin (intervals.size + 1)} {c : Fin (points.size + 1)}
    (h : rootNext (intervals.toList.drop a.val) (points.toList.drop c.val) = true) :
    ∃ ha : a.val < intervals.size, ∀ hc : c.val < points.size,
      intervals[a.val].upper.toRat ≤ points[c.val] := by
  by_cases ha : a.val < intervals.size
  · refine ⟨ha, fun hc => ?_⟩
    rw [List.drop_eq_getElem_cons (l := intervals.toList) (i := a.val) (by simpa using ha),
      List.drop_eq_getElem_cons (l := points.toList) (i := c.val) (by simpa using hc)] at h
    simpa [rootNext] using h
  · rw [List.drop_eq_nil_of_le (as := intervals.toList) (i := a.val) (by simp; omega)] at h
    simp [rootNext] at h

/-- When the walk does not take the next interval first and an interval remains, a point
remains and lies below that interval's upper endpoint. -/
theorem rootNext_false {a : Fin (intervals.size + 1)} {c : Fin (points.size + 1)}
    (h : rootNext (intervals.toList.drop a.val) (points.toList.drop c.val) = false)
    (ha : a.val < intervals.size) :
    ∃ hc : c.val < points.size, ¬ intervals[a.val].upper.toRat ≤ points[c.val] := by
  rw [List.drop_eq_getElem_cons (l := intervals.toList) (i := a.val) (by simpa using ha)] at h
  by_cases hc : c.val < points.size
  · rw [List.drop_eq_getElem_cons (l := points.toList) (i := c.val) (by simpa using hc)] at h
    exact ⟨hc, by simpa [rootNext] using h⟩
  · rw [List.drop_eq_nil_of_le (as := points.toList) (i := c.val) (by simp; omega)] at h
    simp [rootNext] at h

variable (monoA : StrictMono A) (monoQ : StrictMono (real points))

include inside apart monoA monoQ in
/-- From open cells that meet, the walk emits only pairs that meet, and with
enough fuel it reaches every point above their lower bounds. -/
theorem merge_spec (fuel : Nat) (a : Fin (intervals.size + 1)) (c : Fin (points.size + 1))
    (meet : ∀ l ∈ lows A a c, ∀ u ∈ highs A a c, l < u) :
    (∀ p ∈ merge intervals.size points.size fuel a c (intervals.toList.drop a.val)
        (points.toList.drop c.val), ∃ x, Cell.Region A p.1 x ∧ Cell.Region (real points) p.2 x) ∧
      (intervals.size - a.val + (points.size - c.val) < fuel → ∀ x, (∀ l ∈ lows A a c, l < x) →
        ∃ p ∈ merge intervals.size points.size fuel a c (intervals.toList.drop a.val)
          (points.toList.drop c.val), Cell.Region A p.1 x ∧ Cell.Region (real points) p.2 x) := by
  induction fuel generalizing a c with
  | zero => exact ⟨by simp [merge], fun h => absurd h (by omega)⟩
  | succ fuel ih =>
    have lt := upper_le_iff A inside apart
    have gt := not_upper_le_iff A inside apart
    obtain ⟨y, hy⟩ := exists_between_lists _ _ meet
    have here := (open_iff A a c y).mpr hy
    rw [merge]
    cases hn : rootNext (intervals.toList.drop a.val) (points.toList.drop c.val) with
    | true =>
      obtain ⟨ha, hac⟩ := rootNext_true hn
      have hac : ∀ hc : c.val < points.size, A ⟨a.val, ha⟩ < real points ⟨c.val, hc⟩ :=
        fun hc => (lt ⟨a.val, ha⟩ ⟨c.val, hc⟩).mp (hac hc)
      have hlow : ∀ l ∈ lows A a c, l < A ⟨a.val, ha⟩ := fun l hl =>
        meet l hl _ ((mem_highs A).mpr (Or.inl ⟨ha, rfl⟩))
      -- The root lies in the open cell `c`.
      have root : Cell.Region (real points) (.open c) (A ⟨a.val, ha⟩) := by
        rw [region_open]
        exact ⟨fun h => hlow _ ((mem_lows A).mpr (Or.inr ⟨h, rfl⟩)), fun h => hac h⟩
      let a' : Fin (intervals.size + 1) := ⟨a.val + 1, by omega⟩
      have meet' : ∀ l ∈ lows A a' c, ∀ u ∈ highs A a' c, l < u := by
        intro l hl u hu
        rcases (mem_lows A).mp hl with ⟨_, rfl⟩ | ⟨h, rfl⟩ <;>
          rcases (mem_highs A).mp hu with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · exact monoA (Fin.mk_lt_mk.mpr (by simp only [a']; omega))
        · exact hac h'
        · exact lt_trans (hlow _ ((mem_lows A).mpr (Or.inr ⟨h, rfl⟩)))
            (monoA (Fin.mk_lt_mk.mpr (by simp only [a']; omega)))
        · exact monoQ (Fin.mk_lt_mk.mpr (by omega))
      have step := ih a' c meet'
      simp only [↓reduceIte, ↓reduceDIte, ha, List.mem_cons]
      rw [List.tail_drop]
      refine ⟨?_, fun hfuel x hx => ?_⟩
      · rintro p (rfl | rfl | hp)
        · exact ⟨y, here⟩
        · exact ⟨_, rfl, root⟩
        · exact step.1 p hp
      · by_cases hbelow : ∀ u ∈ highs A a c, x < u
        · exact ⟨_, Or.inl rfl, (open_iff A a c x).mpr ⟨hx, hbelow⟩⟩
        push Not at hbelow
        obtain ⟨u, hu, hux⟩ := hbelow
        have hle : A ⟨a.val, ha⟩ ≤ x := by
          rcases (mem_highs A).mp hu with ⟨_, rfl⟩ | ⟨h, rfl⟩
          · exact hux
          · exact le_trans (le_of_lt (hac h)) hux
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact ⟨_, Or.inr (Or.inl rfl), heq.symm, heq ▸ root⟩
        · have hx' : ∀ l ∈ lows A a' c, l < x := by
            intro l hl
            rcases (mem_lows A).mp hl with ⟨_, rfl⟩ | ⟨h, rfl⟩
            · exact hlt
            · exact hx _ ((mem_lows A).mpr (Or.inr ⟨h, rfl⟩))
          obtain ⟨p, hp, hpx⟩ := step.2 (by simp only [a']; omega) x hx'
          exact ⟨p, Or.inr (Or.inr hp), hpx⟩
    | false =>
      by_cases hc : c.val < points.size
      · have hca : ∀ ha : a.val < intervals.size, real points ⟨c.val, hc⟩ < A ⟨a.val, ha⟩ := by
          intro ha
          obtain ⟨_, hnot⟩ := rootNext_false hn ha
          exact (gt ⟨a.val, ha⟩ ⟨c.val, hc⟩).mp hnot
        have hlow : ∀ l ∈ lows A a c, l < real points ⟨c.val, hc⟩ := fun l hl =>
          meet l hl _ ((mem_highs A).mpr (Or.inr ⟨hc, rfl⟩))
        have point : Cell.Region A (.open a) (real points ⟨c.val, hc⟩) := by
          rw [region_open]
          exact ⟨fun h => hlow _ ((mem_lows A).mpr (Or.inl ⟨h, rfl⟩)), fun h => hca h⟩
        let c' : Fin (points.size + 1) := ⟨c.val + 1, by omega⟩
        have meet' : ∀ l ∈ lows A a c', ∀ u ∈ highs A a c', l < u := by
          intro l hl u hu
          rcases (mem_lows A).mp hl with ⟨h, rfl⟩ | ⟨_, rfl⟩ <;>
            rcases (mem_highs A).mp hu with ⟨h', rfl⟩ | ⟨h', rfl⟩
          · exact monoA (Fin.mk_lt_mk.mpr (by omega))
          · exact lt_trans (hlow _ ((mem_lows A).mpr (Or.inl ⟨h, rfl⟩)))
              (monoQ (Fin.mk_lt_mk.mpr (by simp only [c']; omega)))
          · exact hca h'
          · exact monoQ (Fin.mk_lt_mk.mpr (by simp only [c']; omega))
        have step := ih a c' meet'
        simp only [↓reduceIte, ↓reduceDIte, hc, Bool.false_eq_true, List.mem_cons]
        rw [List.tail_drop]
        refine ⟨?_, fun hfuel x hx => ?_⟩
        · rintro p (rfl | rfl | hp)
          · exact ⟨y, here⟩
          · exact ⟨_, point, rfl⟩
          · exact step.1 p hp
        · by_cases hbelow : ∀ u ∈ highs A a c, x < u
          · exact ⟨_, Or.inl rfl, (open_iff A a c x).mpr ⟨hx, hbelow⟩⟩
          push Not at hbelow
          obtain ⟨u, hu, hux⟩ := hbelow
          have hle : real points ⟨c.val, hc⟩ ≤ x := by
            rcases (mem_highs A).mp hu with ⟨h, rfl⟩ | ⟨_, rfl⟩
            · exact le_trans (le_of_lt (hca h)) hux
            · exact hux
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact ⟨_, Or.inr (Or.inl rfl), heq ▸ point, heq.symm⟩
          · have hx' : ∀ l ∈ lows A a c', l < x := by
              intro l hl
              rcases (mem_lows A).mp hl with ⟨h, rfl⟩ | ⟨_, rfl⟩
              · exact hx _ ((mem_lows A).mpr (Or.inl ⟨h, rfl⟩))
              · exact hlt
            obtain ⟨p, hp, hpx⟩ := step.2 (by simp only [c']; omega) x hx'
            exact ⟨p, Or.inr (Or.inr hp), hpx⟩
      · -- Both decompositions are exhausted: only the last open pair remains.
        have ha : ¬ a.val < intervals.size := fun ha => hc (rootNext_false hn ha).1
        simp only [↓reduceIte, ↓reduceDIte, hc, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
          or_false]
        refine ⟨fun p hp => hp ▸ ⟨y, here⟩, fun _ x hx => ⟨_, rfl, (open_iff A a c x).mpr
          ⟨hx, fun u hu => ?_⟩⟩⟩
        rcases (mem_highs A).mp hu with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h ha
        · exact absurd h hc

include inside apart monoA monoQ in
/-- The walk emits exactly pairs of cells that meet, and every real point lies
in one of them. -/
theorem cells_spec :
    (∀ p ∈ cells intervals points, ∃ x, Cell.Region A p.1 x ∧ Cell.Region (real points) p.2 x) ∧
      ∀ x, ∃ p ∈ cells intervals points, Cell.Region A p.1 x ∧ Cell.Region (real points) p.2 x := by
  have empty : ∀ x, ∀ l ∈ lows A (⟨0, by omega⟩ : Fin (intervals.size + 1))
      (⟨0, by omega⟩ : Fin (points.size + 1)), l < x := by
    intro x l hl
    simp [lows] at hl
  have spec := merge_spec A inside apart monoA monoQ (intervals.size + points.size + 1)
    ⟨0, by omega⟩ ⟨0, by omega⟩ (fun l hl => by simp [lows] at hl)
  simp only [List.drop_zero] at spec
  exact ⟨spec.1, fun x => spec.2 (by omega) x (empty x)⟩

end Compare

/-! Exact signs of linear atoms. -/

/-- A constant polynomial `MvPoly.C c` takes the value `c` at every valuation. -/
theorem value_C (valuation : Fin n → ℝ) (c : Rat) :
    PolynomialBounds.value valuation (MvPoly.C c : PolynomialBounds.Poly n) = (c : ℝ) := by
  unfold PolynomialBounds.value
  rw [← HexMvPolyTheory.eval₂_toMvPolynomial]
  simp

/-- A checked linear entry evaluates to `slope * (x - points[index])`. -/
theorem Linear.eval (valuation : Fin n → ℝ) (points : Array Rat) (l : Linear n)
    (checked : l.check points = true) :
    ∃ h : l.index < points.size, l.slope ≠ 0 ∧ ∀ x : ℝ,
      l.atom.eval (append valuation x) = (l.slope : ℝ) * (x - real points ⟨l.index, h⟩) := by
  simp only [Linear.check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at checked
  obtain ⟨⟨⟨⟨hsize, h0⟩, h1⟩, hslope⟩, hroot⟩ := checked
  cases hp : points[l.index]? with
  | none => simp [hp] at hroot
  | some p =>
    simp only [hp, beq_iff_eq] at hroot
    obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hp
    refine ⟨hlt, hslope, fun x => ?_⟩
    have laws := PolynomialBounds.closed_native valuation
    rw [← PolynomialBuild.query_eval valuation l.atom x]
    have hpoly : interpret (fun y : ℝ => y) (fun _ => Iff.rfl)
        (Transport.polynomial (PolynomialBounds.value valuation) (PolynomialBuild.query l.atom)) =
        Polynomial.C (l.constant : ℝ) + Polynomial.C (l.slope : ℝ) * Polynomial.X := by
      ext i
      rw [coeff_interpret, Transport.polynomial_coeff _ laws.read_zero]
      rcases i with _ | _ | i
      · simp [h0, value_C]
      · simp [h1, value_C]
      · have hz : (PolynomialBuild.query l.atom).coeff (i + 1 + 1) = 0 :=
          DensePoly.coeff_eq_zero_of_size_le _ (by omega)
        rw [hz]
        have := laws.read_zero
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X]
        simpa using this
    rw [hpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    have hc : (l.constant : ℝ) = -(l.slope : ℝ) * (p : ℝ) := by
      have : l.constant = -l.slope * p := by linarith
      exact_mod_cast this
    simp only [real, hc]
    rw [show points[(⟨l.index, hlt⟩ : Fin points.size)] = p from hget]
    ring

private theorem sign_toInt (s : Sign) (y : ℝ)
    (h : (s = .pos ∧ 0 < y) ∨ (s = .neg ∧ y < 0) ∨ (s = .zero ∧ y = 0)) :
    SignType.sign (((s.toInt : Int) : ℝ)) = SignType.sign y := by
  rcases h with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
  · simp [Sign.toInt, sign_pos hy]
  · simp [Sign.toInt, sign_neg hy]
  · simp [Sign.toInt, hy]

/-- A linear sign is exact on every rational cell. -/
theorem Linear.sign_spec (valuation : Fin n → ℝ) (points : Array Rat) (l : Linear n)
    (checked : l.check points = true) (mono : StrictMono (real points))
    (b : Cell points.size) (x : ℝ) (hx : Cell.Region (real points) b x) :
    SignType.sign ((((l.sign b).toInt : Int) : ℝ)) =
      SignType.sign (l.atom.eval (append valuation x)) := by
  obtain ⟨hidx, hslope, heval⟩ := Linear.eval valuation points l checked
  rw [heval]
  let j : Fin points.size := ⟨l.index, hidx⟩
  have hsq : (0 < l.slope) ↔ (0 : ℝ) < l.slope := by exact_mod_cast Iff.rfl
  -- The sign of `slope * d` from the side of `d`.
  have key : ∀ (side : Bool) (d : ℝ), (side = true → 0 < d) → (side = false → d < 0) →
      SignType.sign ((((if (side == Decidable.decide (0 < l.slope)) = true then Sign.pos
        else Sign.neg).toInt : Int) : ℝ)) = SignType.sign ((l.slope : ℝ) * d) := by
    intro side d hpos hneg
    rcases lt_or_gt_of_ne hslope with h | h
    · have hr : (l.slope : ℝ) < 0 := by exact_mod_cast h
      have hn : ¬ (0 < l.slope) := not_lt.mpr h.le
      cases side
      · simp [hn, Sign.toInt, sign_pos (mul_pos_of_neg_of_neg hr (hneg rfl))]
      · simp [hn, Sign.toInt, sign_neg (mul_neg_of_neg_of_pos hr (hpos rfl))]
    · have hr : (0 : ℝ) < l.slope := by exact_mod_cast h
      cases side
      · simp [h, Sign.toInt, sign_neg (mul_neg_of_pos_of_neg hr (hneg rfl))]
      · simp [h, Sign.toInt, sign_pos (mul_pos hr (hpos rfl))]
  cases b with
  | root i =>
    simp only [Cell.Region] at hx
    subst hx
    by_cases heq : i.val = l.index
    · have hij : i = ⟨l.index, hidx⟩ := Fin.ext heq
      simp [Linear.sign, hij, Sign.toInt]
    · simp only [Linear.sign, heq, ite_false]
      apply key
      · intro hlt
        exact sub_pos.mpr (mono (Fin.mk_lt_mk.mpr (of_decide_eq_true hlt)))
      · intro hge
        have hgt : i.val < l.index := by
          have := of_decide_eq_false hge
          omega
        exact sub_neg.mpr (mono (show i < j from Fin.mk_lt_mk.mpr hgt))
  | «open» c =>
    obtain ⟨hlow, hhigh⟩ := (region_open _ _ _).mp hx
    simp only [Linear.sign]
    apply key
    · intro hlt
      have hlt := of_decide_eq_true hlt
      have hle : real points j ≤ real points ⟨c.val - 1, by omega⟩ :=
        mono.monotone (Fin.mk_le_mk.mpr (by omega))
      exact sub_pos.mpr (lt_of_le_of_lt hle (hlow (by omega)))
    · intro hge
      have hge := of_decide_eq_false hge
      have hcr : c.val < points.size := by omega
      have hle : real points ⟨c.val, hcr⟩ ≤ real points j :=
        mono.monotone (Fin.mk_le_mk.mpr (by omega))
      exact sub_neg.mpr (lt_of_lt_of_le (hhigh hcr) hle)

/-! The pair fold. -/

/-- Every checked pair evaluates the formula exactly at each of its points. -/
theorem pair_eval (bounds : Fin n → Bounds) (valuation : Fin n → ℝ)
    (contained : ∀ i, Contains (bounds i) (valuation i))
    (formula : QF (n + 1)) (cert : Certificate n)
    (checked : check bounds formula cert = true) :
    ∃ A : Fin cert.base.isolation.isolations.intervals.size → ℝ,
      (∀ p ∈ cells cert.base.isolation.isolations.intervals cert.points,
        ∃ x, Cell.Region A p.1 x ∧ Cell.Region (real cert.points) p.2 x) ∧
      (∀ x, ∃ p ∈ cells cert.base.isolation.isolations.intervals cert.points,
        Cell.Region A p.1 x ∧ Cell.Region (real cert.points) p.2 x) ∧
      ∀ a b x, Cell.Region A a x → Cell.Region (real cert.points) b x →
        ∀ p ∈ formula.polys, ∃ sign, signOf cert (a, b) p = some sign ∧
          SignType.sign (((sign.toInt : Int) : ℝ)) = SignType.sign (p.eval (append valuation x)) := by
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨base, linear⟩, sorted⟩, apart⟩ := checked
  have parts := Bool.and_eq_true_iff.mp base
  let lookup := PolynomialSigns.lookup cert.base.entries cert.base.index
  have sound := PolynomialSigns.lookup_spec bounds valuation contained cert.base.entries parts.1
    cert.base.index
  obtain ⟨A, monoA, inside, symbolicSigns⟩ := QueryCells.cells_bounded lookup
    (PolynomialBounds.value valuation) (PolynomialBounds.closed_native valuation) sound
    PolynomialBuild.point (PolynomialBuild.point_spec valuation) () PolynomialBuild.query
    (symbolic cert.linear formula) cert.base.radical cert.base.isolation cert.base.rows
    (fun x => append valuation x) (PolynomialBuild.query_eval valuation) parts.2
  have sorted := pairwise_of_ascending sorted
  have monoQ : StrictMono (real cert.points) := by
    intro i j hij
    have hpair := List.pairwise_iff_getElem.mp sorted i.val j.val (by simp) (by simp) hij
    simp only [Array.getElem_toList] at hpair
    simp only [real]
    exact_mod_cast hpair
  obtain ⟨meet, cover⟩ := cells_spec A inside (separated_spec sorted apart) monoA monoQ
  refine ⟨A, meet, cover, ?_⟩
  intro a b x ha hb p hp
  cases hfind : find cert.linear p with
  | some l =>
    have hmem : l ∈ cert.linear.toList := List.mem_of_find?_eq_some hfind
    have hatom : l.atom = p := by
      simpa using (List.find?_some hfind)
    refine ⟨l.sign b, by simp [signOf, hfind], ?_⟩
    have hl : l.check cert.points = true := by
      exact List.all_eq_true.mp linear l hmem
    rw [← hatom]
    exact Linear.sign_spec valuation cert.points l hl monoQ b x hb
  | none =>
    have hsym : p ∈ (symbolic cert.linear formula).polys := by
      rw [symbolic, polys_ofPolys, List.mem_filter]
      exact ⟨hp, by simp [hfind]⟩
    obtain ⟨observed, hobs, hsign⟩ := symbolicSigns a x ha p hsym
    exact ⟨observed, by simpa [signOf, hfind] using hobs, hsign⟩

/-- Both accepted verdicts have their exact source-formula meaning. -/
theorem check_spec (bounds : Fin n → Bounds) (valuation : Fin n → ℝ)
    (contained : ∀ i, Contains (bounds i) (valuation i))
    (formula : QF (n + 1)) (quantifier : Quantifier) (cert : Certificate n) (verdict : Bool)
    (checked : check bounds formula cert = true) (folded : run formula quantifier cert = some verdict) :
    verdict = true ↔ (Prenex.quant quantifier (.matrix formula)).toProp valuation := by
  obtain ⟨A, meet, cover, signs⟩ := pair_eval bounds valuation contained formula cert checked
  have total : ∀ pair ∈ cells cert.base.isolation.isolations.intervals cert.points,
      ∃ value, formula.evalSigns (signOf cert pair) = some value := by
    rintro ⟨a, b⟩ hpair
    obtain ⟨x, ha, hb⟩ := meet _ hpair
    obtain ⟨value, hvalue, -⟩ := QF.evalSigns_spec (signs a b x ha hb)
    exact ⟨value, hvalue⟩
  have exact : ∀ a b x, Cell.Region A a x → Cell.Region (real cert.points) b x →
      (formula.evalSigns (signOf cert (a, b)) = some true ↔ formula.toProp (append valuation x)) :=
    fun a b x ha hb => QF.evalSigns_eq_true_iff (signs a b x ha hb)
  cases quantifier with
  | forallReal =>
    obtain ⟨value, hvalue, hmeaning⟩ := OptionFold.all_spec total
    change OptionFold.all _ _ = some verdict at folded
    rw [folded] at hvalue
    cases hvalue
    rw [hmeaning]
    simp only [Prenex.toProp]
    constructor
    · intro hall x
      obtain ⟨⟨a, b⟩, hpair, ha, hb⟩ := cover x
      exact (exact a b x ha hb).mp (hall (a, b) hpair)
    · rintro hall ⟨a, b⟩ hpair
      obtain ⟨x, ha, hb⟩ := meet _ hpair
      exact (exact a b x ha hb).mpr (hall x)
  | existsReal =>
    obtain ⟨value, hvalue, hmeaning⟩ := OptionFold.any_spec total
    change OptionFold.any _ _ = some verdict at folded
    rw [folded] at hvalue
    cases hvalue
    rw [hmeaning]
    simp only [Prenex.toProp]
    constructor
    · rintro ⟨⟨a, b⟩, hpair, htrue⟩
      obtain ⟨x, ha, hb⟩ := meet _ hpair
      exact ⟨x, (exact a b x ha hb).mp htrue⟩
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, b⟩, hpair, ha, hb⟩ := cover x
      exact ⟨(a, b), hpair, (exact a b x ha hb).mpr hx⟩

/-- Ordinary real truth follows from the frozen finite checks. -/
theorem check_sound (bounds : Fin n → Bounds) (valuation : Fin n → ℝ)
    (contained : ∀ i, Contains (bounds i) (valuation i))
    (formula : QF (n + 1)) (quantifier : Quantifier) (cert : Certificate n)
    (checked : check bounds formula cert = true) (folded : run formula quantifier cert = some true) :
    (Prenex.quant quantifier (.matrix formula)).toProp valuation :=
  (check_spec bounds valuation contained formula quantifier cert true checked folded).mp rfl

/-- A replayed false verdict refutes the source formula. -/
theorem check_refutes (bounds : Fin n → Bounds) (valuation : Fin n → ℝ)
    (contained : ∀ i, Contains (bounds i) (valuation i))
    (formula : QF (n + 1)) (quantifier : Quantifier) (cert : Certificate n)
    (checked : check bounds formula cert = true) (folded : run formula quantifier cert = some false) :
    ¬ (Prenex.quant quantifier (.matrix formula)).toProp valuation := fun holds =>
  Bool.false_ne_true
    ((check_spec bounds valuation contained formula quantifier cert false checked folded).mpr holds)

end Hex.RCF.RealCoefficients.LinearAtoms
