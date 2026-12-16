/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.LinearAtoms
public import HexRealCoefficients.PolynomialSoundness
public section

namespace Hex.RCF.RealCoefficients.LinearAtoms
open Hex Hex.RealFormula Hex.OrderedFn.Oracle Hex.RealClosure HexPolyTheory.Interpret

attribute [local instance 2500] MvPoly.instZero MvPoly.instOneOfLawfulBEq
  MvPoly.instAddOfLawfulBEq
  MvPoly.instMulOfAddOfLawfulBEq MvPoly.instNegOfLawfulBEq MvPoly.instSubOfAddOfNegOfLawfulBEq
  MvPoly.instNatCast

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

/-! Comparisons between root intervals and rational points. -/

section Compare

variable {intervals : Array DyadicInterval} {points : Array Rat}
variable (A : Fin intervals.size → ℝ)
variable (inside : ∀ i, HexRealRootsTheory.Dyadic.toReal intervals[i].lower < A i ∧
  A i < HexRealRootsTheory.Dyadic.toReal intervals[i].upper)
variable (apart : separated intervals points = true)

/-- The real rational points. -/
@[expose] noncomputable def real (points : Array Rat) (j : Fin points.size) : ℝ :=
  ((points[j] : ℚ) : ℝ)

include inside apart in
theorem below_iff (i : Fin intervals.size) (j : Fin points.size) :
    below intervals points i.val j.val = true ↔ A i < real points j := by
  have hI : intervals[i.val]? = some intervals[i] := by simp
  have hq : points[j.val]? = some points[j] := by simp
  simp only [below, hI, hq, decide_eq_true_eq]
  have side : intervals[i].upper.toRat ≤ points[j] ∨ points[j] ≤ intervals[i].lower.toRat := by
    have all : ∀ (a : ℕ) (_ : a < intervals.size) (b : ℕ) (_ : b < points.size),
        intervals[a].upper.toRat ≤ points[b] ∨ points[b] ≤ intervals[a].lower.toRat := by
      simpa [separated] using apart
    exact all i.val i.isLt j.val j.isLt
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
theorem below_false (i : Fin intervals.size) (j : Fin points.size) :
    below intervals points i.val j.val = false ↔ real points j < A i := by
  have side : intervals[i].upper.toRat ≤ points[j] ∨ points[j] ≤ intervals[i].lower.toRat := by
    have all : ∀ (a : ℕ) (_ : a < intervals.size) (b : ℕ) (_ : b < points.size),
        intervals[a].upper.toRat ≤ points[b] ∨ points[b] ≤ intervals[a].lower.toRat := by
      simpa [separated] using apart
    exact all i.val i.isLt j.val j.isLt
  have hl := (inside i).1
  have hu := (inside i).2
  simp only [HexRealRootsTheory.toReal_eq_cast_toRat] at hl hu
  rw [← Bool.not_eq_true, below_iff A inside apart]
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

variable (monoA : StrictMono A) (monoQ : StrictMono (real points))

include inside apart monoA monoQ in
/-- `meets` decides exactly whether two cells intersect. -/
theorem meets_iff (a : Cell intervals.size) (b : Cell points.size) :
    meets intervals points a b = true ↔
      ∃ x, Cell.Region A a x ∧ Cell.Region (real points) b x := by
  have lt := below_iff A inside apart
  have gt := below_false A inside apart
  cases a with
  | root i =>
    cases b with
    | root j =>
      simp only [meets, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro x hx hy
      simp only [Cell.Region] at hx hy
      cases hb : below intervals points i.val j.val
      · have := (gt i j).mp hb
        rw [← hx, ← hy] at this
        exact lt_irrefl _ this
      · have := (lt i j).mp hb
        rw [← hx, ← hy] at this
        exact lt_irrefl _ this
    | «open» c =>
      simp only [meets, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨hlow, hhigh⟩
        refine ⟨A i, rfl, (region_open _ _ _).mpr ⟨fun h => ?_, fun h => ?_⟩⟩
        · rcases hlow with h0 | hb
          · omega
          · exact (gt i ⟨c.val - 1, by omega⟩).mp hb
        · rcases hhigh with h0 | hb
          · omega
          · exact (lt i ⟨c.val, h⟩).mp hb
      · rintro ⟨x, hx, hy⟩
        simp only [Cell.Region] at hx
        subst hx
        obtain ⟨hlow, hhigh⟩ := (region_open _ _ _).mp hy
        refine ⟨?_, ?_⟩
        · by_cases h : c.val = 0
          · exact Or.inl h
          · exact Or.inr ((gt i ⟨c.val - 1, by omega⟩).mpr (hlow (by omega)))
        · by_cases h : c.val = points.size
          · exact Or.inl h
          · exact Or.inr ((lt i ⟨c.val, by omega⟩).mpr (hhigh (by omega)))
  | «open» a =>
    cases b with
    | root j =>
      simp only [meets, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨hlow, hhigh⟩
        refine ⟨real points j, (region_open _ _ _).mpr ⟨fun h => ?_, fun h => ?_⟩, rfl⟩
        · rcases hlow with h0 | hb
          · omega
          · exact (lt ⟨a.val - 1, by omega⟩ j).mp hb
        · rcases hhigh with h0 | hb
          · omega
          · exact (gt ⟨a.val, h⟩ j).mp hb
      · rintro ⟨x, hx, hy⟩
        simp only [Cell.Region] at hy
        subst hy
        obtain ⟨hlow, hhigh⟩ := (region_open _ _ _).mp hx
        refine ⟨?_, ?_⟩
        · by_cases h : a.val = 0
          · exact Or.inl h
          · exact Or.inr ((lt ⟨a.val - 1, by omega⟩ j).mpr (hlow (by omega)))
        · by_cases h : a.val = intervals.size
          · exact Or.inl h
          · exact Or.inr ((gt ⟨a.val, by omega⟩ j).mpr (hhigh (by omega)))
    | «open» c =>
      simp only [meets, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨hcross, hcross'⟩
        let lows : List ℝ :=
          (if h : 0 < a.val then [A ⟨a.val - 1, by omega⟩] else []) ++
            (if h : 0 < c.val then [real points ⟨c.val - 1, by omega⟩] else [])
        let highs : List ℝ :=
          (if h : a.val < intervals.size then [A ⟨a.val, h⟩] else []) ++
            (if h : c.val < points.size then [real points ⟨c.val, h⟩] else [])
        have hbetween : ∀ l ∈ lows, ∀ u ∈ highs, l < u := by
          intro l hl u hu
          simp only [lows, highs, List.mem_append] at hl hu
          rcases hl with hl | hl <;> rcases hu with hu | hu
          · split at hl <;> split at hu <;> simp only [List.mem_singleton, List.not_mem_nil] at hl hu
            subst hl hu
            exact monoA (show (⟨a.val - 1, _⟩ : Fin _) < ⟨a.val, _⟩ from Fin.mk_lt_mk.mpr (by omega))
          · split at hl <;> split at hu <;> simp only [List.mem_singleton, List.not_mem_nil] at hl hu
            subst hl hu
            rcases hcross with (h0 | h0) | hb
            · omega
            · omega
            · exact (lt ⟨a.val - 1, by omega⟩ ⟨c.val, by omega⟩).mp hb
          · split at hl <;> split at hu <;> simp only [List.mem_singleton, List.not_mem_nil] at hl hu
            subst hl hu
            rcases hcross' with (h0 | h0) | hb
            · omega
            · omega
            · exact (gt ⟨a.val, by omega⟩ ⟨c.val - 1, by omega⟩).mp hb
          · split at hl <;> split at hu <;> simp only [List.mem_singleton, List.not_mem_nil] at hl hu
            subst hl hu
            exact monoQ (show (⟨c.val - 1, _⟩ : Fin _) < ⟨c.val, _⟩ from Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨x, hlow, hhigh⟩ := exists_between_lists lows highs hbetween
        refine ⟨x, (region_open _ _ _).mpr ⟨fun h => ?_, fun h => ?_⟩,
          (region_open _ _ _).mpr ⟨fun h => ?_, fun h => ?_⟩⟩
        · exact hlow _ (by simp [lows, h])
        · exact hhigh _ (by simp [highs, h])
        · exact hlow _ (by simp [lows, h])
        · exact hhigh _ (by simp [highs, h])
      · rintro ⟨x, hx, hy⟩
        obtain ⟨hal, hau⟩ := (region_open _ _ _).mp hx
        obtain ⟨hcl, hcu⟩ := (region_open _ _ _).mp hy
        refine ⟨?_, ?_⟩
        · by_cases h0 : a.val = 0
          · exact Or.inl (Or.inl h0)
          by_cases h1 : c.val = points.size
          · exact Or.inl (Or.inr h1)
          exact Or.inr (((lt ⟨a.val - 1, by omega⟩ ⟨c.val, by omega⟩).mpr
            (lt_trans (hal (by omega)) (hcu (by omega)))))
        · by_cases h0 : c.val = 0
          · exact Or.inl (Or.inl h0)
          by_cases h1 : a.val = intervals.size
          · exact Or.inl (Or.inr h1)
          exact Or.inr (((gt ⟨a.val, by omega⟩ ⟨c.val - 1, by omega⟩).mpr
            (lt_trans (hcl (by omega)) (hau (by omega)))))

end Compare

/-! Exact signs of linear atoms. -/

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

theorem mem_pairs (a : Cell k) (b : Cell r) : (a, b) ∈ pairs k r := by
  simp only [pairs, List.mem_toArray, List.mem_flatMap, List.mem_map, Array.mem_toList_iff]
  exact ⟨a, Cell.mem_all a, b, Cell.mem_all b, rfl⟩

/-- Every checked pair evaluates the formula exactly at each of its points. -/
theorem pair_eval (bounds : Fin n → Bounds) (valuation : Fin n → ℝ)
    (contained : ∀ i, Contains (bounds i) (valuation i))
    (formula : QF (n + 1)) (cert : Certificate n)
    (checked : check bounds formula cert = true) :
    ∃ A : Fin cert.base.isolation.isolations.intervals.size → ℝ,
      (∀ a b, meets cert.base.isolation.isolations.intervals cert.points a b = true ↔
        ∃ x, Cell.Region A a x ∧ Cell.Region (real cert.points) b x) ∧
      (∀ x, ∃ a b, Cell.Region A a x ∧ Cell.Region (real cert.points) b x) ∧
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
  have monoQ : StrictMono (real cert.points) := by
    intro i j hij
    have hpair := List.pairwise_iff_getElem.mp (of_decide_eq_true sorted) i.val j.val
      (by simp) (by simp) hij
    simp only [Array.getElem_toList] at hpair
    simp only [real]
    exact_mod_cast hpair
  refine ⟨A, meets_iff A inside apart monoA monoQ, fun x => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Cell.Region.exists_mem A x
    obtain ⟨b, hb⟩ := Cell.Region.exists_mem (real cert.points) x
    exact ⟨a, b, ha, hb⟩
  · intro a b x ha hb p hp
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
  let intervals := cert.base.isolation.isolations.intervals
  have total : ∀ pair ∈ pairs intervals.size cert.points.size,
      meets intervals cert.points pair.1 pair.2 = true →
        ∃ value, formula.evalSigns (signOf cert pair) = some value := by
    rintro ⟨a, b⟩ - hmeet
    obtain ⟨x, ha, hb⟩ := (meet a b).mp hmeet
    obtain ⟨value, hvalue, -⟩ := QF.evalSigns_spec (signs a b x ha hb)
    exact ⟨value, hvalue⟩
  have exact : ∀ a b x, Cell.Region A a x → Cell.Region (real cert.points) b x →
      (formula.evalSigns (signOf cert (a, b)) = some true ↔ formula.toProp (append valuation x)) :=
    fun a b x ha hb => QF.evalSigns_eq_true_iff (signs a b x ha hb)
  cases quantifier with
  | forallReal =>
    obtain ⟨value, hvalue, hmeaning⟩ := OptionFold.allWhereArray_spec total
    change OptionFold.allWhereArray _ _ _ = some verdict at folded
    rw [folded] at hvalue
    cases hvalue
    rw [hmeaning]
    simp only [Prenex.toProp]
    constructor
    · intro hall x
      obtain ⟨a, b, ha, hb⟩ := cover x
      exact (exact a b x ha hb).mp
        (hall (a, b) (mem_pairs a b) ((meet a b).mpr ⟨x, ha, hb⟩))
    · rintro hall ⟨a, b⟩ - hmeet
      obtain ⟨x, ha, hb⟩ := (meet a b).mp hmeet
      exact (exact a b x ha hb).mpr (hall x)
  | existsReal =>
    obtain ⟨value, hvalue, hmeaning⟩ := OptionFold.anyWhereArray_spec total
    change OptionFold.anyWhereArray _ _ _ = some verdict at folded
    rw [folded] at hvalue
    cases hvalue
    rw [hmeaning]
    simp only [Prenex.toProp]
    constructor
    · rintro ⟨⟨a, b⟩, -, hmeet, htrue⟩
      obtain ⟨x, ha, hb⟩ := (meet a b).mp hmeet
      exact ⟨x, (exact a b x ha hb).mp htrue⟩
    · rintro ⟨x, hx⟩
      obtain ⟨a, b, ha, hb⟩ := cover x
      exact ⟨(a, b), mem_pairs a b, (meet a b).mpr ⟨x, ha, hb⟩, (exact a b x ha hb).mpr hx⟩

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
