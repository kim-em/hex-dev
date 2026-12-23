/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.RootIndex
public import HexCoverings.Refute

/-!
# Root counts and root-index bounds

A checked root count of a refutation certificate reports, for a polynomial `q` and a value `b`,
whether `q` is zero, its number of distinct real roots, the number below `b`, and whether `b`
is a root (`HexCoveringsTheory.CountOK`). The cell checks of `Hex.Coverings.Cert` compare a
root index `a` with these numbers; this file reads each comparison as a statement about the root
of index `a` (`IsIndexedRoot`):

* `aboveLo`: the root of index `a` exists and lies below `b`;
* `atLeastLo`: it exists and lies at or below `b`;
* `belowHi`: it exists and lies above `b`;
* `atMostHi`: it exists and lies at or above `b`;
* `isRootOf`: `b` is the root of index `a`.
-/

@[expose] public section

open Polynomial

namespace HexCoveringsTheory

open Hex.Coverings

/-- `c` correctly reports the real roots of `q` relative to `b`: `c.zero` holds exactly when
`q = 0`, and if `q ≠ 0` then `c.total` is the number of distinct real roots of `q`, `c.below` is
the number of them strictly below `b`, and `c.isRoot` holds exactly when `q(b) = 0`. For `q = 0`
the other fields are unconstrained. -/
def CountOK (c : Count) (q : ℝ[X]) (b : ℝ) : Prop :=
  (c.zero = true ↔ q = 0) ∧
    (q ≠ 0 → c.total = q.roots.toFinset.card ∧
      c.below = (q.roots.toFinset.filter (· < b)).card ∧ (c.isRoot = true ↔ q.IsRoot b))

section Finset

variable {R : Finset ℝ}

/-- The `a`-th smallest element of a finite set `R` of reals, counting from `0`, has exactly `a`
elements of `R` below it. -/
private theorem card_filter_lt_orderEmbOfFin {k : ℕ} (h : R.card = k) (a : Fin k) :
    (R.filter (· < R.orderEmbOfFin h a)).card = a := by
  have e : R.filter (· < R.orderEmbOfFin h a) =
      (Finset.univ.filter (· < a)).map (R.orderEmbOfFin h).toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hs, hlt⟩
      have : s ∈ Set.range (R.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hs
      obtain ⟨c, rfl⟩ := this
      exact ⟨c, (R.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (R.orderEmbOfFin h).lt_iff_lt.2 hc⟩
  rw [e, Finset.card_map, Finset.filter_gt_eq_Iio, Fin.card_Iio]

private theorem exists_mem_card_filter_lt {a : ℕ} (ha : a < R.card) :
    ∃ s ∈ R, (R.filter (· < s)).card = a :=
  ⟨_, Finset.orderEmbOfFin_mem R rfl ⟨a, ha⟩, card_filter_lt_orderEmbOfFin rfl ⟨a, ha⟩⟩

/-- If `s ∈ R` has `a` elements of `R` below it, then `s < b` exactly when more than `a` elements of
`R` lie below `b`. -/
private theorem lt_iff_lt_card_filter_lt {s b : ℝ} {a : ℕ} (hs : s ∈ R)
    (hcard : (R.filter (· < s)).card = a) : s < b ↔ a < (R.filter (· < b)).card := by
  constructor
  · intro hsb
    rw [← hcard, Nat.lt_iff_add_one_le,
      ← Finset.card_insert_of_notMem (s := R.filter (· < s)) (a := s) (by simp)]
    exact Finset.card_le_card fun u hu ↦ by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact Finset.mem_filter.2 ⟨hs, hsb⟩
      · obtain ⟨hu, hlt⟩ := Finset.mem_filter.1 hu
        exact Finset.mem_filter.2 ⟨hu, hlt.trans hsb⟩
  · intro hlt
    by_contra hbs
    refine (hcard ▸ hlt).not_ge (Finset.card_le_card fun u hu ↦ ?_)
    obtain ⟨hu, hub⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨hu, hub.trans_le (not_lt.1 hbs)⟩

/-- The elements of `R` at or below `b` are those strictly below `b`, together with `b` itself when
`b ∈ R`. -/
theorem card_filter_le (b : ℝ) :
    (R.filter (· ≤ b)).card = (R.filter (· < b)).card + if b ∈ R then 1 else 0 := by
  split
  · rename_i hb
    rw [← Finset.card_insert_of_notMem (s := R.filter (· < b)) (a := b) (by simp)]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hu, hle⟩
      rcases hle.lt_or_eq with h | rfl
      · exact Or.inr ⟨hu, h⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hu, h⟩)
      · exact ⟨hb, le_rfl⟩
      · exact ⟨hu, h.le⟩
  · rename_i hb
    rw [add_zero]
    congr 1
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, hle.lt_of_ne fun h ↦ hb (h ▸ hu)⟩, fun ⟨hu, h⟩ ↦ ⟨hu, h.le⟩⟩

/-- If `s ∈ R` has `a` elements of `R` below it, then `s ≤ b` exactly when more than `a` elements of
`R` lie at or below `b`. -/
private theorem le_iff_lt_card_filter_le {s b : ℝ} {a : ℕ} (hs : s ∈ R)
    (hcard : (R.filter (· < s)).card = a) : s ≤ b ↔ a < (R.filter (· ≤ b)).card := by
  constructor
  · intro hsb
    rw [← hcard, Nat.lt_iff_add_one_le,
      ← Finset.card_insert_of_notMem (s := R.filter (· < s)) (a := s) (by simp)]
    exact Finset.card_le_card fun u hu ↦ by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact Finset.mem_filter.2 ⟨hs, hsb⟩
      · obtain ⟨hu, hlt⟩ := Finset.mem_filter.1 hu
        exact Finset.mem_filter.2 ⟨hu, hlt.le.trans hsb⟩
  · intro hlt
    by_contra hbs
    refine (hcard ▸ hlt).not_ge (Finset.card_le_card fun u hu ↦ ?_)
    obtain ⟨hu, hub⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨hu, hub.trans_lt (not_le.1 hbs)⟩

end Finset

section Count

variable {c : Count} {q : ℝ[X]} {b : ℝ}

/-- A correct count that does not report `q` as zero certifies `q ≠ 0`. -/
theorem CountOK.ne_zero (hc : CountOK c q b) (h : c.zero = false) : q ≠ 0 := fun hq ↦ by
  simp [hc.1.2 hq] at h

/-- For a correct count of a nonzero `q`, the number of distinct roots of `q` at or below `b` is the
reported number below `b`, plus one when `b` is reported as a root. -/
theorem CountOK.card_le (hc : CountOK c q b) (h : c.zero = false) :
    (q.roots.toFinset.filter (· ≤ b)).card = c.below + if c.isRoot then 1 else 0 := by
  obtain ⟨-, hbelow, hroot⟩ := hc.2 (hc.ne_zero h)
  rw [card_filter_le, hbelow]
  congr 1
  have : b ∈ q.roots.toFinset ↔ c.isRoot = true := by
    rw [hroot, Multiset.mem_toFinset, mem_roots (hc.ne_zero h)]
  by_cases hb : c.isRoot = true <;> simp_all

/-- The `isRootOf` check: if a correct count reports `q` nonzero, `b` a root, and exactly `a`
distinct real roots of `q` below `b`, then `b` is the root of `q` of zero-based index `a` among its
distinct real roots. -/
theorem isIndexedRoot_of_count {a : ℕ} (hc : CountOK c q b)
    (h : (!c.zero && c.isRoot && c.below == a) = true) : IsIndexedRoot q a b := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨hz, hr⟩, rfl⟩ := h
  obtain ⟨-, hbelow, hroot⟩ := hc.2 (hc.ne_zero hz)
  exact ⟨hc.ne_zero hz, hroot.1 hr, hbelow.symm⟩

/-- A nonzero real polynomial with more than `a` distinct real roots has a root of index `a`, its
`a`-th smallest distinct root counting from `0`. -/
theorem exists_isIndexedRoot {a : ℕ} (hq : q ≠ 0) (ha : a < q.roots.toFinset.card) :
    ∃ s ∈ q.roots.toFinset, IsIndexedRoot q a s := by
  obtain ⟨s, hs, hcard⟩ := exists_mem_card_filter_lt ha
  exact ⟨s, hs, hq, (mem_roots hq).1 (Multiset.mem_toFinset.1 hs), hcard⟩

/-- The `aboveLo` check: if a correct count reports `q` nonzero with more than `a` distinct real
roots strictly below `b`, the root of `q` of zero-based index `a` exists and lies strictly below
`b`. -/
theorem aboveLo_count {a : ℕ} (hc : CountOK c q b) (h : (!c.zero && decide (a < c.below)) = true) :
    ∃ s, IsIndexedRoot q a s ∧ s < b := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have hq := hc.ne_zero h.1
  obtain ⟨-, hbelow, -⟩ := hc.2 hq
  obtain ⟨s, hs, hidx⟩ := exists_isIndexedRoot hq
    ((hbelow ▸ h.2).trans_le (Finset.card_le_card (Finset.filter_subset _ _)))
  exact ⟨s, hidx, (lt_iff_lt_card_filter_lt hs hidx.2.2).2 (hbelow ▸ h.2)⟩

/-- The `atLeastLo` check: if a correct count reports `q` nonzero with more than `a` distinct real
roots at or below `b`, the root of `q` of zero-based index `a` exists and lies at or below `b`. -/
theorem atLeastLo_count {a : ℕ} (hc : CountOK c q b)
    (h : (!c.zero && decide (a < c.below + if c.isRoot then 1 else 0)) = true) :
    ∃ s, IsIndexedRoot q a s ∧ s ≤ b := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have hq := hc.ne_zero h.1
  rw [← hc.card_le h.1] at h
  obtain ⟨s, hs, hidx⟩ := exists_isIndexedRoot hq
    (h.2.trans_le (Finset.card_le_card (Finset.filter_subset _ _)))
  exact ⟨s, hidx, (le_iff_lt_card_filter_le hs hidx.2.2).2 h.2⟩

/-- The `belowHi` check: if a correct count reports `q` nonzero with more than `a` distinct real
roots in total but at most `a` at or below `b`, the root of `q` of zero-based index `a` exists and
lies strictly above `b`. -/
theorem belowHi_count {a : ℕ} (hc : CountOK c q b)
    (h : (!c.zero && decide (a < c.total) &&
      decide (c.below + (if c.isRoot then 1 else 0) ≤ a)) = true) :
    ∃ s, IsIndexedRoot q a s ∧ b < s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hz, htot⟩, hle⟩ := h
  have hq := hc.ne_zero hz
  obtain ⟨htotal, -, -⟩ := hc.2 hq
  obtain ⟨s, hs, hidx⟩ := exists_isIndexedRoot hq (htotal ▸ htot)
  refine ⟨s, hidx, not_le.1 fun hsb ↦ ?_⟩
  have := (le_iff_lt_card_filter_le hs hidx.2.2).1 hsb
  rw [hc.card_le hz] at this
  omega

/-- The `atMostHi` check: if a correct count reports `q` nonzero with more than `a` distinct real
roots in total but at most `a` strictly below `b`, the root of `q` of zero-based index `a` exists
and lies at or above `b`. -/
theorem atMostHi_count {a : ℕ} (hc : CountOK c q b)
    (h : (!c.zero && decide (a < c.total) && decide (c.below ≤ a)) = true) :
    ∃ s, IsIndexedRoot q a s ∧ b ≤ s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hz, htot⟩, hle⟩ := h
  have hq := hc.ne_zero hz
  obtain ⟨htotal, hbelow, -⟩ := hc.2 hq
  obtain ⟨s, hs, hidx⟩ := exists_isIndexedRoot hq (htotal ▸ htot)
  refine ⟨s, hidx, not_lt.1 fun hsb ↦ ?_⟩
  have := (lt_iff_lt_card_filter_lt hs hidx.2.2).1 hsb
  omega

end Count

end HexCoveringsTheory
