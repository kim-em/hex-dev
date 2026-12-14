/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.StepRow

@[expose] public section

/-! The band transitions of the row loop of `stepCore`: forming a band of rows
from row `r`, skipping the duplicates among them, and installing the nonzero
remainders of the band as pivots. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

namespace Call
variable (C : Call)

/-- A band of rows from row `r`, formed before row `l`: rows strictly
increasing, canonical and nonempty; every other row from `r` to `l` is a
skipped duplicate. -/
structure Form (r : Nat) (ks0 ks : ByteArray) (band : Array Nat) (l : Nat) : Prop where
  pos : 0 < band.size
  first : band[0]! = r
  sorted : ∀ a b, a < b → b < band.size → band[a]! < band[b]!
  range : ∀ b < band.size, r ≤ band[b]! ∧ band[b]! < l
  lt : r < l
  le : l ≤ C.rows.size
  canon : ∀ b < band.size, Canon C.p C.w C.columns C.rows[band[b]!]! C.values[band[b]!]!
  npos : ∀ b < band.size, 0 < C.rows[band[b]!]!.size / 4
  mode : ∀ b < band.size, C.modes[band[b]!]! ≠ Signature.duplicateMode
  dup : ∀ j, r ≤ j → j < l → j ∉ band →
    C.modes[j]! = Signature.duplicateMode ∧ ks[j - C.start]! = Signature.skippedKind
  other : ∀ j : Nat, (C.start + j < r ∨ l ≤ C.start + j ∨ C.start + j ∈ band) → ks[j]! = ks0[j]!
  size : ks.size = ks0.size

/-- The band call on the current table. -/
abbrev bandOf (ps pvs : Array ByteArray) (sl : ByteArray) (band : Array Nat) : Band :=
  ⟨C.p, C.columns, ps, pvs, sl, C.w, band.map fun b => (C.rows[b]!, C.values[b]!)⟩

variable {C}

theorem mem_singleton {j r : Nat} : j ∈ (#[r] : Array Nat) ↔ j = r := by simp

theorem form_start {r : Nat} {ks : ByteArray} (hr : r < C.rows.size)
    (hcan : Canon C.p C.w C.columns C.rows[r]! C.values[r]!) (hn : 0 < C.rows[r]!.size / 4)
    (hm : C.modes[r]! ≠ Signature.duplicateMode) :
    C.Form r ks ks #[r] (r + 1) := by
  refine ⟨by simp, rfl, fun a b hab hb => by simp at hb; omega, fun b hb => ?_, by omega, hr,
    fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun j h1 h2 hj => ?_, fun _ _ => rfl, rfl⟩
  · simp at hb; subst hb; exact ⟨le_rfl, by simp⟩
  · simp at hb; subst hb; exact hcan
  · simp at hb; subst hb; exact hn
  · simp at hb; subst hb; exact hm
  · exact absurd (mem_singleton.mpr (by omega)) hj

theorem Form.skip {r l : Nat} {ks0 ks : ByteArray} {band : Array Nat} (h : C.Form r ks0 ks band l)
    (hs : C.start ≤ r) (hsize : ks0.size = C.rows.size - C.start) (hl : l < C.rows.size)
    (hd : C.modes[l]! = Signature.duplicateMode) :
    C.Form r ks0 (ks.set! (l - C.start) Signature.skippedKind) band (l + 1) := by
  have hls : l - C.start < ks.size := by
    rw [h.size, hsize]; have := h.lt
    have h2 : C.start ≤ l := by omega
    exact Nat.sub_lt_sub_right h2 hl
  refine ⟨h.pos, h.first, h.sorted, fun b hb => ⟨(h.range b hb).1, by have := (h.range b hb).2; omega⟩,
    by have := h.lt; omega, hl, h.canon, h.npos, h.mode, fun j h1 h2 hj => ?_, fun j hj => ?_, by simp [h.size]⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
    · rw [ByteArray.getElem!_set!_ne _ _ _ _ (by omega)]; exact h.dup j h1 h2 hj
    · exact ⟨hd, ByteArray.getElem!_set!_self _ _ _ hls⟩
  · have hne : l - C.start ≠ j := by
      rcases hj with hj | hj | hj
      · intro he; rw [← he] at hj; have := h.lt; omega
      · intro he; rw [← he] at hj; have := h.lt; omega
      · intro he
        obtain ⟨b, hb, hbe⟩ := Array.mem_iff_getElem.mp hj
        have := (h.range b hb).2
        rw [getElem!_pos band b hb, hbe] at this
        omega
    rw [ByteArray.getElem!_set!_ne _ _ _ _ hne]
    exact h.other j (by rcases hj with hj | hj | hj <;> [exact Or.inl hj; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr hj)])

theorem Form.push {r l : Nat} {ks0 ks : ByteArray} {band : Array Nat} (h : C.Form r ks0 ks band l)
    (hl : l < C.rows.size) (hcan : Canon C.p C.w C.columns C.rows[l]! C.values[l]!)
    (hn : 0 < C.rows[l]!.size / 4) (hm : C.modes[l]! ≠ Signature.duplicateMode) :
    C.Form r ks0 ks (band.push l) (l + 1) := by
  have hget : ∀ b < band.size, (band.push l)[b]! = band[b]! := fun b hb => push_lt _ _ hb
  have hlast : (band.push l)[band.size]! = l := push_self _ _
  refine ⟨by simp, by rw [hget 0 h.pos]; exact h.first, fun a b hab hb => ?_, fun b hb => ?_,
    by have := h.lt; omega, hl, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun j h1 h2 hj => ?_,
    fun j hj => ?_, h.size⟩
  all_goals try (simp only [Array.size_push] at hb)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [hget a (by omega), hget b hb]; exact h.sorted a b hab hb
    · rw [hget a hab, hlast]; exact (h.range a hab).2
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [hget b hb]; exact ⟨(h.range b hb).1, by have := (h.range b hb).2; omega⟩
    · rw [hlast]; exact ⟨by have := h.lt; omega, by omega⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [hget b hb]; exact h.canon b hb
    · rw [hlast]; exact hcan
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [hget b hb]; exact h.npos b hb
    · rw [hlast]; exact hn
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · rw [hget b hb]; exact h.mode b hb
    · rw [hlast]; exact hm
  · have hj' : j ∉ band := fun hm => hj (Array.mem_push.mpr (Or.inl hm))
    have hjl : j ≠ l := fun he => hj (Array.mem_push.mpr (Or.inr he))
    exact h.dup j h1 (by omega) hj'
  · refine h.other j ?_
    rcases hj with hj | hj | hj
    · exact Or.inl hj
    · exact Or.inr (Or.inl (by omega))
    · rcases Array.mem_push.mp hj with hj | hj
      · exact Or.inr (Or.inr hj)
      · exact Or.inr (Or.inl (by omega))

theorem Form.le_of_le {r l : Nat} {ks0 ks : ByteArray} {band : Array Nat} (h : C.Form r ks0 ks band l)
    {a b : Nat} (hab : a ≤ b) (hb : b < band.size) : band[a]! ≤ band[b]! := by
  rcases Nat.lt_or_eq_of_le hab with hab | rfl
  · exact (h.sorted a b hab hb).le
  · exact le_rfl

theorem Form.lt_of_lt {r l : Nat} {ks0 ks : ByteArray} {band : Array Nat} (h : C.Form r ks0 ks band l)
    {a b : Nat} (ha : a < band.size) (hab : band[a]! < band[b]!) : a < b := by
  by_contra hba
  have := h.le_of_le (Nat.le_of_not_lt hba) ha
  omega

theorem exists_of_mem {band : Array Nat} {j : Nat} (hj : j ∈ band) : ∃ b < band.size, band[b]! = j := by
  obtain ⟨b, hb, hbe⟩ := Array.mem_iff_getElem.mp hj
  exact ⟨b, hb, by rw [getElem!_pos band b hb, hbe]⟩

theorem mem_of_lt {band : Array Nat} {b : Nat} (hb : b < band.size) : band[b]! ∈ band := by
  rw [getElem!_pos band b hb]; exact Array.getElem_mem hb

/-- The row after band row `b`: band row `b`, or `l` past the band. -/
def nextRow (band : Array Nat) (l b : Nat) : Nat := if b < band.size then band[b]! else l

/-- Rows strictly between band row `b` and the next are skipped duplicates. -/
theorem Form.between {r l : Nat} {ks0 ks : ByteArray} {band : Array Nat} (h : C.Form r ks0 ks band l)
    {b j : Nat} (hb : b < band.size) (h1 : band[b]! < j) (h2 : j < nextRow band l (b + 1)) :
    j ∉ band ∧ r ≤ j ∧ j < l := by
  have hlt : j < l := by
    unfold nextRow at h2
    split_ifs at h2 with hb'
    · exact lt_trans h2 (h.range _ hb').2
    · exact h2
  refine ⟨fun hm => ?_, le_trans (h.range b hb).1 h1.le, hlt⟩
  obtain ⟨c, hc, rfl⟩ := exists_of_mem hm
  have hbc := h.lt_of_lt hb h1
  unfold nextRow at h2
  split_ifs at h2 with hb'
  · have := h.lt_of_lt hc h2; omega
  · omega

/-! The band call. -/

theorem bandOf_size (ps pvs : Array ByteArray) (sl : ByteArray) (band : Array Nat) :
    (C.bandOf ps pvs sl band).rows.size = band.size := by simp

theorem bandOf_get {ps pvs : Array ByteArray} {sl : ByteArray} {band : Array Nat} {b : Nat}
    (hb : b < band.size) :
    (C.bandOf ps pvs sl band).rows[b]! = (C.rows[band[b]!]!, C.values[band[b]!]!) := by
  rw [getElem!_pos _ b (by simpa using hb), Array.getElem_map, getElem!_pos band b hb]

theorem bandOf_row {ps pvs : Array ByteArray} {sl : ByteArray} {band : Array Nat} {b : Nat}
    (hb : b < band.size) : (C.bandOf ps pvs sl band).row b = C.vec band[b]! := by
  unfold Band.row; rw [bandOf_get hb]; rfl

theorem bandOf_head {ps pvs : Array ByteArray} {sl : ByteArray} {band : Array Nat} {b : Nat}
    (hb : b < band.size) : (C.bandOf ps pvs sl band).head b = C.head band[b]! := by
  unfold Band.head; rw [bandOf_get hb]; rfl

theorem bandOf_pre {r l : Nat} {ps pvs : Array ByteArray} {sl ks0 ks : ByteArray} {band : Array Nat}
    (hf : C.Form r ks0 ks band l) (hp : C.p.Prime) (hp64 : C.p < 2 ^ 64)
    (ht : Table C.p C.w C.columns ps pvs sl) : (C.bandOf ps pvs sl band).Pre := by
  refine ⟨hp, hp64, ht, fun b hb => ?_, fun b hb => ?_⟩
  all_goals rw [bandOf_size] at hb; rw [bandOf_get hb]
  · exact hf.canon b hb
  · exact hf.npos b hb

/-- Every remainder of the band lies in the span of the rows up to its row. -/
theorem band_spans {r l : Nat} {ps pvs : Array ByteArray} {sl ks0 ks : ByteArray} {band : Array Nat}
    {outs : Array (Array (Nat × Nat))} (h : C.Main r ps pvs sl ks0) (hf : C.Form r ks0 ks band l)
    (hres : (C.bandOf ps pvs sl band).Result outs) (a : Nat) (ha : a < band.size) :
    Submodule.span (ZMod C.p) ((C.bandOf ps pvs sl band).pivotSet ∪ (C.bandOf ps pvs sl band).earlier outs a)
        ≤ C.V band[a]! ∧
      entriesVec C.p outs[a]!.toList ∈ C.V (band[a]! + 1) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have hspan : Submodule.span (ZMod C.p) ((C.bandOf ps pvs sl band).pivotSet ∪
        (C.bandOf ps pvs sl band).earlier outs a) ≤ C.V band[a]! := by
      refine Submodule.span_le.mpr fun v hv => ?_
      rcases hv with ⟨i, hi, rfl⟩ | ⟨a', ha', rfl⟩
      · exact C.V_mono (hf.range a ha).1 (h.span i hi)
      · exact C.V_mono (hf.sorted a' a ha' ha) (ih a' ha' (by omega)).2
    refine ⟨hspan, ?_⟩
    have hs := hspan (hres.span a (by rw [bandOf_size]; exact ha))
    rw [bandOf_row ha] at hs
    have := Submodule.add_mem _ (C.V_mono (Nat.le_succ _) hs) (C.vec_mem band[a]!)
    rwa [sub_add_cancel] at this

end Call

end HexGroebnerTheory.Refines.Ordered
