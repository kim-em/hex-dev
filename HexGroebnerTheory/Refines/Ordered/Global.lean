/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.StepSpec

@[expose] public section

/-! The invariant of the call loop of ordered elimination.

Before each call, the rows before `q` are recorded: their outcomes `ks`, and a
pivot table holding, in row order, one monic pivot per pivot outcome. A call
returns the outcomes of the next rows and their pivots (`Call.Spec`), which are
then installed in order (`Load`) and appended (`global_step`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

/-! Ranks of appended outcomes. -/

theorem append_get_left {ks ks' : ByteArray} {j : Nat} (hj : j < ks.size) : (ks ++ ks')[j]! = ks[j]! := by
  rw [getElem!_pos (ks ++ ks') j (by simp; omega), getElem!_pos ks j hj, ByteArray.getElem_append_left hj]

theorem append_get_right {ks ks' : ByteArray} {j : Nat} : (ks ++ ks')[ks.size + j]! = ks'[j]! := by
  by_cases hj : j < ks'.size
  · rw [getElem!_pos (ks ++ ks') (ks.size + j) (by simp; omega), getElem!_pos ks' j hj,
      ByteArray.getElem_append_right (by omega)]
    simp
  · rw [getElem!_neg (ks ++ ks') (ks.size + j) (by simp; omega), getElem!_neg ks' j hj]

theorem rank_append_left {ks ks' : ByteArray} {j : Nat} (hj : j ≤ ks.size) :
    rank (ks ++ ks') j = rank ks j :=
  rank_congr fun i hi => append_get_left (by omega)

theorem rank_append_right {ks ks' : ByteArray} (j : Nat) :
    rank (ks ++ ks') (ks.size + j) = rank ks ks.size + rank ks' j := by
  induction j with
  | zero => exact rank_append_left le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, rank, ih, rank, append_get_right]
    omega

/-- Every pivot index is the rank of a pivot outcome. -/
theorem rank_surj {ks : ByteArray} {n a : Nat} (ha : a < rank ks n) :
    ∃ j < n, isPivot ks[j]! = true ∧ rank ks j = a := by
  induction n with
  | zero => simp [rank] at ha
  | succ n ih =>
    by_cases hp : isPivot ks[n]! = true
    · rw [rank, ite_eq_left hp] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
      · obtain ⟨j, hj, h⟩ := ih ha; exact ⟨j, by omega, h⟩
      · exact ⟨n, by omega, hp, rfl⟩
    · rw [rank, ite_eq_right hp, Nat.add_zero] at ha
      obtain ⟨j, hj, h⟩ := ih ha; exact ⟨j, by omega, h⟩

namespace Call
variable {C : Call}

/-- The pivots returned by a successful call are canonical, nonempty and monic. -/
theorem Spec.row {s : Signature.Step} (h : C.Spec s) {a : Nat} (ha : a < s.columns.size) :
    ∃ j < s.next - C.start, isPivot s.kinds[j]! = true ∧ rank s.kinds j = a ∧
      C.Pivot (C.start + j) s.columns[a]! s.values[a]! := by
  rw [h.count] at ha
  obtain ⟨j, hj, hp, rfl⟩ := rank_surj ha
  exact ⟨j, hj, hp, rfl, h.pivot j hj hp⟩

/-- The pivots of a call installed before index `i`. -/
structure Load (s : Signature.Step) (i : Nat) (ps pvs : Array ByteArray) (sl : ByteArray) : Prop where
  size : ps.size = C.pivots.size + i
  old : ∀ a < C.pivots.size, ps[a]! = C.pivots[a]! ∧ pvs[a]! = C.pivotVs[a]!
  new : ∀ a < i, ps[C.pivots.size + a]! = s.columns[a]! ∧ pvs[C.pivots.size + a]! = s.values[a]!
  table : Table C.p C.w C.columns ps pvs sl
  free : ∀ a < s.columns.size, i ≤ a → slotAt sl (col s.columns[a]! 0) = 0

theorem load_start {s : Signature.Step} (h : C.Spec s) : C.Load s 0 C.pivots C.pivotVs C.slots :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ ha => absurd ha (Nat.not_lt_zero _), h.table,
    fun a ha _ => h.free a ha⟩

theorem load_push {s : Signature.Step} {i : Nat} {ps pvs : Array ByteArray} {sl : ByteArray}
    (h : C.Spec s) (hl : C.Load s i ps pvs sl) (hi : i < s.columns.size) (hcol : C.columns < 2 ^ 32) :
    C.Load s (i + 1) (ps.push s.columns[i]!) (pvs.push s.values[i]!)
      (write sl 4 (4 * col s.columns[i]! 0) (ps.size + 1)) := by
  obtain ⟨j, -, -, -, hP⟩ := h.row hi
  have hpvs := hl.table.size
  have hsz := hl.size
  refine ⟨by simp [hl.size]; omega, fun a ha => ?_, fun a ha => ?_,
    hl.table.install hP.canon hP.pos hP.monic (hl.free i hi le_rfl) hcol, fun a ha hia => ?_⟩
  · rw [push_lt _ _ (by omega), push_lt _ _ (by omega)]; exact hl.old a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · rw [push_lt _ _ (by omega), push_lt _ _ (by omega)]; exact hl.new a ha
    · rw [← hl.size, push_self, ← hpvs, push_self]; exact ⟨rfl, rfl⟩
  · rw [slot_write (h.distinct a ha i hi (by omega))]
    exact hl.free a ha (by omega)

end Call

/-- The call loop before row `q`, over the rows, values and modes of `C`. -/
structure Global (C : Call) (q : Nat) (ps pvs : Array ByteArray) (sl ks : ByteArray) : Prop where
  le : q ≤ C.rows.size
  size : ks.size = q
  table : Table C.p C.w C.columns ps pvs sl
  span : ∀ i < ps.size, packedVec C.p C.w ps[i]! pvs[i]! ∈ C.V q
  count : ps.size = rank ks q
  pivot : ∀ j < q, isPivot ks[j]! = true → C.Pivot j ps[rank ks j]! pvs[rank ks j]!
  rest : ∀ j < q, isPivot ks[j]! = false → C.modes[j]! ≠ Signature.duplicateMode → C.vec j ∈ C.V j

/-- The call of ordered elimination from row `q` on the current table. -/
abbrev Call.from (C : Call) (q : Nat) (ps pvs : Array ByteArray) (sl : ByteArray) : Call :=
  { C with start := q, pivots := ps, pivotVs := pvs, slots := sl }

/-- Pivots of a row depend only on the rows of a call. -/
theorem Call.Pivot.base {C : Call} {q j : Nat} {ps pvs : Array ByteArray} {sl cs vs : ByteArray}
    (h : (C.from q ps pvs sl).Pivot j cs vs) : C.Pivot j cs vs :=
  ⟨h.canon, h.pos, h.monic, h.head_le, h.row, h.dup, h.vec⟩

theorem global_start (C : Call) (hsl : C.slots = { data := Array.replicate (4 * C.columns) 0 }) :
    Global C 0 #[] #[] C.slots ByteArray.empty := by
  refine ⟨Nat.zero_le _, rfl, ⟨rfl, by rw [hsl]; simp [ByteArray.size], fun i hi => absurd hi (by simp),
    fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp),
    fun c hc => ?_⟩, fun i hi => absurd hi (by simp), rfl, fun j hj => absurd hj (by omega),
    fun j hj => absurd hj (by omega)⟩
  have h0 : slotAt C.slots c = 0 := by
    rw [slotAt, hsl]
    simp only [Native.read, Call.zeros_get]
    rfl
  exact ⟨by rw [h0]; simp, fun h => absurd h0 h⟩

/-- The table pivots lie in the span before the next call. -/
theorem Global.pivots {C : Call} {q : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (h : Global C q ps pvs sl ks) :
    ∀ i < (C.from q ps pvs sl).pivots.size,
      packedVec (C.from q ps pvs sl).p (width (C.from q ps pvs sl).p)
        (C.from q ps pvs sl).pivots[i]! (C.from q ps pvs sl).pivotVs[i]! ∈ (C.from q ps pvs sl).V q :=
  h.span

/-- A successful call, its pivots installed and its outcomes appended, extends
the invariant to the rows before its `next`. -/
theorem global_step {C : Call} {q : Nat} {ps pvs ps' pvs' : Array ByteArray} {sl sl' ks : ByteArray}
    {s : Signature.Step} (h : Global C q ps pvs sl ks) (hs : (C.from q ps pvs sl).Spec s)
    (hl : (C.from q ps pvs sl).Load s s.columns.size ps' pvs' sl') :
    Global C s.next ps' pvs' sl' (ks ++ s.kinds) := by
  have hq : q ≤ s.next := hs.start_le
  have hsz := h.size
  have hks : s.kinds.size = s.next - q := hs.kinds_size
  have hcnt : s.columns.size = rank s.kinds (s.next - q) := hs.count
  have hpsz : ps'.size = ps.size + s.columns.size := hl.size
  have hold : ∀ a < ps.size, ps'[a]! = ps[a]! ∧ pvs'[a]! = pvs[a]! := hl.old
  have hnew : ∀ a < s.columns.size, ps'[ps.size + a]! = s.columns[a]! ∧
      pvs'[ps.size + a]! = s.values[a]! := hl.new
  have hrankq : rank (ks ++ s.kinds) q = rank ks q := rank_append_left (by omega)
  have hrank : ∀ j, q ≤ j → rank (ks ++ s.kinds) j = ps.size + rank s.kinds (j - q) := by
    intro j hj
    have := rank_append_right (ks := ks) (ks' := s.kinds) (j - q)
    rw [hsz, show q + (j - q) = j by omega] at this
    rw [this, ← hsz, h.count, hsz]
  have hget : ∀ j, q ≤ j → (ks ++ s.kinds)[j]! = s.kinds[j - q]! := by
    intro j hj
    have := append_get_right (ks := ks) (ks' := s.kinds) (j := j - q)
    rwa [hsz, show q + (j - q) = j by omega] at this
  refine ⟨hs.next_le, by simp [hsz, hks]; omega, hl.table, fun i hi => ?_, ?_, fun j hj hp => ?_,
    fun j hj hp hd => ?_⟩
  · by_cases hi' : i < ps.size
    · rw [(hold i hi').1, (hold i hi').2]
      exact C.V_mono hq (h.span i hi')
    · obtain ⟨a, rfl⟩ : ∃ a, i = ps.size + a := ⟨i - ps.size, by omega⟩
      have ha : a < s.columns.size := by omega
      rw [(hnew a ha).1, (hnew a ha).2]
      obtain ⟨j, hj, -, -, hP⟩ := hs.row ha
      obtain ⟨c, -, hc⟩ := hP.vec
      have hj' : j < s.next - q := hj
      have hc' : packedVec C.p C.w s.columns[a]! s.values[a]! - c • C.vec (q + j) ∈ C.V (q + j) := hc
      have hmem : packedVec C.p C.w s.columns[a]! s.values[a]! ∈ C.V (q + j + 1) := by
        have h1 := C.V_mono (Nat.le_succ (q + j)) hc'
        have h2 := Submodule.smul_mem _ c (C.vec_mem (q + j))
        have := Submodule.add_mem _ h1 h2
        rwa [sub_add_cancel] at this
      exact C.V_mono (by omega) hmem
  · rw [hpsz, hcnt, show s.next = q + (s.next - q) by omega, ← hsz, rank_append_right, hsz, ← h.count]
    simp only [Nat.add_sub_cancel_left]
  · by_cases hjq : j < q
    · rw [append_get_left (by omega)] at hp
      rw [rank_append_left (ks' := s.kinds) (by omega : j ≤ ks.size)]
      have hlt : rank ks j < ps.size := by rw [h.count]; exact rank_lt hjq hp
      rw [(hold _ hlt).1, (hold _ hlt).2]
      exact h.pivot j hjq hp
    · rw [hget j (by omega)] at hp
      have hj' : j - q < s.next - q := by omega
      have hlt : rank s.kinds (j - q) < s.columns.size := by rw [hcnt]; exact rank_lt hj' hp
      rw [hrank j (by omega), (hnew _ hlt).1, (hnew _ hlt).2]
      have := hs.pivot (j - q) hj' hp
      rw [show (C.from q ps pvs sl).start + (j - q) = j by simp; omega] at this
      exact this.base
  · by_cases hjq : j < q
    · rw [append_get_left (by omega)] at hp
      exact h.rest j hjq hp hd
    · rw [hget j (by omega)] at hp
      have := hs.rest (j - q) (show j - q < s.next - q by omega) hp
      simp only [show q + (j - q) = j by omega] at this
      exact this hd

end HexGroebnerTheory.Refines.Ordered
