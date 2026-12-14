/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.StepInst

@[expose] public section

/-! The row loop of `stepCore` as a whole: its initial state from the validated
input, its state at each iteration and after a `break`, and the contract of the
returned rows. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

/-- An early-return invariant that never returns gives its continuation. -/
theorem early_cont {α : Type} {P : Prop} {x : Option α} (h : x = none ∧ P ∨ ∃ a, x = some a ∧ False) : P := by
  rcases h with ⟨-, h⟩ | ⟨_, -, h⟩
  exacts [h, h.elim]

/-- A continuing early-return invariant gives its continuation. -/
theorem early_cont' {α : Type} {Q : α → Prop} {x : Option α} (hx : x = none)
    {R : Prop} (h : x = none ∧ R ∨ ∃ a, x = some a ∧ Q a) : R := by
  rcases h with ⟨-, h⟩ | ⟨_, h, -⟩
  · exact h
  · rw [hx] at h; exact absurd h (by simp)

/-- A returning early-return invariant gives its postcondition. -/
theorem early_ret {α : Type} {Q : α → Prop} {x : Option α} {a : α} (hx : x = some a)
    {R : Prop} (h : x = none ∧ R ∨ ∃ a, x = some a ∧ Q a) : Q a := by
  rcases h with ⟨h, -⟩ | ⟨b, h, hq⟩
  · rw [hx] at h; exact absurd h (by simp)
  · rw [hx] at h; cases h; exact hq

namespace Call
variable (C : Call)

/-- The row loop at a cursor with `k` iterations done: after a `break`
(`done`), rows before `next` are recorded; otherwise `next` is the row count
and rows before `r` are recorded, with at least one row per iteration. -/
def Loop (done : Prop) (k next r : Nat) (ps pvs : Array ByteArray) (sl ks : ByteArray) : Prop :=
  (done → C.Main next ps pvs sl ks) ∧
    (¬done → next = C.rows.size ∧ C.start + k ≤ r ∧ C.Main r ps pvs sl ks)

variable {C}

theorem Loop.main {k next r : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (h : C.Loop False k next r ps pvs sl ks) : C.Main r ps pvs sl ks := (h.2 id).2.2

theorem Loop.next {k next r : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (h : C.Loop False k next r ps pvs sl ks) : next = C.rows.size := (h.2 id).1

theorem loop_break {k next r : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (h : C.Main next ps pvs sl ks) : C.Loop True k next r ps pvs sl ks :=
  ⟨fun _ => h, fun h' => absurd trivial h'⟩

theorem loop_next {k next r r' : Nat} {ps pvs ps' pvs' : Array ByteArray} {sl ks sl' ks' : ByteArray}
    {pref suff : List Nat} {cur : Nat} (hc : [:C.rows.size + 1].toList = pref ++ cur :: suff)
    (hk : pref.length = k) (h : C.Loop False k next r ps pvs sl ks) (hr : r < r')
    (h' : C.Main r' ps' pvs' sl' ks') :
    C.Loop (suff = []) (pref ++ [cur]).length next r' ps' pvs' sl' ks' := by
  obtain ⟨hn, hkr, -⟩ := h.2 id
  have hl := congrArg List.length hc
  rw [prefix_length] at hl
  simp only [List.length_append, List.length_cons] at hl
  refine ⟨fun hs => ?_, fun _ => ⟨hn, by simp; omega, h'⟩⟩
  rw [hs] at hl
  have := h'.le
  simp at hl
  omega

theorem bytes_get (b : ByteArray) (i : Nat) : b[i]! = b.data[i]! := by
  rw [getElem!_def, getElem!_def]
  rcases b with ⟨d⟩
  by_cases h : i < d.size
  · rw [getElem?_pos (⟨d⟩ : ByteArray) i h, getElem?_pos d i h]; rfl
  · rw [getElem?_neg (⟨d⟩ : ByteArray) i h, getElem?_neg d i h]

/-- The empty outcome array. -/
theorem zeros_get (n j : Nat) : ({ data := Array.replicate n 0 } : ByteArray)[j]! = 0 := by
  rw [bytes_get]
  by_cases hj : j < n
  · exact get!_replicate _ _ _ hj
  · rw [getElem!_neg _ j (by simpa using hj)]; rfl

theorem main_start (ht : Table C.p C.w C.columns C.pivots C.pivotVs C.slots)
    (hs : C.start ≤ C.rows.size)
    (hpiv : ∀ i < C.pivots.size, packedVec C.p C.w C.pivots[i]! C.pivotVs[i]! ∈ C.V C.start) :
    C.Main C.start C.pivots C.pivotVs C.slots { data := Array.replicate (C.rows.size - C.start) 0 } := by
  refine ⟨le_rfl, hs, ht, fun _ _ => ⟨rfl, rfl⟩, hpiv, by simp [ByteArray.size], by simp [rank],
    fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega), fun j _ => zeros_get _ _⟩

theorem loop_start (ht : Table C.p C.w C.columns C.pivots C.pivotVs C.slots)
    (hs : C.start ≤ C.rows.size)
    (hpiv : ∀ i < C.pivots.size, packedVec C.p C.w C.pivots[i]! C.pivotVs[i]! ∈ C.V C.start) :
    C.Loop ([:C.rows.size + 1].toList = []) 0 C.rows.size C.start C.pivots C.pivotVs C.slots
      { data := Array.replicate (C.rows.size - C.start) 0 } := by
  refine ⟨fun h => ?_, fun _ => ⟨rfl, by simp, main_start ht hs hpiv⟩⟩
  have := congrArg List.length h
  rw [prefix_length] at this
  simp at this

/-- The validated input table. -/
theorem table_of_checks (hsz : C.pivotVs.size = C.pivots.size) (hsl : C.slots.size = 4 * C.columns)
    (h1 : ∀ i < C.pivots.size,
      Signature.canonical C.p C.w C.columns C.pivots[i]! C.pivotVs[i]! = true ∧
        C.pivots[i]!.size ≠ 0 ∧ read C.pivotVs[i]! C.w 0 = 1 ∧
        read C.slots 4 (4 * read C.pivots[i]! 4 0) = i + 1)
    (h2 : ∀ c < C.columns, read C.slots 4 (4 * c) ≤ C.pivots.size ∧
      (read C.slots 4 (4 * c) ≠ 0 → read C.pivots[read C.slots 4 (4 * c) - 1]! 4 0 = c)) :
    Table C.p C.w C.columns C.pivots C.pivotVs C.slots := by
  refine ⟨hsz, hsl, fun i hi => canonical_spec (h1 i hi).1, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun c hc => h2 c hc⟩
  · have hc := canonical_spec (h1 i hi).1
    have := (h1 i hi).2.1
    have := hc.mod
    omega
  · have := (h1 i hi).2.2.1
    simpa [val] using this
  · have := (h1 i hi).2.2.2
    simpa [slotAt, col] using this

theorem bytes_extract_get {ks : ByteArray} {n j : Nat} (hn : n ≤ ks.size) (hj : j < n) :
    (ks.extract 0 n)[j]! = ks[j]! := by
  rw [getElem!_pos _ j (by rw [ByteArray.size_extract]; omega), getElem!_pos ks j (by omega),
    ByteArray.getElem_extract]
  simp

theorem array_extract_get {α : Type} [Inhabited α] {xs : Array α} {n i : Nat} (hi : n + i < xs.size) :
    (xs.extract n)[i]! = xs[n + i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos xs (n + i) hi, Array.getElem_extract]

/-- The contract of the rows returned after the loop. -/
theorem spec_of_main {q : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (T0 : Table C.p C.w C.columns C.pivots C.pivotVs C.slots) (h : C.Main q ps pvs sl ks)
    (s : Signature.Step) (hk : s.kinds = ks.extract 0 (q - C.start))
    (hc : s.columns = ps.extract C.pivots.size) (hv : s.values = pvs.extract C.pivots.size)
    (hn : s.next = q) : C.Spec s := by
  have hs := h.start_le
  have hle : q - C.start ≤ ks.size := by rw [h.size]; have := h.le; omega
  have hkget : ∀ j < q - C.start, s.kinds[j]! = ks[j]! := fun j hj => by
    rw [hk]; exact bytes_extract_get hle hj
  have hrank : ∀ j ≤ q - C.start, rank s.kinds j = rank ks j := fun j hj =>
    rank_congr fun i hi => hkget i (by omega)
  have hcnt := h.count
  have hpvs := h.table.size
  have hsize : s.columns.size = rank ks (q - C.start) := by rw [hc]; simp; omega
  have hget : ∀ i < s.columns.size, s.columns[i]! = ps[C.pivots.size + i]! ∧
      s.values[i]! = pvs[C.pivots.size + i]! := fun i hi => by
    rw [hsize] at hi
    rw [hc, hv, array_extract_get (by omega), array_extract_get (by omega)]
    exact ⟨rfl, rfl⟩
  -- Pivot heads are registered at distinct slots of the final table.
  have hslot : ∀ i < ps.size, slotAt sl (col ps[i]! 0) = i + 1 := h.table.slot_lead
  refine ⟨T0, by rw [hn]; exact hs, by rw [hn]; exact h.le, ?_, ?_, ?_, fun j hj hp => ?_,
    fun j hj hp hd => ?_, fun i hi => ?_, fun i hi i' hi' hne he => ?_⟩
  · rw [hk, hn, ByteArray.size_extract]; omega
  · rw [hsize, hn, hrank _ le_rfl]
  · rw [hv, hc]; simp; omega
  · rw [hn] at hj
    rw [hkget j hj] at hp
    have hlt := rank_lt hj hp
    rw [hrank j hj.le, (hget _ (by rw [hsize]; exact hlt)).1, (hget _ (by rw [hsize]; exact hlt)).2]
    exact h.pivot j hj hp
  · rw [hn] at hj
    rw [hkget j hj] at hp
    exact h.rest j hj hp hd
  · rw [(hget i hi).1]
    have hi' : C.pivots.size + i < ps.size := by rw [hsize] at hi; omega
    have hlt := (h.table.canon _ hi').col_lt 0 (h.table.pos _ hi')
    by_contra h0
    obtain ⟨hle', hlead⟩ := T0.lead_slot _ hlt
    have hcol := hlead h0
    have hk0 : slotAt C.slots (col ps[C.pivots.size + i]! 0) - 1 < C.pivots.size := by omega
    have hkeep := (h.keep _ hk0).1
    rw [← hkeep] at hcol
    have h1 := hslot _ (by omega : slotAt C.slots (col ps[C.pivots.size + i]! 0) - 1 < ps.size)
    rw [hcol, hslot _ hi'] at h1
    omega
  · rw [(hget i hi).1, (hget i' hi').1] at he
    have h1 := hslot _ (show C.pivots.size + i < ps.size by rw [hsize] at hi; omega)
    rw [he, hslot _ (show C.pivots.size + i' < ps.size by rw [hsize] at hi'; omega)] at h1
    omega

end Call

end HexGroebnerTheory.Refines.Ordered
