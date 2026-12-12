/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixCore

@[expose] public section

/-! Row transitions of the pivot-table invariant `Core`: a row reduced to zero
(`core_zero`), a new pivot installed at a free column (`core_install`), and an
independent remainder (`core_remainder`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Rows

private theorem push_get {α : Type} [Inhabited α] (a : Array α) (x : α) (i : Nat) :
    (a.push x)[i]! = if i < a.size then a[i]! else if i = a.size then x else default := by
  by_cases h : i < a.size
  · simp only [h, ↓reduceIte]
    rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt h]
  · by_cases h' : i = a.size
    · subst h'
      simp only [h, ↓reduceIte]
      rw [getElem!_pos (a.push x) _ (by simp), Array.getElem_push_eq]
    · simp only [h, h', ↓reduceIte]
      rw [getElem!_neg _ _ (by simp; omega)]

private theorem push_get_lt {α : Type} [Inhabited α] (a : Array α) (x : α) (i : Nat)
    (h : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [push_get]; simp [h]

private theorem push_get_size {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [push_get]; simp

private theorem read_out (data : ByteArray) (w o : Nat) (h : data.size ≤ o) :
    Native.read data w o = 0 := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih =>
    simp only [Native.read]
    rw [getElem!_neg data o (by omega), ih (o + 1) (by omega)]
    rfl

private theorem slot_lt {slots : ByteArray} {columns c : Nat} (hs : slots.size = columns * 4)
    (h : slot slots c ≠ 0) : c < columns := by
  by_contra hc
  exact h (read_out _ _ _ (by omega))

private theorem slot_set (slots : ByteArray) (columns : Nat) (hs : slots.size = columns * 4)
    (c : Nat) (hc : c < columns) (v : Nat) (hv : v < 4294967296) (c' : Nat) :
    slot (Packed.set .u32 slots c v.toUInt64) c' = if c' = c then v else slot slots c' := by
  have hv' : v.toUInt64.toNat = v := by simp; omega
  rw [MatrixBytes.packed_set, hv']
  simp only [Width.bytes, slot]
  split
  · rename_i hcc
    subst hcc
    rw [Nat.mul_comm 4 c', MatrixBytes.read_write_self _ _ _ _ (by omega)]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  · exact MatrixBytes.read_write_disjoint _ _ _ _ _ _ (by omega)

variable {field : PrimeField}

private theorem inputSet_succ (reducers targets : Array SparseRow) (independent : Bool) (n : Nat) :
    inputSet field reducers targets independent (n + 1) =
      inputSet field reducers targets independent n ∪
        {v | (n < reducers.size ∨ independent = false) ∧
          v = rowVec field (inputRow reducers targets n)} := by
  ext v
  simp only [inputSet, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨i, ⟨hi, hc⟩, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i, ⟨hi, hc⟩, rfl⟩
    · exact Or.inr ⟨hc, rfl⟩
  · rintro (⟨i, ⟨hi, hc⟩, rfl⟩ | ⟨hc, rfl⟩)
    · exact ⟨i, ⟨by omega, hc⟩, rfl⟩
    · exact ⟨n, ⟨by omega, hc⟩, rfl⟩

private theorem inputSet_reducers (reducers targets : Array SparseRow) (independent : Bool) :
    inputSet field reducers targets independent reducers.size = vecs field reducers := by
  ext v
  simp only [inputSet, vecs, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, ⟨hi, _⟩, rfl⟩
    refine ⟨reducers[i]!, ?_, ?_⟩
    · rw [getElem!_pos reducers i hi]; exact Array.getElem_mem hi
    · simp [inputRow, hi]
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
    exact ⟨i, ⟨hi, Or.inl hi⟩, by simp [inputRow, hi]⟩

private theorem inputSet_sub (reducers targets : Array SparseRow) (n : Nat) :
    inputSet field reducers targets true n ⊆ vecs field reducers := by
  rintro v ⟨i, ⟨_, hc⟩, rfl⟩
  have hi : i < reducers.size := by simpa using hc
  refine ⟨reducers[i]!, ?_, ?_⟩
  · rw [getElem!_pos reducers i hi]; exact Array.getElem_mem hi
  · simp [inputRow, hi]

private theorem pivotSet_push_le (pivots : Array Pivot) (q : Pivot) (lo hi : Nat)
    (h : hi ≤ pivots.size) : pivotSet field (pivots.push q) lo hi = pivotSet field pivots lo hi := by
  apply Set.image_congr
  intro i hi'
  rw [push_get_lt _ _ _ (by have := hi'.2; omega)]

private theorem pivotSet_push (pivots : Array Pivot) (q : Pivot) (lo : Nat) (h : lo ≤ pivots.size) :
    pivotSet field (pivots.push q) lo (pivots.size + 1) =
      insert (rowVec field q.row) (pivotSet field pivots lo pivots.size) := by
  have hIco : Set.Ico lo (pivots.size + 1) = insert pivots.size (Set.Ico lo pivots.size) := by
    ext i; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
  simp only [pivotSet, hIco, Set.image_insert_eq, push_get_size]
  congr 1
  exact pivotSet_push_le pivots q lo pivots.size le_rfl

private theorem pivotSet_split (pivots : Array Pivot) (lo mid hi : Nat) (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) :
    pivotSet field pivots lo hi = pivotSet field pivots lo mid ∪ pivotSet field pivots mid hi := by
  simp only [pivotSet, ← Set.image_union, Set.Ico_union_Ico_eq_Ico h1 h2]

private theorem sup_span_eq {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (d t : M) (h : d - t ∈ S) :
    S ⊔ Submodule.span R {d} = S ⊔ Submodule.span R {t} := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have : d = (d - t) + t := by abel
    rw [this]
    exact Submodule.add_mem_sup h (Submodule.mem_span_singleton_self t)
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have : t = d - (d - t) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self d))
      (Submodule.mem_sup_left h)

private theorem empty_valid (columns : Nat) : RowValid field columns ({} : SparseRow) where
  columns_size := by simp [SparseRow.size]
  coefficients_size := by simp [SparseRow.size]
  column_lt := by intro k hk; simp [SparseRow.size] at hk
  increasing := by intro i j _ hj; simp [SparseRow.size] at hj
  coeff_pos := by intro k hk; simp [SparseRow.size] at hk
  coeff_lt := by intro k hk; simp [SparseRow.size] at hk

variable {columns : Nat} {reducers targets : Array SparseRow} {independent : Bool} {input : Nat}
  {slots : ByteArray} {pivots : Array Pivot} {nativePivots : Array Native.Scan.Pivot}
  {remainders : Array RemainderRow} {rank : Nat}

/-- A row that lies in the pivot span leaves the pivot table unchanged. -/
theorem core_zero
    (hcore : Core field columns reducers targets independent input slots pivots nativePivots
      remainders rank)
    (hinput : input < reducers.size + targets.size)
    (hspan : rowVec field (inputRow reducers targets input) ∈
      Submodule.span (K field) (pivotSet field pivots 0 pivots.size))
    (hlead : input < reducers.size → 0 < (inputRow reducers targets input).size →
      slot slots (lead (inputRow reducers targets input)) ≠ 0)
    (sugar : Nat) :
    Core field columns reducers targets independent (input + 1) slots pivots nativePivots
      (if independent = true ∧ reducers.size ≤ input then remainders.push ⟨{}, none, sugar⟩
        else remainders) rank := by
  have hspan' : Submodule.span (K field) (inputSet field reducers targets independent (input + 1)) =
      Submodule.span (K field) (inputSet field reducers targets independent input) := by
    rw [hcore.span] at hspan
    apply le_antisymm
    · rw [Submodule.span_le, inputSet_succ, Set.union_subset_iff]
      refine ⟨Submodule.subset_span, ?_⟩
      rintro v ⟨_, rfl⟩
      exact hspan
    · exact Submodule.span_mono (by rw [inputSet_succ]; exact Set.subset_union_left)
  exact {
  bound := hcore.bound
  table := hcore.table
  native_size := hcore.native_size
  native := hcore.native
  size_le := by have := hcore.size_le; omega
  rank_le := hcore.rank_le
  from_target := hcore.from_target
  reducer_phase := fun h => hcore.reducer_phase (h.imp (fun h => by omega) id)
  input_le := by omega
  span := by rw [hspan']; exact hcore.span
  reducer_span := by
    intro h
    by_cases h' : reducers.size ≤ input
    · exact hcore.reducer_span h'
    · have hsize := hcore.reducer_phase (Or.inl (by omega))
      have hn : input + 1 = reducers.size := by omega
      rw [← hsize, hcore.span, ← hspan', hn, inputSet_reducers]
  reducer_lead := by
    intro i hi hin hpos
    rcases Nat.lt_succ_iff_lt_or_eq.mp hin with hin | rfl
    · exact hcore.reducer_lead i hi hin hpos
    · have hrow : inputRow reducers targets i = reducers[i]! := by simp [inputRow, hi]
      have hne := hlead hi (by rw [hrow]; exact hpos)
      rw [hrow] at hne
      refine ⟨hne, ?_⟩
      have := (hcore.table.lead_slot _ (slot_lt hcore.table.slots_size hne) hne).1
      rw [hcore.native_size, hcore.reducer_phase (Or.inl (by omega))] at this
      exact this
  created := by
    obtain ⟨origin, ho⟩ := hcore.created
    exact ⟨origin, fun i h1 h2 => by
      obtain ⟨a, b⟩ := ho i h1 h2
      exact ⟨by omega, b⟩⟩
  remaining := by
    have hrem := hcore.remaining
    cases hind : independent
    · simp only [hind, Bool.false_eq_true, false_and, ↓reduceIte] at hrem ⊢
      exact hrem
    · simp only [hind, ↓reduceIte, true_and] at hrem ⊢
      obtain ⟨hsize, hk⟩ := hrem
      by_cases ht : reducers.size ≤ input
      · simp only [ht, ↓reduceIte]
        refine ⟨by simp [hsize]; omega, fun k hk' => ?_⟩
        simp only [Array.size_push] at hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
        · rw [push_get_lt _ _ _ hk']; exact hk k hk'
        · rw [push_get_size]
          refine ⟨empty_valid columns, ⟨rowVec field targets[remainders.size]!, ?_, by simp⟩, by simp⟩
          have hrow : inputRow reducers targets input = targets[remainders.size]! := by
            simp [inputRow, Nat.not_lt.mpr ht, hsize]
          rw [hcore.span] at hspan
          subst hind
          rw [hrow] at hspan
          exact Submodule.span_mono (inputSet_sub reducers targets input) hspan
      · simp only [ht, ↓reduceIte]
        refine ⟨by omega, hk⟩ }

/-- A reduced row with a nonzero entry in a free column installs a new pivot. -/
theorem core_install
    (hcore : Core field columns reducers targets independent input slots pivots nativePivots
      remainders rank)
    (hinput : input < reducers.size + targets.size)
    (row : SparseRow) (c : Nat) (inv : UInt64) (sugar : Nat) (d : ℕ →₀ K field)
    (hnot : ¬(independent = true ∧ reducers.size ≤ input))
    (hvalid : RowValid field columns row) (hmonic : Monic field row) (hlead : lead row = c)
    (hc : c < columns) (hslot : slot slots c = 0)
    (hd : d - rowVec field (inputRow reducers targets input) ∈
      Submodule.span (K field) (pivotSet field pivots 0 pivots.size))
    (hinv : 0 < inv.toNat) (hinv' : inv.toNat < field.modulus.toNat)
    (hvec : rowVec field row = ((inv.toNat : ℕ) : K field) • d)
    (hreduced : reducers.size ≤ input → ∀ c' < columns, slot slots c' ≠ 0 → rowVec field row c' = 0)
    (hreducer : input < reducers.size → 0 < (inputRow reducers targets input).size →
      slot slots (lead (inputRow reducers targets input)) ≠ 0 ∨
        lead (inputRow reducers targets input) = c) :
    Core field columns reducers targets independent (input + 1)
      (Packed.set .u32 slots c (pivots.size + 1).toUInt64)
      (pivots.push ⟨row, decide (reducers.size ≤ input), none, inv, sugar⟩)
      (nativePivots.push ⟨row.columns, row.coefficients, sugar⟩) remainders
      (rank + if reducers.size ≤ input then 0 else 1) := by
  have hsz := hcore.size_le
  have hbound := hcore.bound
  have hns := hcore.native_size
  have hrk := hcore.rank_le
  have hss := hcore.table.slots_size
  have hset (c' : Nat) : slot (Packed.set .u32 slots c (pivots.size + 1).toUInt64) c' =
      if c' = c then pivots.size + 1 else slot slots c' :=
    slot_set slots columns hss c hc _ (by omega) c'
  have hne {c' : Nat} (h : slot slots c' ≠ 0) :
      slot (Packed.set .u32 slots c (pivots.size + 1).toUInt64) c' = slot slots c' := by
    rw [hset]; split
    · rename_i h'; subst h'; exact absurd hslot h
    · rfl
  have hnat : nativeRow ⟨row.columns, row.coefficients, sugar⟩ = row := rfl
  -- the multiplier is a unit
  have : Fact (Nat.Prime field.modulus.toNat) := ⟨Nat.prime_def.mpr field.prime⟩
  have hunit : IsUnit ((inv.toNat : ℕ) : K field) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have := Nat.le_of_dvd hinv ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have hcontrib : input < reducers.size ∨ independent = false := by
    cases independent <;> simp_all
  have hsucc : inputSet field reducers targets independent (input + 1) =
      insert (rowVec field (inputRow reducers targets input))
        (inputSet field reducers targets independent input) := by
    rw [inputSet_succ, Set.insert_eq, Set.union_comm]
    congr 1
    ext v; simp [hcontrib]
  have hspan' : Submodule.span (K field)
      (pivotSet field (pivots.push ⟨row, decide (reducers.size ≤ input), none, inv, sugar⟩) 0
        (pivots.size + 1)) =
      Submodule.span (K field) (inputSet field reducers targets independent (input + 1)) := by
    rw [pivotSet_push _ _ _ (Nat.zero_le _), hsucc, Submodule.span_insert, Submodule.span_insert,
      hvec, Submodule.span_singleton_smul_eq hunit, sup_comm, sup_span_eq _ _ _ hd, sup_comm,
      hcore.span]
  exact {
  bound := hbound
  table := {
    slots_size := by rw [MatrixBytes.packed_set, MatrixBytes.size_write']; exact hss
    valid := by
      intro i hi
      simp only [Array.size_push] at hi
      rw [push_get]
      split
      · exact hcore.table.valid i (by assumption)
      · rw [show i = nativePivots.size by omega, ite_eq_left_of_eq_true _ _ (eq_self _)]; exact hvalid
    monic := by
      intro i hi
      simp only [Array.size_push] at hi
      rw [push_get]
      split
      · exact hcore.table.monic i (by assumption)
      · rw [show i = nativePivots.size by omega, ite_eq_left_of_eq_true _ _ (eq_self _)]; exact hmonic
    slot_lead := by
      intro i hi
      simp only [Array.size_push] at hi ⊢
      rw [push_get]
      split
      · rename_i h
        have := hcore.table.slot_lead i h
        rw [hne (by omega)]; exact this
      · rw [show i = nativePivots.size by omega, ite_eq_left_of_eq_true _ _ (eq_self _), hnat, hlead, hset]
        simp; omega
    lead_slot := by
      intro c' hc' h
      simp only [Array.size_push]
      rw [hset] at h ⊢
      split
      · rename_i h'
        subst h'
        refine ⟨by omega, ?_⟩
        rw [show pivots.size + 1 - 1 = nativePivots.size by omega, push_get_size, hnat, hlead]
      · rename_i h'
        simp only [h', ↓reduceIte] at h
        obtain ⟨a, b⟩ := hcore.table.lead_slot c' hc' h
        refine ⟨by omega, ?_⟩
        rw [push_get_lt _ _ _ (by omega)]; exact b }
  native_size := by simp [hns]
  native := by
    intro i hi
    simp only [Array.size_push] at hi
    rw [push_get, push_get]
    by_cases h : i < pivots.size
    · simp only [h, hns, ↓reduceIte]; exact hcore.native i h
    · obtain rfl : i = pivots.size := by omega
      rw [hns, ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl _)),
        ite_eq_left_of_eq_true _ _ (eq_self _), ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl _)),
        ite_eq_left_of_eq_true _ _ (eq_self _)]
      rfl
  size_le := by simp; omega
  rank_le := by
    simp only [Array.size_push]
    split
    · omega
    · have := hcore.reducer_phase (Or.inl (by omega)); omega
  from_target := by
    intro i hi
    simp only [Array.size_push] at hi
    rw [push_get]
    by_cases h : i < pivots.size
    · simp only [h, ↓reduceIte]
      rw [hcore.from_target i h]
      by_cases ht : reducers.size ≤ input
      · simp [ht]
      · have := hcore.reducer_phase (Or.inl (by omega)); simp [ht]; omega
    · obtain rfl : i = pivots.size := by omega
      simp only [h, ↓reduceIte]
      by_cases ht : reducers.size ≤ input
      · simp [ht]; omega
      · have := hcore.reducer_phase (Or.inl (by omega)); simp [ht]; omega
  reducer_phase := by
    intro h
    have hlt : input < reducers.size := by
      rcases h with h | h
      · omega
      · cases independent <;> simp_all
    have := hcore.reducer_phase (Or.inl (by omega))
    simp [Nat.not_le.mpr hlt]; omega
  input_le := by omega
  span := by rw [Array.size_push]; exact hspan'
  reducer_span := by
    intro h
    by_cases h' : reducers.size ≤ input
    · simp only [h', ↓reduceIte, Nat.add_zero]
      rw [pivotSet_push_le _ _ _ _ hrk]; exact hcore.reducer_span h'
    · have hsize := hcore.reducer_phase (Or.inl (by omega))
      have e : (if reducers.size ≤ input then 0 else 1) = 1 := by simp [h']
      rw [e, ← hsize, hspan', show input + 1 = reducers.size by omega, inputSet_reducers]
  reducer_lead := by
    intro i hi hin hpos
    rcases Nat.lt_succ_iff_lt_or_eq.mp hin with hin | rfl
    · obtain ⟨a, b⟩ := hcore.reducer_lead i hi hin hpos
      rw [hne a]; exact ⟨a, by split <;> omega⟩
    · have hrow : inputRow reducers targets i = reducers[i]! := by simp [inputRow, hi]
      have hsize := hcore.reducer_phase (Or.inl (by omega))
      simp only [Nat.not_le.mpr hi, ↓reduceIte]
      rcases hreducer hi (by rw [hrow]; exact hpos) with h | h
      · rw [hrow] at h
        rw [hne h]
        have := (hcore.table.lead_slot _ (slot_lt hss h) h).1
        exact ⟨h, by omega⟩
      · rw [hrow] at h
        rw [hset, ite_eq_left_of_eq_true _ _ (eq_true h)]
        exact ⟨by omega, by omega⟩
  created := by
    obtain ⟨origin, ho⟩ := hcore.created
    by_cases ht : reducers.size ≤ input
    · simp only [ht, ↓reduceIte, Nat.add_zero, Array.size_push]
      refine ⟨Function.update origin pivots.size (input - reducers.size), fun i h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
      · obtain ⟨a, b, e, f, ⟨v, hv, g⟩, k⟩ := ho i h1 h2
        rw [push_get_lt _ _ _ h2, Function.update_of_ne (by omega),
          pivotSet_push_le _ _ _ _ h2.le]
        refine ⟨by omega, fun j hj hj' => ?_, e, f, ⟨v, hv, g⟩, fun j hj => ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact b j hj hj'
        · rw [push_get_lt _ _ _ (by omega)]; exact k j hj
      · rw [push_get_size, Function.update_self, pivotSet_push_le _ _ _ _ le_rfl]
        refine ⟨by omega, fun j hj hj' => ?_, hinv, hinv', ⟨rowVec field
          (inputRow reducers targets input) - d, ?_, ?_⟩, fun j hj => ?_⟩
        · rw [Function.update_of_ne (by omega)]
          have := (ho j hj hj' ).1
          omega
        · have hm : rowVec field (inputRow reducers targets input) - d ∈
              Submodule.span (K field) (pivotSet field pivots 0 pivots.size) := by
            rw [← neg_sub]; exact Submodule.neg_mem _ hd
          rwa [pivotSet_split _ 0 rank _ (Nat.zero_le _) hrk, Submodule.span_union,
            hcore.reducer_span ht, ← Submodule.span_union] at hm
        · have hrow : inputRow reducers targets input = targets[input - reducers.size]! := by
            simp [inputRow, Nat.not_lt.mpr ht]
          rw [hvec, ← hrow]; congr 1; abel
        · rw [push_get_lt _ _ _ hj, ← hcore.native j hj]
          apply hreduced ht
          · have h := hcore.table.slot_lead j (by omega)
            exact slot_lt hss (by omega)
          · rw [hcore.table.slot_lead j (by omega)]; omega
    · have hsize := hcore.reducer_phase (Or.inl (by omega))
      simp only [ht, ↓reduceIte, Array.size_push]
      exact ⟨origin, fun i h1 h2 => absurd h2 (by omega)⟩
  remaining := by
    have hrem := hcore.remaining
    cases hind : independent
    · simp only [hind, Bool.false_eq_true, ↓reduceIte] at hrem ⊢; exact hrem
    · simp only [hind, ↓reduceIte] at hrem ⊢
      have hlt : input < reducers.size := by simp_all
      obtain ⟨hsize, _⟩ := hrem
      exact ⟨by omega, fun k hk => absurd hk (by omega)⟩ }

/-- An independent target's remainder leaves the pivot table unchanged. -/
theorem core_remainder
    (hcore : Core field columns reducers targets independent input slots pivots nativePivots
      remainders rank)
    (hinput : input < reducers.size + targets.size)
    (hind : independent = true) (htarget : reducers.size ≤ input)
    (row : SparseRow) (sugar : Nat) (hvalid : RowValid field columns row)
    (hd : rowVec field row - rowVec field (inputRow reducers targets input) ∈
      Submodule.span (K field) (pivotSet field pivots 0 pivots.size))
    (hreduced : ∀ c' < columns, slot slots c' ≠ 0 → rowVec field row c' = 0) :
    Core field columns reducers targets independent (input + 1) slots pivots nativePivots
      (remainders.push ⟨row, none, sugar⟩) rank := by
  have hset : inputSet field reducers targets independent (input + 1) =
      inputSet field reducers targets independent input := by
    rw [inputSet_succ]
    have : {v | (input < reducers.size ∨ independent = false) ∧
        v = rowVec field (inputRow reducers targets input)} = (∅ : Set (ℕ →₀ K field)) := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, _⟩; rcases h with h | h <;> simp_all; omega
    rw [this, Set.union_empty]
  exact {
  bound := hcore.bound
  table := hcore.table
  native_size := hcore.native_size
  native := hcore.native
  size_le := by have := hcore.size_le; omega
  rank_le := hcore.rank_le
  from_target := hcore.from_target
  reducer_phase := fun _ => hcore.reducer_phase (Or.inr hind)
  input_le := by omega
  span := by rw [hset]; exact hcore.span
  reducer_span := fun _ => hcore.reducer_span htarget
  reducer_lead := fun i hi _ hpos => hcore.reducer_lead i hi (by omega) hpos
  created := by
    obtain ⟨origin, ho⟩ := hcore.created
    exact ⟨origin, fun i h1 h2 => by
      obtain ⟨a, b⟩ := ho i h1 h2
      exact ⟨by omega, b⟩⟩
  remaining := by
    have hrem := hcore.remaining
    subst hind
    simp only [↓reduceIte] at hrem ⊢
    obtain ⟨hsize, hk⟩ := hrem
    refine ⟨by simp [hsize]; omega, fun k hk' => ?_⟩
    simp only [Array.size_push] at hk'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · rw [push_get_lt _ _ _ hk']; exact hk k hk'
    · rw [push_get_size]
      have hrow : inputRow reducers targets input = targets[remainders.size]! := by
        simp [inputRow, Nat.not_lt.mpr htarget, hsize]
      refine ⟨hvalid, ⟨rowVec field targets[remainders.size]! - rowVec field row, ?_, by abel⟩,
        hreduced⟩
      rw [hcore.span, hrow] at hd
      have := Submodule.span_mono (inputSet_sub reducers targets input) hd
      rw [← neg_sub]
      exact Submodule.neg_mem _ this }

/--
info: 'HexGroebnerTheory.Refines.Elimination.core_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms core_zero

/--
info: 'HexGroebnerTheory.Refines.Elimination.core_install' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms core_install

/--
info: 'HexGroebnerTheory.Refines.Elimination.core_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms core_remainder

end HexGroebnerTheory.Refines.Elimination
