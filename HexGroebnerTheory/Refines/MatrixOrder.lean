/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixCore
public import HexGroebnerTheory.Refines.MatrixEchelon

public section

/-! The completed elimination satisfies its contract.

After every input row, the pivot-table invariant `Core` implies
`EliminationSpec` for the final ordering of the pivots by leading column
(`orderedPivots`) and the independent remainders. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Rows

theorem slot_read (slots : ByteArray) (c : Nat) :
    (Packed.read .u32 slots c).toNat = slot slots c := by
  rw [MatrixBytes.packed_read]
  simp [slot, Width.bytes, Nat.mul_comm]

private theorem foldl_ordered (slots : ByteArray) (pivots : Array Pivot) (l : List Nat)
    (acc : Array Pivot) :
    (l.foldl (fun ordered column =>
      if (Packed.read .u32 slots column).toNat = 0 then ordered
      else ordered.push pivots[(Packed.read .u32 slots column).toNat - 1]!) acc).toList =
      acc.toList ++ (l.filter (fun c => slot slots c ≠ 0)).map (fun c => pivots[slot slots c - 1]!) := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih]
    simp only [slot_read]
    by_cases h : slot slots c = 0
    · simp [h]
    · simp [h]

theorem ordered_toList (columns : Nat) (slots : ByteArray) (pivots : Array Pivot) :
    (orderedPivots columns slots pivots).toList =
      ((List.range columns).filter (fun c => slot slots c ≠ 0)).map
        (fun c => pivots[slot slots c - 1]!) := by
  unfold orderedPivots
  rw [foldl_ordered, List.range_eq_range']
  simp

private theorem toList_eq_map {α : Type} [Inhabited α] (xs : Array α) :
    xs.toList = (List.range xs.size).map (fun i => xs[i]!) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [getElem!_pos xs i h1]

private theorem mem_get {α : Type} [Inhabited α] {xs : Array α} {a : α} (h : a ∈ xs) :
    ∃ i < xs.size, xs[i]! = a := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp h
  exact ⟨i, hi, getElem!_pos xs i hi⟩

private theorem get_mem {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (hi : i < xs.size) :
    xs[i]! ∈ xs := by
  rw [getElem!_pos xs i hi]
  exact Array.getElem_mem hi

private theorem range_split (r n : Nat) (h : r ≤ n) :
    List.range n = List.range r ++ List.range' r (n - r) := by
  conv_lhs => rw [show n = r + (n - r) by omega]
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1]
  simp

section
variable {field : PrimeField} {columns : Nat} {slots : ByteArray} {pivots : Array Pivot}
  {nativePivots : Array Native.Scan.Pivot}

private theorem ordered_lead (htable : PivotTable field columns slots nativePivots)
    (hsize : nativePivots.size = pivots.size)
    (hnative : ∀ i < pivots.size, nativeRow nativePivots[i]! = pivots[i]!.row) :
    ∀ c ∈ (List.range columns).filter (fun c => slot slots c ≠ 0),
      slot slots c - 1 < pivots.size ∧ lead pivots[slot slots c - 1]!.row = c := by
  intro c hc
  simp only [List.mem_filter, List.mem_range, ne_eq, decide_not, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not] at hc
  obtain ⟨h1, h2⟩ := htable.lead_slot c hc.1 hc.2
  refine ⟨by omega, ?_⟩
  rw [← hnative _ (by omega)]
  exact h2

private theorem ordered_perm (htable : PivotTable field columns slots nativePivots)
    (hsize : nativePivots.size = pivots.size)
    (hnative : ∀ i < pivots.size, nativeRow nativePivots[i]! = pivots[i]!.row) :
    (orderedPivots columns slots pivots).toList.Perm pivots.toList := by
  have hlead := ordered_lead htable hsize hnative
  set L := (List.range columns).filter (fun c => slot slots c ≠ 0) with hL
  have hI : (L.map fun c => slot slots c - 1).Perm (List.range pivots.size) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact (hlead c hc).1
      · intro hx
        have hv := htable.valid x (by omega)
        have hm := htable.monic x (by omega)
        have hs := htable.slot_lead x (by omega)
        rw [hnative x hx] at hv hm hs
        refine ⟨lead pivots[x]!.row, ?_, by omega⟩
        simp only [hL, List.mem_filter, List.mem_range]
        exact ⟨hv.column_lt 0 hm.1, by simp [hs]⟩
    · apply List.Nodup.map_on
      · intro a ha b hb h
        rw [← (hlead a ha).2, ← (hlead b hb).2, h]
      · exact List.nodup_range.filter _
    · exact List.nodup_range
  rw [ordered_toList, toList_eq_map pivots, ← hL]
  have : L.map (fun c => pivots[slot slots c - 1]!) =
      (L.map fun c => slot slots c - 1).map (fun i => pivots[i]!) := by
    simp [List.map_map, Function.comp_def]
  rw [this]
  exact hI.map _

private theorem ordered_sorted (htable : PivotTable field columns slots nativePivots)
    (hsize : nativePivots.size = pivots.size)
    (hnative : ∀ i < pivots.size, nativeRow nativePivots[i]! = pivots[i]!.row) :
    (orderedPivots columns slots pivots).toList.Pairwise fun a b => lead a.row < lead b.row := by
  have hlead := ordered_lead htable hsize hnative
  rw [ordered_toList, List.pairwise_map]
  have hp : ((List.range columns).filter (fun c => slot slots c ≠ 0)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  refine hp.imp_of_mem ?_
  intro a b ha hb hab
  rw [(hlead a ha).2, (hlead b hb).2]
  exact hab

end

private theorem filter_target (pivots : Array Pivot) (rank : Nat) (hle : rank ≤ pivots.size)
    (hft : ∀ i < pivots.size, pivots[i]!.fromTarget = decide (rank ≤ i)) :
    pivots.toList.filter (·.fromTarget) =
        (List.range' rank (pivots.size - rank)).map (pivots[·]!) ∧
      pivots.toList.filter (fun q => !q.fromTarget) = (List.range rank).map (pivots[·]!) := by
  rw [toList_eq_map pivots, range_split rank pivots.size hle, List.map_append, List.filter_append,
    List.filter_append]
  have h1 : ∀ i ∈ List.range rank, pivots[i]!.fromTarget = false := by
    intro i hi
    simp only [List.mem_range] at hi
    rw [hft i (by omega)]
    simp; omega
  have h2 : ∀ i ∈ List.range' rank (pivots.size - rank), pivots[i]!.fromTarget = true := by
    intro i hi
    simp only [List.mem_range'_1] at hi
    rw [hft i (by omega)]
    simp; omega
  constructor
  · rw [List.filter_eq_nil_iff.mpr (by
        intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; simp [h1 i hi]),
      List.filter_eq_self.mpr (by
        intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; simp [h2 i hi])]
    simp
  · rw [List.filter_eq_self.mpr (by
        intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; simp [h1 i hi]),
      List.filter_eq_nil_iff.mpr (by
        intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; simp [h2 i hi])]
    simp

section
variable (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
  (independent : Bool) (slots : ByteArray) (pivots : Array Pivot)
  (nativePivots : Array Native.Scan.Pivot) (remainders : Array RemainderRow) (rank : Nat)

private theorem pivotVecs_eq (hcore : Core field columns reducers targets independent
      (reducers.size + targets.size) slots pivots nativePivots remainders rank) (b : Bool) :
    pivotVecs field (orderedPivots columns slots pivots) b =
      pivotSet field pivots (if b then rank else 0) (if b then pivots.size else rank) := by
  have hperm := ordered_perm hcore.table hcore.native_size hcore.native
  have hle := hcore.rank_le
  ext v
  simp only [pivotVecs, pivotSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ico]
  constructor
  · rintro ⟨q, hq, hft, rfl⟩
    have hq' : q ∈ pivots := Array.mem_toList_iff.mp
      (hperm.mem_iff.mp (Array.mem_toList_iff.mpr hq))
    obtain ⟨i, hi, rfl⟩ := mem_get hq'
    refine ⟨i, ?_, rfl⟩
    rw [hcore.from_target i hi] at hft
    cases b <;> simp at hft <;> simp <;> omega
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < pivots.size := by cases b <;> simp at hi <;> omega
    refine ⟨pivots[i]!, ?_, ?_, rfl⟩
    · exact Array.mem_toList_iff.mp
        (hperm.mem_iff.mpr (Array.mem_toList_iff.mpr (get_mem pivots i hi')))
    · rw [hcore.from_target i hi']
      cases b <;> simp at hi ⊢ <;> omega

private theorem inputSet_all (hind : independent = false) :
    inputSet field reducers targets independent (reducers.size + targets.size) =
      Elimination.vecs field reducers ∪ Elimination.vecs field targets := by
  ext v
  simp only [inputSet, Elimination.vecs, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, hind,
    or_true, and_true]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < reducers.size
    · left; exact ⟨reducers[i]!, get_mem _ _ h, by simp [inputRow, h]⟩
    · right
      exact ⟨targets[i - reducers.size]!, get_mem _ _ (by omega), by simp [inputRow, h]⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := mem_get hr
      exact ⟨i, by omega, by simp [inputRow, hi]⟩
    · obtain ⟨k, hk, rfl⟩ := mem_get hr
      exact ⟨reducers.size + k, by omega, by simp [inputRow]⟩

private theorem echelon_spec (hind : independent = false)
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (hcore : Core field columns reducers targets independent (reducers.size + targets.size) slots
      pivots nativePivots remainders rank) :
    EchelonSpec field columns reducers targets ⟨orderedPivots columns slots pivots, rank, #[]⟩ := by
  have hperm := ordered_perm hcore.table hcore.native_size hcore.native
  have hle := hcore.rank_le
  have hmem : ∀ q, q ∈ orderedPivots columns slots pivots → ∃ i < pivots.size, pivots[i]! = q :=
    fun q hq => mem_get (Array.mem_toList_iff.mp (hperm.mem_iff.mp (Array.mem_toList_iff.mpr hq)))
  have hin : ∀ i < pivots.size, pivots[i]! ∈ orderedPivots columns slots pivots := fun i hi =>
    Array.mem_toList_iff.mp (hperm.mem_iff.mpr (Array.mem_toList_iff.mpr (get_mem pivots i hi)))
  have hrow : ∀ i < pivots.size, pivots[i]!.row = nativeRow nativePivots[i]! :=
    fun i hi => (hcore.native i hi).symm
  have hsize := hcore.native_size
  obtain ⟨hfilt1, hfilt2⟩ := filter_target pivots rank hle hcore.from_target
  obtain ⟨origin, horigin⟩ := hcore.created
  refine {
    sorted := ordered_sorted hcore.table hcore.native_size hcore.native
    valid := ?_
    monic := ?_
    rank := ?_
    trace := rfl
    reducer_span := ?_
    span := ?_
    reducer_lead := ?_
    reduced := ?_
    created := ?_ }
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := hmem q hq
    rw [hrow i hi]; exact hcore.table.valid i (by omega)
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := hmem q hq
    rw [hrow i hi]; exact hcore.table.monic i (by omega)
  · show rank = _
    rw [(hperm.filter _).length_eq, hfilt2]
    simp
  · have := pivotVecs_eq field columns reducers targets independent slots pivots nativePivots
      remainders rank hcore false
    simp only [Bool.false_eq_true, ite_false] at this
    show Submodule.span _ (pivotVecs field (orderedPivots columns slots pivots) false) = _
    rw [this]
    exact hcore.reducer_span (by omega)
  · have := pivotVecs_eq field columns reducers targets independent slots pivots nativePivots
      remainders rank hcore true
    simp only [ite_true] at this
    show Submodule.span _ (_ ∪ pivotVecs field (orderedPivots columns slots pivots) true) = _
    rw [this, Submodule.span_union, ← hcore.reducer_span (by omega), ← Submodule.span_union,
      pivotSet, pivotSet, ← Set.image_union, Set.Ico_union_Ico_eq_Ico (Nat.zero_le _) hle]
    change Submodule.span _ (pivotSet field pivots 0 pivots.size) = _
    rw [hcore.span, inputSet_all field reducers targets independent hind]
  · intro r hr hpos
    obtain ⟨i, hi, rfl⟩ := mem_get hr
    obtain ⟨hs, hsr⟩ := hcore.reducer_lead i hi (by omega) hpos
    have hv := hvalid i (by omega)
    simp only [inputRow, hi, ite_true] at hv
    have hc : lead reducers[i]! < columns := hv.column_lt 0 hpos
    obtain ⟨h1, h2⟩ := hcore.table.lead_slot _ hc hs
    refine ⟨pivots[slot slots (lead reducers[i]!) - 1]!, hin _ (by omega), ?_, ?_⟩
    · rw [hcore.from_target _ (by omega)]; simp; omega
    · rw [hrow _ (by omega)]; exact h2
  · intro q hq hft q' hq' hft'
    obtain ⟨i, hi, rfl⟩ := hmem q hq
    obtain ⟨j, hj, rfl⟩ := hmem q' hq'
    rw [hcore.from_target i hi] at hft
    rw [hcore.from_target j hj] at hft'
    simp at hft hft'
    exact (horigin i hft hi).2.2.2.2.2 j (by omega)
  · refine ⟨(List.range' rank (pivots.size - rank)).map (pivots[·]!), fun i => origin (rank + i),
      ?_, ?_, ?_⟩
    · rw [← hfilt1]
      exact (hperm.filter _).symm
    · intro i j hij hj
      simp at hj
      exact (horigin (rank + j) (by omega) (by omega)).2.1 (rank + i) (by omega) (by omega)
    · intro i hi
      have hi' : i < pivots.size - rank := by simpa using hi
      have hget : ∀ k (hk : k < ((List.range' rank (pivots.size - rank)).map (pivots[·]!)).length),
          ((List.range' rank (pivots.size - rank)).map (pivots[·]!))[k] = pivots[rank + k]! := by
        intro k hk; simp
      obtain ⟨h1, h2, h3, h4, ⟨v, hv, heq⟩, h6⟩ := horigin (rank + i) (by omega) (by omega)
      rw [hget]
      refine ⟨show origin (rank + i) < targets.size by omega, h3, h4, ⟨v, Submodule.span_mono ?_ hv, heq⟩, ?_⟩
      · apply Set.union_subset_union_right
        rintro w ⟨k, hk, rfl⟩
        simp only [Set.mem_Ico] at hk
        refine ⟨k - rank, by omega, ?_⟩
        rw [hget]
        congr 3
        omega
      · intro j hj
        rw [hget]
        exact h6 (rank + j) (by omega)

end

/-- After all input rows have been processed, the pivot-table invariant gives the elimination
contract for the pivots in leading-column order and the remainders. -/
theorem order_spec (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (independent : Bool) (slots : ByteArray) (pivots : Array Pivot)
    (nativePivots : Array Native.Scan.Pivot) (remainders : Array RemainderRow) (rank : Nat)
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (hcore : Core field columns reducers targets independent (reducers.size + targets.size) slots
      pivots nativePivots remainders rank) :
    EliminationSpec field columns reducers targets independent
      (⟨if independent then #[] else orderedPivots columns slots pivots, rank, #[]⟩, remainders) := by
  have hrem := hcore.remaining
  cases hind : independent
  · simp only [hind, Bool.false_eq_true, ite_false] at hrem
    simp only [EliminationSpec, Bool.false_eq_true, ite_false]
    exact ⟨echelon_spec field columns reducers targets independent slots pivots nativePivots
      remainders rank hind hvalid hcore, hrem⟩
  · simp only [hind, ite_true] at hrem
    obtain ⟨hsize, hk⟩ := hrem
    simp only [EliminationSpec, ite_true]
    refine ⟨by trivial, by trivial, ⟨by omega, fun k h => (hk k h).1, fun k h => (hk k h).2.1, ?_⟩⟩
    intro k h v hv c hc hbelow
    have hrank : pivots.size = rank := hcore.reducer_phase (Or.inr hind)
    rw [← hcore.reducer_span (by omega), ← hrank] at hv
    have htable := hcore.table
    have hrow : ∀ i < pivots.size, nativeRow nativePivots[i]! = pivots[i]!.row := hcore.native
    have hns := hcore.native_size
    obtain ⟨i, hi, hlead⟩ := lead_of_span field columns (fun i => pivots[i]!.row) pivots.size
      (fun i hi => hrow i hi ▸ htable.valid i (by omega))
      (fun i hi => hrow i hi ▸ htable.monic i (by omega))
      (fun i hi j hj heq => by
        have h1 := htable.slot_lead i (by omega)
        have h2 := htable.slot_lead j (by omega)
        rw [hrow i hi] at h1
        rw [hrow j hj, ← heq, h1] at h2
        omega)
      v hv c hc hbelow
    have hvi := hrow i hi ▸ htable.valid i (by omega)
    have hmi := hrow i hi ▸ htable.monic i (by omega)
    have hs := htable.slot_lead i (by omega)
    rw [hrow i hi] at hs
    subst hlead
    exact (hk k h).2.2 _ (hvi.column_lt 0 hmi.1) (by rw [hs]; omega)

/-- info: 'HexGroebnerTheory.Refines.Elimination.order_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms order_spec

end HexGroebnerTheory.Refines.Elimination
