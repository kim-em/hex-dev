/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve.Back

@[expose] public section

/-! Row-level contract of the new pivots of an F4 elimination.

`Pivots` collects what `Symbolic.solve` needs of the new target rows of an
elimination: valid monic rows with nonzero canonical multipliers, in strictly
increasing leading-column order, spanning together with the reducers the space
of reducers and targets, and with no entry in any reducer's leading column.
The target pivots of every `EchelonSpec` result satisfy it (`pivots_of_spec`);
back-substitution keeps it and makes the rows fully reduced among themselves
(`pivots_back`); and with a single target there is at most one new row, the
target minus a reducer combination up to its multiplier (`single_target`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Solve
open Hex.Groebner Rows Elimination

variable {field : PrimeField}

/-- The vectors of the row components of solver rows. -/
def rowSet (field : PrimeField) (rows : Array (SparseRow × UInt64 × Nat)) : Set (ℕ →₀ K field) :=
  {v | ∃ x ∈ rows, v = rowVec field x.1}

/-- Row-level contract of the new target rows of an F4 elimination. -/
structure Pivots (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (rows : Array (SparseRow × UInt64 × Nat)) : Prop where
  valid : ∀ x ∈ rows, RowValid field columns x.1
  monic : ∀ x ∈ rows, Monic field x.1
  multiplier : ∀ x ∈ rows, 0 < x.2.1.toNat ∧ x.2.1.toNat < field.modulus.toNat
  sorted : rows.toList.Pairwise fun a b => lead a.1 < lead b.1
  span : Submodule.span (K field) (vecs field reducers ∪ rowSet field rows) =
    Submodule.span (K field) (vecs field reducers ∪ vecs field targets)
  reduced : ∀ x ∈ rows, ∀ r ∈ reducers, 0 < r.size → rowVec field x.1 (lead r) = 0

/-- The target pivots of an echelon form, as `Symbolic.solve` reads them. -/
def targetRows (E : Hex.Groebner.Echelon) : Array (SparseRow × UInt64 × Nat) :=
  E.rows.filterMap fun r => if r.fromTarget then some (r.row, r.multiplier, r.sugar) else none

/-- Back-substituted rows, as `Symbolic.interreduce` returns them. -/
def backRows (rows : Array (SparseRow × UInt64 × Nat)) (E : Hex.Groebner.Echelon) :
    Array (SparseRow × UInt64 × Nat) :=
  (rows.zip E.rows).map fun x => (x.2.row, x.1.2.1, x.2.sugar)

theorem filterMap_ite {α β : Type} (p : α → Bool) (g : α → β) (l : List α) :
    l.filterMap (fun r => if p r then some (g r) else none) = (l.filter p).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

theorem mem_targetRows {E : Hex.Groebner.Echelon} {x : SparseRow × UInt64 × Nat} :
    x ∈ targetRows E ↔ ∃ q ∈ E.rows, q.fromTarget = true ∧ x = (q.row, q.multiplier, q.sugar) := by
  rw [targetRows, ← Array.mem_toList_iff, Array.toList_filterMap, filterMap_ite]
  simp only [List.mem_map, List.mem_filter, Array.mem_toList_iff]
  constructor
  · rintro ⟨q, ⟨hq, hft⟩, rfl⟩; exact ⟨q, hq, hft, rfl⟩
  · rintro ⟨q, hq, hft, rfl⟩; exact ⟨q, ⟨hq, hft⟩, rfl⟩

/-- The target pivots of every echelon form satisfy the row-level contract. -/
theorem pivots_of_spec {columns : Nat} {reducers targets : Array SparseRow}
    {E : Hex.Groebner.Echelon} (hE : EchelonSpec field columns reducers targets E) :
    Pivots field columns reducers targets (targetRows E) where
  valid x hx := by
    obtain ⟨q, hq, -, rfl⟩ := mem_targetRows.mp hx; exact hE.valid q hq
  monic x hx := by
    obtain ⟨q, hq, -, rfl⟩ := mem_targetRows.mp hx; exact hE.monic q hq
  multiplier x hx := by
    obtain ⟨q, hq, hft, rfl⟩ := mem_targetRows.mp hx
    obtain ⟨order, origin, hperm, -, hcr⟩ := hE.created
    have hmem : q ∈ order := hperm.mem_iff.mpr (List.mem_filter.mpr ⟨by simpa using hq, by simpa using hft⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨(hcr i hi).2.1, (hcr i hi).2.2.1⟩
  sorted := by
    rw [targetRows, Array.toList_filterMap, filterMap_ite, List.pairwise_map]
    exact List.Pairwise.filter _ hE.sorted
  span := by
    rw [← hE.span]
    congr 2
    ext v
    simp only [rowSet, pivotVecs, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hft, rfl⟩ := mem_targetRows.mp hx
      exact ⟨q, hq, hft, rfl⟩
    · rintro ⟨q, hq, hft, rfl⟩
      exact ⟨_, mem_targetRows.mpr ⟨q, hq, hft, rfl⟩, rfl⟩
  reduced x hx := by
    obtain ⟨q, hq, hft, rfl⟩ := mem_targetRows.mp hx
    exact hE.zero_at_reducer_lead q hq hft

/-- Vectors vanishing at a column. -/
theorem mem_ker_lapply (c : Nat) (w : ℕ →₀ K field) :
    w ∈ LinearMap.ker (Finsupp.lapply (R := K field) c) ↔ w c = 0 := by
  simp [Finsupp.lapply_apply]

theorem backRows_size (rows : Array (SparseRow × UInt64 × Nat)) {E : Hex.Groebner.Echelon}
    (hsize : E.rows.size = rows.size) : (backRows rows E).size = rows.size := by
  simp [backRows, hsize]

theorem backRows_get (rows : Array (SparseRow × UInt64 × Nat)) {E : Hex.Groebner.Echelon}
    (hsize : E.rows.size = rows.size) {i : Nat} (hi : i < (backRows rows E).size) :
    (backRows rows E)[i] = ((E.rows[i]'(by rw [backRows_size rows hsize] at hi; omega)).row,
      (rows[i]'(by rw [backRows_size rows hsize] at hi; omega)).2.1,
      (E.rows[i]'(by rw [backRows_size rows hsize] at hi; omega)).sugar) := by
  simp [backRows]

theorem mem_backRows (rows : Array (SparseRow × UInt64 × Nat)) {E : Hex.Groebner.Echelon}
    (hsize : E.rows.size = rows.size) {x : SparseRow × UInt64 × Nat} :
    x ∈ backRows rows E ↔ ∃ i, ∃ hi : i < rows.size,
      x = ((E.rows[i]'(by omega)).row, rows[i].2.1, (E.rows[i]'(by omega)).sugar) := by
  rw [Array.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [backRows_size rows hsize] at hi; exact hi, backRows_get rows hsize hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [backRows_size rows hsize]; exact hi, backRows_get rows hsize _⟩

/-- Back-substitution keeps the row-level contract and makes the rows fully
reduced among themselves. -/
theorem pivots_back {columns : Nat} {reducers targets : Array SparseRow}
    {rows : Array (SparseRow × UInt64 × Nat)} (hP : Pivots field columns reducers targets rows)
    {E : Hex.Groebner.Echelon} (hE : EchelonSpec field columns #[] (rows.reverse.map (·.1)) E)
    (hsize : E.rows.size = rows.size) :
    Pivots field columns reducers targets (backRows rows E) ∧
      ∀ x ∈ backRows rows E, ∀ y ∈ backRows rows E, lead x.1 ≠ lead y.1 →
        rowVec field x.1 (lead y.1) = 0 := by
  have hmem := fun x => mem_backRows (x := x) rows hsize
  have hft := fromTarget_of_empty hE
  -- The back-substituted rows span the space of the input rows.
  have hspan : Submodule.span (K field) (rowSet field (backRows rows E)) =
      Submodule.span (K field) (rowSet field rows) := by
    have h := hE.span
    have he : vecs field #[] = ∅ := by ext v; simp [vecs]
    rw [he, Set.empty_union, Set.empty_union] at h
    have h1 : rowSet field (backRows rows E) = pivotVecs field E.rows true := by
      ext v
      simp only [rowSet, pivotVecs, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (hmem _).mp hx
        exact ⟨_, Array.getElem_mem _, hft _ (Array.getElem_mem _), rfl⟩
      · rintro ⟨q, hq, -, rfl⟩
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hq
        exact ⟨_, (hmem _).mpr ⟨i, by omega, rfl⟩, rfl⟩
    have h2 : vecs field (rows.reverse.map (·.1)) = rowSet field rows := by
      ext v
      simp [vecs, rowSet, eq_comm]
    rw [h1, h, h2]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (hmem _).mp hx
    exact hE.valid _ (Array.getElem_mem _)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (hmem _).mp hx
    exact hE.monic _ (Array.getElem_mem _)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (hmem _).mp hx
    exact hP.multiplier rows[i] (Array.getElem_mem _)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Array.length_toList] at hi hj
    have hb := backRows_size rows hsize
    simp only [Array.getElem_toList, backRows_get rows hsize]
    have := List.pairwise_iff_getElem.mp hE.sorted i j (by simp; omega) (by simp; omega) hij
    simpa using this
  · rw [Submodule.span_union, hspan, ← Submodule.span_union, hP.span]
  · intro x hx r hr hpos
    have hx' : rowVec field x.1 ∈ Submodule.span (K field) (rowSet field rows) :=
      hspan ▸ Submodule.subset_span ⟨x, hx, rfl⟩
    refine (mem_ker_lapply (field := field) (lead r) _).mp ((Submodule.span_le.mpr ?_) hx')
    rintro w ⟨y, hy, rfl⟩
    exact (mem_ker_lapply (lead r) _).mpr (hP.reduced y hy r hr hpos)
  · intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := (hmem _).mp hx
    obtain ⟨j, hj, rfl⟩ := (hmem _).mp hy
    have hts : (rows.reverse.map (·.1)).size = rows.size := by simp
    refine back_reduced hE (by rw [hsize, hts]) ?_ ?_ _ (Array.getElem_mem _) _ (Array.getElem_mem _) hne
    · intro k hk
      simp only [Array.getElem_map, Array.getElem_reverse]
      exact ⟨hP.valid _ (Array.getElem_mem _), (hP.monic _ (Array.getElem_mem _)).1⟩
    · intro a b hab hb
      simp only [Array.size_map, Array.size_reverse] at hb
      simp only [Array.getElem_map, Array.getElem_reverse]
      have := List.pairwise_iff_getElem.mp hP.sorted (rows.size - 1 - b) (rows.size - 1 - a)
        (by simp; omega) (by simp; omega) (by omega)
      simpa using this

/-- With a single target there is at most one new row, and it is the target
minus a reducer combination, scaled by its multiplier. -/
theorem single_target {columns : Nat} {reducers targets : Array SparseRow}
    {E : Hex.Groebner.Echelon} (hE : EchelonSpec field columns reducers targets E)
    (h1 : targets.size = 1) :
    (targetRows E).size ≤ 1 ∧ ∀ x ∈ targetRows E, ∃ v ∈ Submodule.span (K field) (vecs field reducers),
      rowVec field x.1 = ((x.2.1.toNat : ℕ) : K field) • (rowVec field targets[0]! - v) := by
  obtain ⟨order, origin, hperm, hmono, hcr⟩ := hE.created
  have hlen : order.length ≤ 1 := by
    by_contra hl
    have := hmono 0 1 (by omega) (by omega)
    have := (hcr 1 (by omega)).1
    omega
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← Array.length_toList, targetRows, Array.toList_filterMap, filterMap_ite, List.length_map,
      ← hperm.length_eq]
    exact hlen
  · obtain ⟨q, hq, hft, rfl⟩ := mem_targetRows.mp hx
    have hmem : q ∈ order :=
      hperm.mem_iff.mpr (List.mem_filter.mpr ⟨by simpa using hq, by simpa using hft⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hi0 : i = 0 := by omega
    subst hi0
    obtain ⟨ho, -, -, ⟨v, hv, heq⟩, -⟩ := hcr 0 hi
    have ho0 : origin 0 = 0 := by omega
    rw [ho0] at heq
    refine ⟨v, ?_, heq⟩
    have : vecs field reducers ∪ {w | ∃ j, ∃ hj : j < 0, w = rowVec field (order[j]'(by omega)).row} =
        vecs field reducers := by
      ext w; simp
    rwa [this] at hv

end HexGroebnerTheory.Refines.Solve
