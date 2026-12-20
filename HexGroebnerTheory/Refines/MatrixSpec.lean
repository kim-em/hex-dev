/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixRows
public import HexGroebner.Matrix

@[expose] public section

/-! The semantic contract of the sparse elimination kernel.

`EliminationSpec` states what a successful elimination returns, in terms of
the row vectors of `Rows.rowVec` over `K = ZMod p`:

* F4 elimination (`independent = false`): the returned pivots are valid monic
  rows in strictly increasing leading-column order; the pivots built from
  targets (`fromTarget`) together with the reducers span the space of reducers
  and targets; the reducer pivots span the reducer space and cover the leading
  column of every nonzero reducer; target pivots have no entry in any reducer
  pivot's leading column; and, in creation order, each target pivot is
  `multiplier • (target - v)` for some `v` in the span of the reducers and the
  earlier target pivots, with no entry in the leading column of an earlier one.
* Triangular solve (`independent = true`): one remainder per target, in
  order, equal to the target minus a combination of reducers, with no entry
  in the leading column of any nonzero vector of the reducer span. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Rows

variable (field : PrimeField)

/-- The vectors of an array of rows. -/
def vecs (rows : Array SparseRow) : Set (ℕ →₀ K field) := {v | ∃ r ∈ rows, v = rowVec field r}

/-- The vectors of the pivots with the given `fromTarget` flag. -/
def pivotVecs (rows : Array Pivot) (fromTarget : Bool) : Set (ℕ →₀ K field) :=
  {v | ∃ q ∈ rows, q.fromTarget = fromTarget ∧ v = rowVec field q.row}

/-- Contract of F4 elimination of `targets` by `reducers`. -/
structure EchelonSpec (columns : Nat) (reducers targets : Array SparseRow) (E : Echelon) : Prop where
  /-- Pivots are returned in strictly increasing leading-column order. -/
  sorted : E.rows.toList.Pairwise fun a b => lead a.row < lead b.row
  valid : ∀ q ∈ E.rows, RowValid field columns q.row
  monic : ∀ q ∈ E.rows, Monic field q.row
  rank : E.reducerRank = (E.rows.toList.filter fun q => !q.fromTarget).length
  trace : E.trace = #[]
  /-- The reducer pivots span the reducer space. -/
  reducer_span : Submodule.span (K field) (pivotVecs field E.rows false) =
    Submodule.span (K field) (vecs field reducers)
  /-- Row-space preservation. -/
  span : Submodule.span (K field) (vecs field reducers ∪ pivotVecs field E.rows true) =
    Submodule.span (K field) (vecs field reducers ∪ vecs field targets)
  /-- Every nonzero reducer's leading column is a reducer pivot's. -/
  reducer_lead : ∀ r ∈ reducers, 0 < r.size → ∃ q ∈ E.rows, q.fromTarget = false ∧ lead q.row = lead r
  /-- Target pivots have no entry in any reducer pivot's leading column. -/
  reduced : ∀ q ∈ E.rows, q.fromTarget = true → ∀ q' ∈ E.rows, q'.fromTarget = false →
    rowVec field q.row (lead q'.row) = 0
  /-- Target pivots listed in an order of creation, each attributed to a target index
  (`origin`, strictly increasing): pivot `i` is `multiplier • (target - v)` with `v` in the
  span of the reducers and the earlier target pivots, and has no entry in the leading
  column of an earlier one. The attribution is a witness, not necessarily the kernel's:
  when two targets are proportional modulo earlier pivots, either may be named. -/
  created : ∃ (order : List Pivot) (origin : ℕ → ℕ),
    order.Perm (E.rows.toList.filter (·.fromTarget)) ∧
    (∀ i j, i < j → j < order.length → origin i < origin j) ∧
    ∀ i (hi : i < order.length), origin i < targets.size ∧
      0 < order[i].multiplier.toNat ∧ order[i].multiplier.toNat < field.modulus.toNat ∧
      (∃ v ∈ Submodule.span (K field)
          (vecs field reducers ∪ {w | ∃ j, ∃ hj : j < i, w = rowVec field (order[j]'(by omega)).row}),
        rowVec field order[i].row =
          ((order[i].multiplier.toNat : ℕ) : K field) • (rowVec field targets[origin i]! - v)) ∧
      ∀ j (hj : j < i), rowVec field order[i].row (lead (order[j]'(by omega)).row) = 0

namespace EchelonSpec
variable {field} {columns : Nat} {reducers targets : Array SparseRow} {E : Echelon}

/-- Distinct pivots have distinct leading columns. -/
theorem lead_inj (h : EchelonSpec field columns reducers targets E) {q q' : Pivot}
    (hq : q ∈ E.rows) (hq' : q' ∈ E.rows) (heq : lead q.row = lead q'.row) : q = q' := by
  by_contra hne
  have hp : E.rows.toList.Pairwise fun a b => lead a.row ≠ lead b.row :=
    h.sorted.imp fun hab => Nat.ne_of_lt hab
  have : Std.Symm fun a b : Pivot => lead a.row ≠ lead b.row := ⟨fun _ _ hab => Ne.symm hab⟩
  exact List.Pairwise.forall hp
    (Array.mem_toList_iff.mpr hq) (Array.mem_toList_iff.mpr hq') hne heq

/-- Target pivots have leading columns distinct from every nonzero reducer's. -/
theorem lead_ne_reducer (h : EchelonSpec field columns reducers targets E) :
    ∀ q ∈ E.rows, q.fromTarget = true → ∀ r ∈ reducers, 0 < r.size → lead q.row ≠ lead r := by
  intro q hq hft r hr hpos heq
  obtain ⟨q', hq', hft', hl⟩ := h.reducer_lead r hr hpos
  have := h.lead_inj hq hq' (heq.trans hl.symm)
  subst this
  simp_all

/-- Target pivots have no entry in the leading column of any nonzero reducer. -/
theorem zero_at_reducer_lead (h : EchelonSpec field columns reducers targets E) :
    ∀ q ∈ E.rows, q.fromTarget = true → ∀ r ∈ reducers, 0 < r.size →
      rowVec field q.row (lead r) = 0 := by
  intro q hq hft r hr hpos
  obtain ⟨q', hq', hft', hl⟩ := h.reducer_lead r hr hpos
  rw [← hl]
  exact h.reduced q hq hft q' hq' hft'

end EchelonSpec

/-- Contract of the independent triangular solve of `targets` by `reducers`. -/
structure RemainderSpec (columns : Nat) (reducers targets : Array SparseRow)
    (rs : Array RemainderRow) : Prop where
  size : rs.size = targets.size
  valid : ∀ k < rs.size, RowValid field columns rs[k]!.row
  /-- Remainder `k` is target `k` minus a combination of reducers. -/
  vec : ∀ k < rs.size, ∃ v ∈ Submodule.span (K field) (vecs field reducers),
    rowVec field rs[k]!.row = rowVec field targets[k]! - v
  /-- Remainders have no entry in the leading (smallest) column of any nonzero
  vector of the reducer span. -/
  reduced : ∀ k < rs.size, ∀ v ∈ Submodule.span (K field) (vecs field reducers), ∀ c, v c ≠ 0 →
    (∀ j < c, v j = 0) → rowVec field rs[k]!.row c = 0

namespace RemainderSpec
variable {field} {columns : Nat} {reducers targets : Array SparseRow} {rs : Array RemainderRow}

/-- Remainders have no entry in the leading column of any nonzero valid reducer. -/
theorem zero_at_reducer_lead (h : RemainderSpec field columns reducers targets rs) :
    ∀ k < rs.size, ∀ r ∈ reducers, RowValid field columns r → 0 < r.size →
      rowVec field rs[k]!.row (lead r) = 0 := by
  intro k hk r hr hv hpos
  apply h.reduced k hk (rowVec field r) (Submodule.subset_span ⟨r, hr, rfl⟩)
  · rw [show lead r = column r 0 from rfl, rowVec_apply_column field columns r hv 0 hpos]
    have hp := hv.coeff_pos 0 hpos
    have hlt := hv.coeff_lt 0 hpos
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd hp hdvd) (Nat.not_le_of_lt hlt)
  · exact rowVec_apply_lt_lead field columns r hv

end RemainderSpec

/-- The semantic contract of a successful elimination. -/
def EliminationSpec (columns : Nat) (reducers targets : Array SparseRow) (independent : Bool)
    (result : Echelon × Array RemainderRow) : Prop :=
  if independent then
    result.1.rows = #[] ∧ result.1.trace = #[] ∧ RemainderSpec field columns reducers targets result.2
  else EchelonSpec field columns reducers targets result.1 ∧ result.2 = #[]

end HexGroebnerTheory.Refines.Elimination
