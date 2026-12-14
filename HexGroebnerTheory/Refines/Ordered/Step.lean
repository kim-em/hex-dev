/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.BandSpec
public import HexGroebnerTheory.Refines.Ordered.Pack

@[expose] public section

/-! The contract of one call of `Native.Signature.stepCore`, and the states of
its row loop.

Over the vectors `vec j` of the rows and `V q`, the span of the rows before
`q`: every pivot of row `q` is canonical, monic, leads at or after the row's
leading column, and is a nonzero multiple of `vec q` less a member of `V q`;
every other row is a duplicate or lies in `V q`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

/-- The arguments of one call of ordered elimination. -/
structure Call where
  p : Nat
  columns : Nat
  rows : Array ByteArray
  values : Array ByteArray
  modes : ByteArray
  start : Nat
  pivots : Array ByteArray
  pivotVs : Array ByteArray
  slots : ByteArray

namespace Call
variable (C : Call)

/-- The residue width. -/
abbrev w : Nat := width C.p

/-- The vector of row `j`. -/
def vec (j : Nat) : ℕ →₀ ZMod C.p := packedVec C.p C.w C.rows[j]! C.values[j]!

/-- The span of the rows before `q`. -/
def V (q : Nat) : Submodule (ZMod C.p) (ℕ →₀ ZMod C.p) :=
  Submodule.span (ZMod C.p) {v | ∃ j < q, v = C.vec j}

/-- The leading column of row `j`. -/
def head (j : Nat) : Nat := col C.rows[j]! 0

/-- A pivot of row `q`. -/
structure Pivot (q : Nat) (cs vs : ByteArray) : Prop where
  canon : Canon C.p C.w C.columns cs vs
  pos : 0 < cs.size / 4
  monic : val C.w vs 0 = 1
  head_le : C.head q ≤ col cs 0
  row : 0 < C.rows[q]!.size / 4
  /-- A duplicate row is installed unreduced. -/
  dup : C.modes[q]! = Signature.duplicateMode →
    ∃ c : ZMod C.p, c ≠ 0 ∧ packedVec C.p C.w cs vs = c • C.vec q
  vec : ∃ c : ZMod C.p, c ≠ 0 ∧ packedVec C.p C.w cs vs - c • C.vec q ∈ C.V q

end Call

/-- Whether a row outcome contributes a pivot. -/
def isPivot (k : UInt8) : Bool := k == Signature.installedKind || k == Signature.reducedKind

/-- The number of pivot outcomes before position `n`. -/
def rank (ks : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => rank ks n + if isPivot ks[n]! then 1 else 0

namespace Call
variable (C : Call)

/-- The contract of a successful call. -/
structure Spec (s : Signature.Step) : Prop where
  table : Table C.p C.w C.columns C.pivots C.pivotVs C.slots
  start_le : C.start ≤ s.next
  next_le : s.next ≤ C.rows.size
  kinds_size : s.kinds.size = s.next - C.start
  count : s.columns.size = rank s.kinds (s.next - C.start)
  values_size : s.values.size = s.columns.size
  pivot : ∀ j < s.next - C.start, isPivot s.kinds[j]! = true →
    C.Pivot (C.start + j) s.columns[rank s.kinds j]! s.values[rank s.kinds j]!
  rest : ∀ j < s.next - C.start, isPivot s.kinds[j]! = false →
    C.modes[C.start + j]! ≠ Signature.duplicateMode → C.vec (C.start + j) ∈ C.V (C.start + j)
  free : ∀ i < s.columns.size, slotAt C.slots (col s.columns[i]! 0) = 0
  distinct : ∀ i < s.columns.size, ∀ i' < s.columns.size, i ≠ i' →
    col s.columns[i]! 0 ≠ col s.columns[i']! 0

/-- The row loop before row `q`: the pivot table extends the input table, every
pivot lies in `V q`, and the outcomes of rows `start ≤ j < q` are recorded,
later outcomes still zero. -/
structure Main (q : Nat) (ps pvs : Array ByteArray) (sl ks : ByteArray) : Prop where
  start_le : C.start ≤ q
  le : q ≤ C.rows.size
  table : Table C.p C.w C.columns ps pvs sl
  keep : ∀ i < C.pivots.size, ps[i]! = C.pivots[i]! ∧ pvs[i]! = C.pivotVs[i]!
  span : ∀ i < ps.size, packedVec C.p C.w ps[i]! pvs[i]! ∈ C.V q
  size : ks.size = C.rows.size - C.start
  count : ps.size = C.pivots.size + rank ks (q - C.start)
  pivot : ∀ j < q - C.start, isPivot ks[j]! = true →
    C.Pivot (C.start + j) ps[C.pivots.size + rank ks j]! pvs[C.pivots.size + rank ks j]!
  rest : ∀ j < q - C.start, isPivot ks[j]! = false →
    C.modes[C.start + j]! ≠ Signature.duplicateMode → C.vec (C.start + j) ∈ C.V (C.start + j)
  later : ∀ j : Nat, q - C.start ≤ j → ks[j]! = 0

/-! Spans of rows. -/

theorem V_mono {q q' : Nat} (h : q ≤ q') : C.V q ≤ C.V q' :=
  Submodule.span_mono fun _ ⟨j, hj, he⟩ => ⟨j, by omega, he⟩

theorem vec_mem (j : Nat) : C.vec j ∈ C.V (j + 1) :=
  Submodule.subset_span ⟨j, Nat.lt_succ_self j, rfl⟩

theorem V_zero : C.V 0 = ⊥ := by
  unfold V
  convert Submodule.span_empty
  exact ⟨fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _), fun h => h.elim⟩

end Call

/-! Counting pivot outcomes. -/

theorem rank_congr {ks ks' : ByteArray} {n : Nat} (h : ∀ j < n, ks[j]! = ks'[j]!) :
    rank ks n = rank ks' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rank, ih fun j hj => h j (by omega), h n (by omega)]

theorem rank_le_of_le {ks : ByteArray} {m n : Nat} (h : m ≤ n) : rank ks m ≤ rank ks n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · exact le_trans (ih (by omega)) (by simp only [rank]; omega)
    · rw [h']

/-- Positions without a pivot outcome do not count. -/
theorem rank_skip {ks : ByteArray} {m n : Nat} (hmn : m ≤ n)
    (h : ∀ j, m ≤ j → j < n → isPivot ks[j]! = false) : rank ks n = rank ks m := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hmn) with h' | h'
    · simp only [rank, h n (by omega) (by omega), ite_false, Bool.false_eq_true, Nat.add_zero]
      exact ih (by omega) fun j h1 h2 => h j h1 (by omega)
    · rw [h']

theorem rank_succ_pivot {ks : ByteArray} {n : Nat} (h : isPivot ks[n]! = true) :
    rank ks (n + 1) = rank ks n + 1 := by
  simp [rank, h]

theorem rank_lt {ks : ByteArray} {j n : Nat} (hj : j < n) (h : isPivot ks[j]! = true) :
    rank ks j < rank ks n :=
  lt_of_lt_of_le (by rw [rank_succ_pivot h]; omega) (rank_le_of_le hj)

end HexGroebnerTheory.Refines.Ordered
