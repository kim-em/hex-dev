/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.EliminationKernel
import all HexGroebner.Elimination
import all HexGroebner.EliminationWorkProof
import all HexGroebner.EliminationScanProof
import all HexGroebner.EliminationInputProof
import all HexGroebner.EliminationOrderProof
public import HexGroebner.EliminationDispatchProof
public import HexGroebnerTheory.Refines.Matrix
import all HexGroebnerTheory.Refines.MatrixInstall
import all HexGroebnerTheory.Refines.MatrixGather
import all HexGroebnerTheory.Refines.MatrixPhaseInput
import all HexGroebnerTheory.Refines.MatrixPhaseGather
import HexGroebnerTheory.Refines.MatrixOrder
public import HexGroebnerTheory.Refines.MatrixCore
public import Std.Do
meta import Std.Tactic.Do

/-! Correctness of the elimination dispatch.

`Elimination.run` without provenance either runs the native kernels or, with
`native := false`, the scalar Lean loop of `eliminate`. The native route equals the
portable reference eliminator (`Elimination.run_spec`), whose contract is
`reference_spec`. For the scalar loop, `scalar_triple` runs the invariant proof
of the reference directly on the scalar row loop, scan and gather: the scan keeps
`ScanInv` and the gather keeps `GatherInv` from the Refines matrix modules, and
the row loop keeps `Core`.

`dispatch_spec` combines both routes. `eliminateWith_spec` and `reduceRowsWith_spec`
lift it to the public entry points. `targetRows_mem` and `remainderRows_get` restate
the results in the shapes `Symbolic.solve` reads. `EliminationSpec` says nothing
about the sugar values that are returned. -/

public section

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Rows Std.Do

private theorem validFrom (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) :
    ∀ k cursor s s', reducers.size + targets.size - cursor = k →
      (Matrix.validateFrom field limits columns reducers targets cursor).run s = (.ok (), s') →
      ∀ i, cursor ≤ i → i < reducers.size + targets.size →
        RowValid field columns (inputRow reducers targets i) := by
  intro k
  induction k with
  | zero => intro cursor s s' hk _ i hi hlt; omega
  | succ k ih =>
    intro cursor s s' hk h i hi hlt
    have hc : cursor < reducers.size + targets.size := by omega
    cases hv : (Matrix.validate field limits columns cursor
      (if cursor < reducers.size then reducers[cursor]! else targets[cursor-reducers.size]!)).run s with
    | mk r s1 =>
      cases r with
      | error e =>
        rw [Matrix.validateFrom_error field limits columns reducers targets cursor s s1 e hc hv] at h
        cases h
      | ok u =>
        cases u
        rw [Matrix.validateFrom_ok field limits columns reducers targets cursor s s1 hc hv] at h
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · have := validate_valid field limits columns _ _ s s1 hv
          simpa [inputRow] using this
        · exact ih (cursor + 1) s1 s' (by omega) h i hi hlt

/-! The row-loop invariant. -/

/-- Scan descriptors of the pivots, as the native kernels would hold them. -/
def scanPivots (pivots : Array Pivot) : Array Native.Scan.Pivot :=
  pivots.map fun q => ⟨q.row.columns, q.row.coefficients, q.sugar⟩

/-- Invariant of the scalar row loop after `n` input rows. -/
structure RowLoop (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (independent : Bool) (n : Nat) (dense slots : ByteArray) (pivots : Array Pivot)
    (trace : Array RowOp) (remainders : Array RemainderRow) (rank : Nat) : Prop where
  trace : trace = #[]
  size : dense.size = columns * field.width.bytes
  zero : ∀ j < columns, cell field dense j = 0
  core : Core field columns reducers targets independent n slots pivots (scanPivots pivots) remainders rank

theorem outer_start (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (independent : Bool) (hbound : reducers.size + targets.size ≤ 4294967295) :
    RowLoop field columns reducers targets independent 0 (Matrix.zeros (columns * field.width.bytes))
      (Matrix.zeros (columns * 4)) #[] #[] #[] 0 where
  trace := rfl
  size := Matrix.zeros_size _
  zero := fun j _ => by simp [cell, MatrixBytes.read_zeros]
  core := by simpa [scanPivots] using core_empty field columns reducers targets independent hbound

private theorem ordered_eq (columns : Nat) (slots : ByteArray) (pivots : Array Pivot) :
    Hex.Groebner.orderedPivots columns slots pivots = orderedPivots columns slots pivots := by
  unfold Hex.Groebner.orderedPivots orderedPivots
  congr 1
  funext ordered column
  by_cases h : (Packed.read .u32 slots column).toNat = 0 <;> simp [h]

theorem outer_finish (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (independent : Bool) (dense slots : ByteArray) (pivots : Array Pivot)
    (trace : Array RowOp) (remainders : Array RemainderRow) (rank : Nat)
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (h : RowLoop field columns reducers targets independent (reducers.size + targets.size) dense slots
      pivots trace remainders rank) :
    EliminationSpec field columns reducers targets independent
      (⟨if independent then #[] else orderedPivots columns slots pivots, rank, trace⟩, remainders) := by
  rw [h.trace]
  exact order_spec field columns reducers targets independent slots pivots _ remainders rank
    hvalid h.core

/-! Scan and gather loop invariants. -/

/-- The span of the current pivots. -/
abbrev pivotSpan (field : PrimeField) (pivots : Array Pivot) : Submodule (K field) (ℕ →₀ K field) :=
  Submodule.span (K field) (pivotSet field pivots 0 pivots.size)

/-- The scalar scan state at a column, as an idle native scan state. -/
private def emb (sc : Scan) (col : Nat) : Native.Scan.State :=
  { dense := sc.dense, column := col, last := sc.last, chargedUntil := 0,
    leading := match sc.leading with | none => 0 | some c => c + 1 }

/-- Invariant of the scalar scan loop over the columns from `first`. -/
private def ScanLoop (field : PrimeField) (columns : Nat) (slots : ByteArray) (pivots : Array Pivot)
    (t : ℕ →₀ K field) (first : Nat) (pre suf : List Nat) (sc : Scan) : Prop :=
  sc.node = none ∧ sc.trace = #[] ∧
  (ScanInv field columns slots (scanPivots pivots) (pivotSpan field pivots) t (emb sc (first + pre.length)) ∨
    (suf = [] ∧ ∃ c, ScanInv field columns slots (scanPivots pivots) (pivotSpan field pivots) t (emb sc c) ∧
      sc.last < c))

/-- Invariant of the scalar gather loop of the reduced accumulator of `sc`, scaled by `f`. -/
private def GatherLoop (field : PrimeField) (columns : Nat) (sc : Scan) (f : UInt64) (pre : List Nat)
    (dense : ByteArray) (out : SparseRow) : Prop :=
  sc.last < columns ∧ columns ≤ 4294967295 ∧ 0 < f.toNat ∧ f.toNat < field.modulus.toNat ∧
    (∀ j < columns, cell field sc.dense j < field.modulus.toNat) ∧
    (∀ j < columns, sc.last < j → cell field sc.dense j = 0) ∧
    ∃ L, sc.leading = some L ∧ GatherInv field columns (cell field sc.dense) L f.toNat
      ⟨dense, out.columns, out.coefficients, L + pre.length⟩

private theorem valid_of_run (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (native : Bool) (s s' : MatrixStats) (u : Unit)
    (h : ExceptT.run (Matrix.validateRows field limits columns reducers targets native) s = (.ok u, s')) :
    ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i) := by
  intro i hi
  rw [← Matrix.validateFrom_zero field limits columns reducers targets native] at h
  cases u
  exact validFrom field limits columns reducers targets _ 0 s s' rfl h i (Nat.zero_le _) hi

/-! Cursor and row bookkeeping. -/

private theorem range_size (a b : Nat) : [a:b].size = b - a := by
  simp [Std.Legacy.Range.size]

private theorem cursor_eq {a b : Nat} {pref suff : List Nat} {cur : Nat}
    (h : List.range' a [a:b].size = pref ++ cur :: suff) :
    cur = a + pref.length ∧ a + pref.length < b := by
  rw [range_size] at h
  have hlen := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hlen
  have hv := congrArg (fun xs => xs[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hv
  rw [List.getElem?_range' (by omega)] at hv
  simp only [Nat.one_mul, Option.some.injEq] at hv
  omega

private theorem row_eq (reducers targets : Array SparseRow) (cur : Nat) :
    (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!) =
      inputRow reducers targets cur := by
  unfold inputRow
  by_cases h : cur < reducers.size
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

private theorem cell_read (field : PrimeField) (data : ByteArray) (j : Nat) :
    (Packed.read field.width data j).toNat = cell field data j := by
  rw [MatrixBytes.packed_read, cell, Nat.mul_comm]

private theorem scanPivots_get (pivots : Array Pivot) (i : Nat) (h : i < pivots.size) :
    (scanPivots pivots)[i]! = ⟨pivots[i]!.row.columns, pivots[i]!.row.coefficients, pivots[i]!.sugar⟩ := by
  rw [getElem!_pos (scanPivots pivots) i (by simp [scanPivots, h]), getElem!_pos pivots i h]
  simp [scanPivots]

private theorem scanPivots_size (pivots : Array Pivot) : (scanPivots pivots).size = pivots.size := by
  simp [scanPivots]

private theorem scanPivots_push (pivots : Array Pivot) (q : Pivot) :
    scanPivots (pivots.push q) = (scanPivots pivots).push ⟨q.row.columns, q.row.coefficients, q.sugar⟩ := by
  simp [scanPivots]

private theorem foldl_field {β γ : Type} (g : Scan → γ) (f : Scan → β → Scan)
    (hf : ∀ b a, g (f b a) = g b) (l : List β) (init : Scan) : g (l.foldl f init) = g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [ih, hf]

/-! The scalar scan loop. -/

private theorem scanInv_congr {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Native.Scan.Pivot} {S : Submodule (K field) (ℕ →₀ K field)} {t : ℕ →₀ K field}
    {s s' : Native.Scan.State} (h : ScanInv field columns slots pivots S t s)
    (hd : s'.dense = s.dense) (hc : s'.column = s.column) (hl : s'.last = s.last)
    (hle : s'.leading = s.leading) (hp : s'.pending = s.pending) (he : s'.entry = s.entry)
    (hf : s'.pending ≠ 0 → s'.factor = s.factor) : ScanInv field columns slots pivots S t s' := by
  obtain ⟨d, c, l, cu, le, p, e, su, f⟩ := s
  obtain ⟨d', c', l', cu', le', p', e', su', f'⟩ := s'
  simp only at hd hc hl hle hp he hf
  subst hd hc hl hle hp he
  exact ⟨h.size, h.canonical, h.last_lt, h.beyond, h.column_le, h.reduced, h.leading, h.idle,
    fun hp => by rw [hf hp]; exact h.pending hp⟩

private theorem span_mem (field : PrimeField) (pivots : Array Pivot) :
    ∀ i < (scanPivots pivots).size, rowVec field (nativeRow (scanPivots pivots)[i]!) ∈ pivotSpan field pivots := by
  intro i hi
  rw [scanPivots_size] at hi
  rw [scanPivots_get pivots i hi]
  exact Submodule.subset_span ⟨i, ⟨Nat.zero_le _, hi⟩, rfl⟩

private theorem scan_start (field : PrimeField) (columns : Nat) (reducers targets : Array SparseRow)
    (independent : Bool) (dense slots : ByteArray) (pivots : Array Pivot)
    (trace : Array RowOp) (remainders : Array RemainderRow) (rank : Nat) (cur : Nat) (pref suff : List Nat)
    (sugar : Nat) (tr : Array RowOp)
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (htr : tr = trace)
    (hsz : ¬((if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!).size ==
      0) = true) :
    ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat []
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size)
      { dense := scatterRow field.width (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!) dense,
        last := (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns ((if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).size - 1)).toNat,
        chargedUntil := (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat,
        leading := none, trace := tr, node := none, sugar := sugar } := by
  have hc := (cursor_eq (a := 0) hl)
  rw [row_eq] at hsz ⊢
  have hv := hvalid cur (by omega)
  have hpos : 0 < (inputRow reducers targets cur).size := Nat.pos_of_ne_zero (by simpa using hsz)
  refine ⟨rfl, by rw [htr, hO.trace], Or.inl ?_⟩
  have := scatter_scan field columns slots (scanPivots pivots) (pivotSpan field pivots)
    (inputRow reducers targets cur) hv hpos dense hO.size hO.zero sugar
  apply scanInv_congr this <;> simp [emb, scatterRow]

private theorem scan_break {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first cur : Nat} {pref suff : List Nat} {sc : Scan}
    (hI : ScanLoop field columns slots pivots t first pref (cur :: suff) sc)
    (hl : List.range' first [first:columns].size = pref ++ cur :: suff) (hgt : cur > sc.last) :
    ScanLoop field columns slots pivots t first (List.range' first [first:columns].size) [] sc := by
  obtain ⟨hn, ht, h | ⟨hne, _⟩⟩ := hI
  · have hc := cursor_eq hl
    exact ⟨hn, ht, Or.inr ⟨rfl, first + pref.length, h, by omega⟩⟩
  · cases hne

private theorem scan_skip {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first cur : Nat} {pref suff : List Nat} {sc : Scan}
    (hI : ScanLoop field columns slots pivots t first pref (cur :: suff) sc)
    (hl : List.range' first [first:columns].size = pref ++ cur :: suff) (hle : ¬cur > sc.last)
    (sc' : Scan) (hd : sc'.dense = sc.dense) (hlast : sc'.last = sc.last) (hn : sc'.node = sc.node)
    (ht : sc'.trace = sc.trace) (hz : cell field sc.dense cur = 0 ∨ slot slots cur = 0)
    (hlead : sc'.leading =
      if cell field sc.dense cur ≠ 0 ∧ sc.leading = none then some cur else sc.leading) :
    ScanLoop field columns slots pivots t first (pref ++ [cur]) suff sc' := by
  obtain ⟨hn0, ht0, h | ⟨hne, _⟩⟩ := hI
  swap; · cases hne
  have hc := cursor_eq hl
  rw [← hc.1] at h
  have hlast' := h.last_lt
  have hk := scanInv_skip (emb sc cur) h 0 (by simp [emb])
    (by simp [emb]; omega)
    (by
      simp only [Hex.Groebner.native_width]
      rcases hz with hz | hz
      · simp [emb, show Native.read sc.dense field.width.bytes (field.width.bytes * cur) =
          cell field sc.dense cur from rfl, hz]
      · simp [emb, show Native.read slots 4 (4 * cur) = slot slots cur from rfl, hz])
  refine ⟨hn ▸ hn0, ht ▸ ht0, Or.inl ?_⟩
  apply scanInv_congr hk
  · simp [emb, hd]
  · simp [emb]; omega
  · simp [emb, hlast]
  · simp only [emb, Hex.Groebner.native_width,
      show Native.read sc.dense field.width.bytes (field.width.bytes * cur) =
        cell field sc.dense cur from rfl, hlead]
    by_cases hc0 : cell field sc.dense cur = 0
    · simp [hc0]
    · cases hsl : sc.leading <;> simp [hc0]
  · simp [emb]
  · simp [emb]
  · simp [emb]

private theorem scan_skip_zero {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first cur : Nat} {pref suff : List Nat} {sc : Scan}
    (hI : ScanLoop field columns slots pivots t first pref (cur :: suff) sc)
    (hl : List.range' first [first:columns].size = pref ++ cur :: suff) (hle : ¬cur > sc.last)
    (ha : ¬(Packed.read field.width sc.dense cur != 0) = true) (cu : Nat) :
    ScanLoop field columns slots pivots t first (pref ++ [cur]) suff
      { dense := sc.dense, last := sc.last, chargedUntil := cu, leading := sc.leading,
        trace := sc.trace, node := sc.node, sugar := sc.sugar } := by
  have hz : cell field sc.dense cur = 0 := by
    rw [← cell_read]; simp at ha; simp [ha]
  exact scan_skip hI hl hle _ rfl rfl rfl rfl (Or.inl hz) (by simp [hz])

private theorem scan_skip_free {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first cur : Nat} {pref suff : List Nat} {sc : Scan}
    (hI : ScanLoop field columns slots pivots t first pref (cur :: suff) sc)
    (hl : List.range' first [first:columns].size = pref ++ cur :: suff) (hle : ¬cur > sc.last)
    (ha : (Packed.read field.width sc.dense cur != 0) = true)
    (hs : ¬((Packed.read Width.u32 slots cur).toNat != 0) = true)
    (hn : sc.leading.isNone = true) (cu : Nat) :
    ScanLoop field columns slots pivots t first (pref ++ [cur]) suff
      { dense := sc.dense, last := sc.last, chargedUntil := cu, leading := some cur,
        trace := sc.trace, node := sc.node, sugar := sc.sugar } := by
  have hz : cell field sc.dense cur ≠ 0 := by
    rw [← cell_read]; intro h; simp at ha; exact ha (UInt64.toNat_inj.mp (by simpa using h))
  have hs' : slot slots cur = 0 := by rw [← slot_read]; simpa using hs
  exact scan_skip hI hl hle _ rfl rfl rfl rfl (Or.inr hs') (by simp_all)

private theorem scan_skip_keep {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first cur : Nat} {pref suff : List Nat} {sc : Scan}
    (hI : ScanLoop field columns slots pivots t first pref (cur :: suff) sc)
    (hl : List.range' first [first:columns].size = pref ++ cur :: suff) (hle : ¬cur > sc.last)
    (hs : ¬((Packed.read Width.u32 slots cur).toNat != 0) = true)
    (hn : ¬sc.leading.isNone = true) (cu : Nat) :
    ScanLoop field columns slots pivots t first (pref ++ [cur]) suff
      { dense := sc.dense, last := sc.last, chargedUntil := cu, leading := sc.leading,
        trace := sc.trace, node := sc.node, sugar := sc.sugar } := by
  have hs' : slot slots cur = 0 := by rw [← slot_read]; simpa using hs
  refine scan_skip hI hl hle _ rfl rfl rfl rfl (Or.inr hs') ?_
  cases h : sc.leading <;> simp_all

/-- One scalar entry update of a pivot reduction. -/
private def updEntry (field : PrimeField) (row : SparseRow) (a : UInt64) (b : Scan) (i : Nat) : Scan :=
  { dense := Packed.set field.width b.dense (Packed.read Width.u32 row.columns i).toNat
      (if Packed.read field.width b.dense (Packed.read Width.u32 row.columns i).toNat + field.modulus -
          field.barrett.mulMod a (Packed.read field.width row.coefficients i) ≥ field.modulus then
        Packed.read field.width b.dense (Packed.read Width.u32 row.columns i).toNat + field.modulus -
          field.barrett.mulMod a (Packed.read field.width row.coefficients i) - field.modulus
      else
        Packed.read field.width b.dense (Packed.read Width.u32 row.columns i).toNat + field.modulus -
          field.barrett.mulMod a (Packed.read field.width row.coefficients i)),
    last := b.last, chargedUntil := b.chargedUntil, leading := b.leading, trace := b.trace,
    node := b.node, sugar := b.sugar }

private theorem sub_toNat (m x y : UInt64) (hm : m.toNat < 2 ^ 31) (hx : x.toNat < m.toNat)
    (hy : y.toNat < m.toNat) :
    (if x + m - y ≥ m then x + m - y - m else x + m - y).toNat =
      if x.toNat + m.toNat - y.toNat ≥ m.toNat then x.toNat + m.toNat - y.toNat - m.toNat
      else x.toNat + m.toNat - y.toNat := by
  have h1 : (x + m).toNat = x.toNat + m.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : y ≤ x + m := UInt64.le_iff_toNat_le.mpr (by omega)
  have h3 : (x + m - y).toNat = x.toNat + m.toNat - y.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ h2, h1]
  by_cases hc : x.toNat + m.toNat - y.toNat ≥ m.toNat
  · have : x + m - y ≥ m := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [ite_eq_left this, ite_eq_left hc, UInt64.toNat_sub_of_le _ _ this, h3]
  · have : ¬ x + m - y ≥ m := fun h => hc (by have := UInt64.le_iff_toNat_le.mp h; omega)
    rw [ite_eq_right this, ite_eq_right hc, h3]

private theorem upd_dense (field : PrimeField) (row : SparseRow) (a : UInt64) (b : Scan) (i : Nat)
    (ha : a.toNat < field.modulus.toNat)
    (hb : (Packed.read field.width row.coefficients i).toNat < field.modulus.toNat)
    (hd : cell field b.dense (Packed.read Width.u32 row.columns i).toNat < field.modulus.toNat) :
    (updEntry field row a b i).dense =
      Native.write b.dense field.width.bytes
        (field.width.bytes * (Packed.read Width.u32 row.columns i).toNat)
        (if cell field b.dense (Packed.read Width.u32 row.columns i).toNat + field.modulus.toNat -
            a.toNat * (Packed.read field.width row.coefficients i).toNat % field.modulus.toNat ≥
            field.modulus.toNat then
          cell field b.dense (Packed.read Width.u32 row.columns i).toNat + field.modulus.toNat -
            a.toNat * (Packed.read field.width row.coefficients i).toNat % field.modulus.toNat -
            field.modulus.toNat
        else
          cell field b.dense (Packed.read Width.u32 row.columns i).toNat + field.modulus.toNat -
            a.toNat * (Packed.read field.width row.coefficients i).toNat % field.modulus.toNat) := by
  have hbd := field.bound
  have hm := BarrettCtx.toNat_mulMod field.barrett a (Packed.read field.width row.coefficients i)
    (UInt64.lt_iff_toNat_lt.mpr ha) (UInt64.lt_iff_toNat_lt.mpr hb)
  have hp : 0 < field.modulus.toNat := by omega
  unfold updEntry
  simp only
  rw [MatrixBytes.packed_set, Nat.mul_comm _ field.width.bytes]
  congr 1
  rw [sub_toNat _ _ _ hbd (by rw [cell_read]; exact hd) (by rw [hm]; exact Nat.mod_lt _ hp), hm,
    cell_read]

private theorem row_size_le {field : PrimeField} {columns : Nat} {r : SparseRow}
    (hv : RowValid field columns r) : r.size ≤ columns := by
  by_contra h
  have hk : ∀ k < r.size, k ≤ column r k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have := hv.increasing k (k + 1) (by omega) hk
      have := ih (by omega)
      omega
  have := hk (r.size - 1) (by omega)
  have := hv.column_lt (r.size - 1) (by omega)
  omega

private theorem rowSize_valid {field : PrimeField} {columns : Nat} {r : SparseRow} (sugar : Nat)
    (hv : RowValid field columns r) (hpos : 0 < r.size) (hb : r.size ≤ 4294967295) :
    Native.Scan.rowSize field.width.bytes ⟨r.columns, r.coefficients, sugar⟩ = some r.size := by
  have hc := hv.columns_size
  have hk := hv.coefficients_size
  unfold Native.Scan.rowSize
  simp only [SparseRow.size] at hc hk hpos hb ⊢
  have h1 : r.columns.size % 4 = 0 := by omega
  have h2 : r.coefficients.size = r.columns.size / 4 * field.width.bytes := hk
  simp [h1, h2]
  omega

set_option maxHeartbeats 1000000 in
private theorem scan_reduce {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {reducers targets : Array SparseRow} {independent : Bool} {n : Nat}
    {dense : ByteArray} {trace : Array RowOp} {remainders : Array RemainderRow} {rank : Nat}
    {t : ℕ →₀ K field} {first cur : Nat} {pref suff : List Nat} {sc : Scan}
    (hdims : ¬(decide (columns > 4294967295) ||
      decide (reducers.size + targets.size > 4294967295)) = true)
    (hO : RowLoop field columns reducers targets independent n dense slots pivots trace remainders rank)
    (hI : ScanLoop field columns slots pivots t first pref (cur :: suff) sc)
    (hl : List.range' first [first:columns].size = pref ++ cur :: suff) (hle : ¬cur > sc.last)
    (ha : (Packed.read field.width sc.dense cur != 0) = true)
    (hs : ((Packed.read Width.u32 slots cur).toNat != 0) = true) (cu : Nat) :
    ScanLoop field columns slots pivots t first (pref ++ [cur]) suff
      (List.foldl (updEntry field pivots[(Packed.read Width.u32 slots cur).toNat - 1]!.row
          (Packed.read field.width sc.dense cur))
        { dense := sc.dense,
          last := max sc.last (Packed.read Width.u32
            pivots[(Packed.read Width.u32 slots cur).toNat - 1]!.row.columns
            (pivots[(Packed.read Width.u32 slots cur).toNat - 1]!.row.size - 1)).toNat,
          chargedUntil := cu, leading := sc.leading, trace := sc.trace, node := sc.node,
          sugar := max sc.sugar pivots[(Packed.read Width.u32 slots cur).toNat - 1]!.sugar }
        (List.range' 0 [:pivots[(Packed.read Width.u32 slots cur).toNat - 1]!.row.size].size)) := by
  generalize hN : (Packed.read Width.u32 slots cur).toNat = N at hs ⊢
  generalize hq : pivots[N - 1]! = q
  generalize ha' : Packed.read field.width sc.dense cur = a at ha ⊢
  obtain ⟨hn0, ht0, h | ⟨hne, _⟩⟩ := hI
  swap; · cases hne
  have hc := cursor_eq hl
  rw [← hc.1] at h
  have htab := hO.core.table
  have hlast0 := h.last_lt
  have hcl : cur < columns := by
    have : sc.last < columns := hlast0
    omega
  have hsl : slot slots cur = N := by rw [← hN, slot_read]
  have hsne : slot slots cur ≠ 0 := by simp at hs; omega
  obtain ⟨hle', -⟩ := htab.lead_slot cur hcl hsne
  rw [scanPivots_size] at hle'
  have hi : N - 1 < pivots.size := by omega
  have hg : (scanPivots pivots)[N - 1]! = ⟨q.row.columns, q.row.coefficients, q.sugar⟩ := by
    rw [scanPivots_get pivots (N - 1) hi, hq]
  have hnat : nativeRow (scanPivots pivots)[N - 1]! = q.row := by rw [hg]; rfl
  have hv : RowValid field columns q.row := hnat ▸ htab.valid _ (by rw [scanPivots_size]; exact hi)
  have hmon : Monic field q.row := hnat ▸ htab.monic _ (by rw [scanPivots_size]; exact hi)
  have hbound : columns ≤ 4294967295 := by simp at hdims; omega
  have hsize : Native.Scan.rowSize (Native.width field.modulus.toNat) (scanPivots pivots)[N - 1]! =
      some q.row.size := by
    rw [hg, Hex.Groebner.native_width]
    exact rowSize_valid _ hv hmon.1 (le_trans (row_size_le hv) hbound)
  have hcellA : cell field sc.dense cur = a.toNat := by rw [← ha', cell_read]
  have hA : a.toNat < field.modulus.toNat := by
    rw [← hcellA]; exact h.canonical cur hcl
  have hst := scanInv_start htab (emb sc cur) h 0 (by simp [emb]) (by simp [emb]; omega)
    (by
      simp only [Hex.Groebner.native_width, emb,
        show Native.read sc.dense field.width.bytes (field.width.bytes * cur) =
          cell field sc.dense cur from rfl,
        show Native.read slots 4 (4 * cur) = slot slots cur from rfl, hcellA]
      simp only [Bool.or_eq_true, beq_iff_eq, not_or]
      exact ⟨fun h0 => by simp at ha; exact ha (UInt64.toNat_inj.mp (by simpa using h0)), hsne⟩)
    q.row.size (by simp only [emb]; rw [show Native.read slots 4 (4 * cur) = slot slots cur from rfl, hsl]; exact hsize)
  let init : Scan :=
    { dense := sc.dense,
      last := max sc.last (Packed.read Width.u32 q.row.columns (q.row.size - 1)).toNat,
      chargedUntil := cu, leading := sc.leading, trace := sc.trace, node := sc.node,
      sugar := max sc.sugar q.sugar }
  have hlastEq : Native.read (scanPivots pivots)[N - 1]!.columns 4 (4 * (q.row.size - 1)) =
      (Packed.read Width.u32 q.row.columns (q.row.size - 1)).toNat := by
    rw [hg, MatrixBytes.packed_read]; simp [Width.bytes, Nat.mul_comm]
  have key : ∀ k ≤ q.row.size, ScanInv field columns slots (scanPivots pivots) (pivotSpan field pivots) t
      { dense := ((List.range' 0 k).foldl (updEntry field q.row a) init).dense, column := cur,
        last := max sc.last (Packed.read Width.u32 q.row.columns (q.row.size - 1)).toNat,
        chargedUntil := 0, leading := (emb sc cur).leading, pending := N, entry := k,
        factor := a } := by
    intro k hk
    induction k with
    | zero =>
      apply scanInv_congr hst
      · rfl
      · rfl
      · simp only [emb]; rw [show Native.read slots 4 (4 * cur) = slot slots cur from rfl, hsl,
          hlastEq]
      · rfl
      · simp only [emb]; rw [show Native.read slots 4 (4 * cur) = slot slots cur from rfl, hsl]
      · rfl
      · simp only [emb, Hex.Groebner.native_width,
          show Native.read sc.dense field.width.bytes (field.width.bytes * cur) =
            cell field sc.dense cur from rfl, hcellA]
        intro _; simp
    | succ k ih =>
      have ih := ih (by omega)
      have hNz : N ≠ 0 := by simp at hs; omega
      have hu := scanInv_update htab _ ih hNz q.row.size hsize (by simp only; omega)
      apply scanInv_congr hu
      · simp only
        rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
        have hkk : k < q.row.size := by omega
        have hj := hv.column_lt k hkk
        have hcol := ih.canonical _ hj
        simp only [column] at hj hcol
        rw [upd_dense field q.row a _ k hA (hv.coeff_lt k hkk) hcol]
        simp only [Hex.Groebner.native_width, hg]
        have e1 : Native.read q.row.columns 4 (4 * k) = (Packed.read Width.u32 q.row.columns k).toNat := by
          rw [MatrixBytes.packed_read]; simp [Width.bytes, Nat.mul_comm]
        have e2 : Native.read q.row.coefficients field.width.bytes (field.width.bytes * k) =
            (Packed.read field.width q.row.coefficients k).toNat := by
          rw [MatrixBytes.packed_read, Nat.mul_comm]
        rw [e1, e2]
        rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · intro _; rfl
  have hNz : N ≠ 0 := by simp at hs; omega
  have hfin := scanInv_finish htab (span_mem field pivots) _ (key q.row.size le_rfl) hNz q.row.size
    hsize rfl
  refine ⟨?_, ?_, Or.inl ?_⟩
  · rw [foldl_field Scan.node (updEntry field q.row a) (fun _ _ => rfl)]; exact hn0
  · rw [foldl_field Scan.trace (updEntry field q.row a) (fun _ _ => rfl)]; exact ht0
  · rw [range_size, Nat.sub_zero]
    apply scanInv_congr hfin
    · rfl
    · simp only [emb, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [emb]; rw [foldl_field Scan.last (updEntry field q.row a) (fun _ _ => rfl)]
    · simp only [emb]; rw [foldl_field Scan.leading (updEntry field q.row a) (fun _ _ => rfl)]
    · rfl
    · rfl
    · intro h; exact absurd rfl h

/-! The completed scan and the scalar gather loop. -/

/-- What a completed scalar scan provides. -/
private structure ScanResult (field : PrimeField) (columns : Nat) (slots : ByteArray) (pivots : Array Pivot)
    (t : ℕ →₀ K field) (sc : Scan) : Prop where
  node : sc.node = none
  trace : sc.trace = #[]
  size : sc.dense.size = columns * field.width.bytes
  canonical : ∀ j < columns, cell field sc.dense j < field.modulus.toNat
  last_lt : sc.last < columns
  beyond : ∀ j < columns, sc.last < j → cell field sc.dense j = 0
  span : denseVec field columns sc.dense - t ∈ pivotSpan field pivots
  reduced : ∀ c < columns, slot slots c ≠ 0 → cell field sc.dense c = 0
  zero : sc.leading = none → ∀ j < columns, cell field sc.dense j = 0
  lead : ∀ L, sc.leading = some L →
    L ≤ sc.last ∧ slot slots L = 0 ∧ cell field sc.dense L ≠ 0 ∧ ∀ j < L, cell field sc.dense j = 0

private theorem scan_final {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first : Nat} {sc : Scan}
    (hS : ScanLoop field columns slots pivots t first (List.range' first [first:columns].size) [] sc) :
    ScanResult field columns slots pivots t sc := by
  obtain ⟨hn, ht, hinv⟩ := hS
  obtain ⟨c, hc, hdone⟩ : ∃ c, ScanInv field columns slots (scanPivots pivots) (pivotSpan field pivots) t
      (emb sc c) ∧ (columns ≤ (emb sc c).column ∨ (emb sc c).last < (emb sc c).column) := by
    rcases hinv with h | ⟨-, c, h, hlt⟩
    · exact ⟨_, h, Or.inl (by simp only [emb, List.length_range', range_size]; omega)⟩
    · exact ⟨c, h, Or.inr hlt⟩
  obtain ⟨hspan, hred, hzero, hlead⟩ :=
    scan_done field columns slots (scanPivots pivots) _ t _ hc rfl hdone
  refine ⟨hn, ht, hc.size, hc.canonical, hc.last_lt, hc.beyond, hspan, hred, ?_, ?_⟩
  · intro h
    exact hzero (by simp [emb, h])
  · intro L h
    have := hlead (by simp [emb, h])
    simpa [emb, h] using this

private theorem gather_start {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {reducers targets : Array SparseRow} {t : ℕ →₀ K field} {first : Nat}
    {sc : Scan} {L : Nat} (f : UInt64)
    (hdims : ¬(decide (columns > 4294967295) ||
      decide (reducers.size + targets.size > 4294967295)) = true)
    (hS : ScanLoop field columns slots pivots t first (List.range' first [first:columns].size) [] sc)
    (hL : sc.leading = some L) (hf : 0 < f.toNat) (hf' : f.toNat < field.modulus.toNat) :
    GatherLoop field columns sc f [] sc.dense {} := by
  have hw := scan_final hS
  obtain ⟨hLl, -, -, hz⟩ := hw.lead L hL
  have hlast := hw.last_lt
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hdims
  refine ⟨hlast, by omega, hf, hf', hw.canonical, hw.beyond, L, hL, ?_⟩
  refine ⟨hw.size, by simp, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [List.length_nil, Nat.add_zero]
    split
    · exact hz j ‹_›
    · rfl
  all_goals simp [outRow, SparseRow.size, rowVec, prefixVec]

private theorem one_pos' : 0 < (1 : UInt64).toNat := by decide

private theorem one_lt' (field : PrimeField) : (1 : UInt64).toNat < field.modulus.toNat :=
  (HexGroebnerTheory.fieldPrime field).one_lt

private theorem gather_start_one {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {reducers targets : Array SparseRow} {t : ℕ →₀ K field} {first : Nat}
    {sc : Scan} {L : Nat}
    (hdims : ¬(decide (columns > 4294967295) ||
      decide (reducers.size + targets.size > 4294967295)) = true)
    (hS : ScanLoop field columns slots pivots t first (List.range' first [first:columns].size) [] sc)
    (hL : sc.leading = some L) :
    GatherLoop field columns sc 1 [] sc.dense {} :=
  gather_start 1 hdims hS hL one_pos' (one_lt' field)

private theorem gather_push {field : PrimeField} {columns : Nat} {sc : Scan} {f : UInt64}
    {L cur : Nat} {pref suff : List Nat} {dense : ByteArray} {out : SparseRow} (v : UInt64)
    (hL : sc.leading = some L)
    (hl : List.range' L [L:sc.last + 1].size = pref ++ cur :: suff)
    (hg : GatherLoop field columns sc f pref dense out)
    (ha : (Packed.read field.width dense cur != 0) = true)
    (hv : v.toNat = (Packed.read field.width dense cur).toNat * f.toNat % field.modulus.toNat) :
    GatherLoop field columns sc f (pref ++ [cur]) (Packed.set field.width dense cur 0)
      { columns := Packed.push Width.u32 out.columns cur.toUInt64,
        coefficients := Packed.push field.width out.coefficients v } := by
  obtain ⟨hlast, hcols, hf0, hf1, hcan, hbey, L', hL', hgi⟩ := hg
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  have hne : cell field dense cur ≠ 0 := by
    rw [← cell_read]; intro h; simp at ha; exact ha (UInt64.toNat_inj.mp (by simpa using h))
  have hcell := hgi.cells cur (by omega)
  simp only [show ¬cur < L + pref.length by omega, ite_false] at hcell
  have hlt' : cell field dense cur < field.modulus.toNat := by rw [hcell]; exact hcan cur (by omega)
  have := push_inv field columns (cell field sc.dense) L f.toNat
    ⟨dense, out.columns, out.coefficients, L + pref.length⟩ hgi (by simp only; omega) hcols hf0 hf1
    (by simp only; rw [← hc]; exact hne) (by simp only; rw [← hc]; exact hlt')
  refine ⟨hlast, hcols, hf0, hf1, hcan, hbey, L, hL, ?_⟩
  have e1 : Packed.set field.width dense cur 0 =
      Native.write dense field.width.bytes ((L + pref.length) * field.width.bytes) 0 := by
    rw [MatrixBytes.packed_set, hc]; rfl
  have e2 : Packed.push Width.u32 out.columns cur.toUInt64 =
      Native.Gather.push 4 out.columns (L + pref.length) := by
    rw [MatrixBytes.packed_push, ← hc]
    congr 1
    simp; omega
  have e3 : Packed.push field.width out.coefficients v =
      Native.Gather.push field.width.bytes out.coefficients
        (cell field dense (L + pref.length) * f.toNat % field.modulus.toNat) := by
    rw [MatrixBytes.packed_push, hv, cell_read, hc]
  simp only [e1, e2, e3, List.length_append, List.length_singleton, ← Nat.add_assoc]
  exact this

private theorem gather_one {field : PrimeField} {columns : Nat} {sc : Scan} {f : UInt64}
    {L cur : Nat} {pref suff : List Nat} {dense : ByteArray} {out : SparseRow}
    (hL : sc.leading = some L)
    (hl : List.range' L [L:sc.last + 1].size = pref ++ cur :: suff)
    (hg : GatherLoop field columns sc f pref dense out)
    (ha : (Packed.read field.width dense cur != 0) = true) (h1 : (f == 1) = true) :
    GatherLoop field columns sc f (pref ++ [cur]) (Packed.set field.width dense cur 0)
      { columns := Packed.push Width.u32 out.columns cur.toUInt64,
        coefficients := Packed.push field.width out.coefficients (Packed.read field.width dense cur) } := by
  have hf : f = 1 := by simpa using h1
  subst hf
  refine gather_push _ hL hl hg ha ?_
  obtain ⟨hlast, -, -, -, hcan, -, L', hL', hgi⟩ := hg
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  have hcell := hgi.cells cur (by omega)
  simp only [show ¬cur < L + pref.length by omega, ite_false] at hcell
  rw [cell_read, hcell, show (1 : UInt64).toNat = 1 from rfl, Nat.mul_one,
    Nat.mod_eq_of_lt (hcan cur (by omega))]

private theorem gather_mul {field : PrimeField} {columns : Nat} {sc : Scan} {f : UInt64}
    {L cur : Nat} {pref suff : List Nat} {dense : ByteArray} {out : SparseRow}
    (hL : sc.leading = some L)
    (hl : List.range' L [L:sc.last + 1].size = pref ++ cur :: suff)
    (hg : GatherLoop field columns sc f pref dense out)
    (ha : (Packed.read field.width dense cur != 0) = true) :
    GatherLoop field columns sc f (pref ++ [cur]) (Packed.set field.width dense cur 0)
      { columns := Packed.push Width.u32 out.columns cur.toUInt64,
        coefficients := Packed.push field.width out.coefficients
          (field.barrett.mulMod (Packed.read field.width dense cur) f) } := by
  refine gather_push _ hL hl hg ha ?_
  obtain ⟨hlast, -, -, hf1, hcan, -, L', hL', hgi⟩ := hg
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  have hcell := hgi.cells cur (by omega)
  simp only [show ¬cur < L + pref.length by omega, ite_false] at hcell
  have hd : (Packed.read field.width dense cur).toNat < field.modulus.toNat := by
    rw [cell_read, hcell]; exact hcan cur (by omega)
  exact BarrettCtx.toNat_mulMod field.barrett _ _ (UInt64.lt_iff_toNat_lt.mpr hd)
    (UInt64.lt_iff_toNat_lt.mpr hf1)

private theorem gather_skip {field : PrimeField} {columns : Nat} {sc : Scan} {f : UInt64}
    {L cur : Nat} {pref suff : List Nat} {dense : ByteArray} {out : SparseRow}
    (hL : sc.leading = some L)
    (hl : List.range' L [L:sc.last + 1].size = pref ++ cur :: suff)
    (hg : GatherLoop field columns sc f pref dense out)
    (ha : ¬(Packed.read field.width dense cur != 0) = true) :
    GatherLoop field columns sc f (pref ++ [cur]) dense out := by
  obtain ⟨hlast, hcols, hf0, hf1, hcan, hbey, L', hL', hgi⟩ := hg
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  have hz : cell field dense cur = 0 := by
    rw [← cell_read]; simp at ha; simp [ha]
  have := skip_inv field columns (cell field sc.dense) L f.toNat
    ⟨dense, out.columns, out.coefficients, L + pref.length⟩ hgi (by simp only; omega)
    (by simp only; rw [← hc]; exact hz)
  refine ⟨hlast, hcols, hf0, hf1, hcan, hbey, L, hL, ?_⟩
  simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
  exact this

/-- Everything a completed scalar gather provides for storing its row. -/
private theorem gather_result {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first : Nat} {sc : Scan} {f : UInt64} {L : Nat}
    {dense : ByteArray} {out : SparseRow}
    (hS : ScanLoop field columns slots pivots t first (List.range' first [first:columns].size) [] sc)
    (hL : sc.leading = some L)
    (hg : GatherLoop field columns sc f (List.range' L [L:sc.last + 1].size) dense out) :
    dense.size = columns * field.width.bytes ∧ (∀ j < columns, cell field dense j = 0) ∧
    RowValid field columns out ∧
    (∀ c < columns, slot slots c ≠ 0 → rowVec field out c = 0) ∧
    0 < f.toNat ∧ f.toNat < field.modulus.toNat ∧ L < columns ∧ slot slots L = 0 ∧
    (cell field sc.dense L * f.toNat % field.modulus.toNat = 1 → Monic field out ∧ lead out = L) ∧
    rowVec field out = ((f.toNat : ℕ) : K field) • denseVec field columns sc.dense := by
  have hw := scan_final hS
  have hp := (HexGroebnerTheory.fieldPrime field).one_lt
  obtain ⟨hLl, hslotL, -, hbelow⟩ := hw.lead L hL
  obtain ⟨hlast, hcols, hf0, hf1, hcan, hbey, L', hL', hgo⟩ := hg
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
  have hcur : L + (List.range' L [L:sc.last + 1].size).length = sc.last + 1 := by
    simp only [List.length_range', range_size]; omega
  rw [hcur] at hgo
  have hrow := rowVec_out hgo
  change ∀ j, rowVec field out j = _ at hrow
  have hvalid' : RowValid field columns out :=
    { columns_size := hgo.columns_size
      coefficients_size := hgo.coefficients_size
      column_lt := fun k hk => lt_of_lt_of_le (hgo.column_mem k hk).2 hgo.cursor_le
      increasing := hgo.increasing
      coeff_pos := hgo.coeff_pos
      coeff_lt := hgo.coeff_lt }
  refine ⟨hgo.size, ?_, hvalid', ?_, hf0, hf1, by omega, hslotL, ?_, ?_⟩
  · intro j hj
    have := hgo.cells j hj
    simp only at this
    rw [this]
    split
    · rfl
    · exact hbey j hj (by omega)
  · intro c hc hs
    rw [hrow, hw.reduced c hc hs]
    simp
  · intro hone
    have hLv : rowVec field out L = 1 := by
      rw [hrow, ite_pos' ⟨le_rfl, show L < sc.last + 1 by omega⟩, hone, Nat.cast_one]
    have hex : ∃ k < out.size, column out k = L := by
      by_contra hne
      push Not at hne
      rw [rowVec_apply_eq_zero _ _ _ hne] at hLv
      have := (ZMod.natCast_eq_natCast_iff' 0 1 field.modulus.toNat).mp (by simpa using hLv)
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp] at this
      exact absurd this (by decide)
    obtain ⟨k, hk, hkL⟩ := hex
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : column out 0 < column out k := hgo.increasing 0 k (Nat.pos_of_ne_zero hk0) hk
      have h2 : L ≤ column out 0 := (hgo.column_mem 0 (by change 0 < out.size; omega)).1
      omega
    subst hk0
    refine ⟨⟨hk, ?_⟩, hkL⟩
    have hc := rowVec_apply_column _ _ _ hvalid' 0 hk
    rw [hkL, hLv] at hc
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (hc.symm.trans Nat.cast_one.symm)
    rw [Nat.mod_eq_of_lt (show coeff field out 0 < _ from hgo.coeff_lt 0 hk),
      Nat.mod_eq_of_lt hp] at this
    exact this
  · ext j
    rw [hrow, Finsupp.smul_apply, denseVec_apply, smul_eq_mul]
    by_cases hjL : L ≤ j
    · by_cases hjc : j < sc.last + 1
      · have hjcol : j < columns := by omega
        rw [ite_pos' ⟨hjL, hjc⟩, ite_pos' hjcol, ZMod.natCast_mod, Nat.cast_mul, mul_comm]
      · rw [ite_neg' (fun h => hjc h.2)]
        split
        · rename_i hj; rw [hbey j hj (by omega)]; simp
        · simp
    · rw [ite_neg' (fun h => hjL h.1)]
      split
      · rw [hbelow j (by omega)]; simp
      · simp

private theorem node_absurd (f : Scan → Nat → Scan) (l : List Nat) (init : Scan) (d : Option Nat)
    (left right : Nat) (h : ((l.foldl f init).node, d) = (some left, some right))
    (hf : ∀ b a, (f b a).node = b.node) (hinit : init.node = none) : False := by
  have := congrArg Prod.fst h
  simp only at this
  rw [foldl_field Scan.node f hf, hinit] at this
  cases this

/-! The row-loop updates. -/

private theorem lead_slot {reducers targets : Array SparseRow} {slots : ByteArray} {cur : Nat}
    (h : ¬(!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true) :
    cur < reducers.size → slot slots (lead (inputRow reducers targets cur)) ≠ 0 := by
  intro hc
  rw [row_eq] at h
  simp only [ge_iff_le, Nat.not_le.mpr hc, decide_false, Bool.not_false, Bool.true_and,
    beq_iff_eq] at h
  rw [← slot_read]
  intro h0
  exact h (UInt64.toNat_inj.mp (by simpa [lead, column] using h0))

private theorem outer_zero {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hspan : rowVec field (inputRow reducers targets cur) ∈ pivotSpan field pivots)
    (hlead : cur < reducers.size → 0 < (inputRow reducers targets cur).size →
      slot slots (lead (inputRow reducers targets cur)) ≠ 0)
    (dense' : ByteArray) (trace' : Array RowOp) (hd : dense'.size = columns * field.width.bytes)
    (hz : ∀ j < columns, cell field dense' j = 0) (ht : trace' = #[]) (sugar : Nat) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense' slots pivots trace'
      (if independent = true ∧ reducers.size ≤ cur then remainders.push ⟨{}, none, sugar⟩
        else remainders) rank := by
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  simp only [Nat.zero_add] at hc hlt
  subst hc
  simp only [List.length_append, List.length_singleton]
  exact ⟨ht, hd, hz, core_zero hO.core hlt hspan hlead sugar⟩

private theorem empty_vec {field : PrimeField} {r : SparseRow}
    (h : (r.size == 0) = true) : rowVec field r = 0 := by
  have : r.size = 0 := by simpa using h
  simp [rowVec, this, prefixVec_zero]

private theorem outer_empty {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hsz : ((if cur ≥ reducers.size then targets[cur - reducers.size]!
      else reducers[cur]!).size == 0) = true) (sugar : Nat) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense slots pivots trace
      (if independent = true ∧ reducers.size ≤ cur then remainders.push ⟨{}, none, sugar⟩
        else remainders) rank := by
  rw [row_eq] at hsz
  refine outer_zero hl hO ?_ ?_ dense trace hO.size hO.zero hO.trace sugar
  · rw [empty_vec hsz]; exact zero_mem _
  · intro _ h; simp at hsz; omega

private theorem outer_empty_push {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hsz : ((if cur ≥ reducers.size then targets[cur - reducers.size]!
      else reducers[cur]!).size == 0) = true)
    (hind : (independent && decide (cur ≥ reducers.size)) = true) (sugar : Nat) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense slots pivots trace
      (remainders.push { row := {}, derivation := none, sugar := sugar }) rank := by
  have := outer_empty hl hO hsz sugar
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hind
  rwa [ite_eq_left hind] at this

private theorem outer_empty_skip {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hsz : ((if cur ≥ reducers.size then targets[cur - reducers.size]!
      else reducers[cur]!).size == 0) = true)
    (hind : ¬(independent && decide (cur ≥ reducers.size)) = true) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense slots pivots trace
      remainders rank := by
  have := outer_empty hl hO hsz 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hind
  rwa [ite_eq_right hind] at this

private theorem swept_zero {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {sc : Scan}
    (hw : ScanResult field columns slots pivots t sc) (hn : sc.leading = none) :
    t ∈ pivotSpan field pivots := by
  have h0 : denseVec field columns sc.dense = 0 := by
    ext j
    rw [denseVec_apply]
    split
    · rw [hw.zero hn j ‹_›]; simp
    · rfl
  have := hw.span
  rw [h0, zero_sub] at this
  exact neg_mem_iff.mp this

private theorem outer_swept {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat} {sc : Scan}
    {x : Option Nat}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hscan : ¬(!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true)
    (hS : ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size) [] sc)
    (hx : sc.leading = x) (hnone : ∀ c, x = some c → False) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length sc.dense slots pivots
      sc.trace (if independent = true ∧ reducers.size ≤ cur then
        remainders.push ⟨{}, sc.node, sc.sugar⟩ else remainders) rank := by
  have hw := scan_final hS
  have hn : sc.leading = none := by
    rw [hx]; cases x with
    | none => rfl
    | some c => exact (hnone c rfl).elim
  rw [hw.node]
  exact outer_zero hl hO (swept_zero hw hn) (fun h _ => lead_slot hscan h) sc.dense sc.trace hw.size
    (hw.zero hn) hw.trace sc.sugar

private theorem outer_swept_push {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat} {sc : Scan}
    {x : Option Nat}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hscan : ¬(!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true)
    (hS : ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size) [] sc)
    (hx : sc.leading = x) (hnone : ∀ c, x = some c → False)
    (hind : (independent && decide (cur ≥ reducers.size)) = true) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length sc.dense slots pivots
      sc.trace (remainders.push { row := {}, derivation := sc.node, sugar := sc.sugar }) rank := by
  have := outer_swept hl hO hscan hS hx hnone
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hind
  rwa [ite_eq_left hind] at this

private theorem outer_swept_skip {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat} {sc : Scan}
    {x : Option Nat}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hscan : ¬(!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true)
    (hS : ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size) [] sc)
    (hx : sc.leading = x) (hnone : ∀ c, x = some c → False)
    (hind : ¬(independent && decide (cur ≥ reducers.size)) = true) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length sc.dense slots pivots
      sc.trace remainders rank := by
  have := outer_swept hl hO hscan hS hx hnone
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hind
  rwa [ite_eq_right hind] at this

private theorem outer_remainder {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat} {sc : Scan}
    {L : Nat} {dense' : ByteArray} {out : SparseRow}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hS : ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size) [] sc)
    (hL : sc.leading = some L)
    (hind : (independent && decide (cur ≥ reducers.size)) = true)
    (hg : GatherLoop field columns sc 1 (List.range' L [L:sc.last + 1].size) dense' out) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense' slots pivots
      sc.trace (remainders.push { row := out, derivation := sc.node, sugar := sc.sugar }) rank := by
  have hw := scan_final hS
  obtain ⟨hsize, hcells, hrv, hred, -, -, -, -, -, hvec⟩ := gather_result hS hL hg
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  simp only [Nat.zero_add] at hc hlt
  subst hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hind
  rw [hw.node, hw.trace]
  simp only [List.length_append, List.length_singleton]
  refine ⟨rfl, hsize, hcells, core_remainder hO.core hlt hind.1 hind.2 out sc.sugar hrv ?_ hred⟩
  rw [hvec, show (1 : UInt64).toNat = 1 from rfl, Nat.cast_one, one_smul]
  exact hw.span

private theorem outer_start' {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {independent : Bool}
    (hdims : ¬(decide (columns > 4294967295) ||
      decide (reducers.size + targets.size > 4294967295)) = true) :
    RowLoop field columns reducers targets independent ([] : List Nat).length
      (Matrix.zeros (columns * field.width.bytes)) (Matrix.zeros (columns * 4)) #[] #[] #[] 0 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hdims
  exact outer_start field columns reducers targets independent (by omega)

private theorem outer_done {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank : Nat}
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (h : RowLoop field columns reducers targets independent
      (List.range' 0 [:reducers.size + targets.size].size).length dense slots pivots trace
      remainders rank) :
    EliminationSpec field columns reducers targets independent
      (⟨if independent then #[] else orderedPivots columns slots pivots, rank, trace⟩, remainders) := by
  simp only [List.length_range', range_size, Nat.sub_zero] at h
  exact outer_finish field columns reducers targets independent dense slots pivots trace remainders
    rank hvalid h

private theorem outer_done_ind {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank : Nat}
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (hind : independent = true)
    (h : RowLoop field columns reducers targets independent
      (List.range' 0 [:reducers.size + targets.size].size).length dense slots pivots trace
      remainders rank) :
    EliminationSpec field columns reducers targets independent
      (⟨#[], rank, trace⟩, remainders) := by
  have := outer_done hvalid h
  rwa [ite_eq_left hind] at this

private theorem outer_done_ech {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank : Nat}
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (hind : ¬independent = true)
    (h : RowLoop field columns reducers targets independent
      (List.range' 0 [:reducers.size + targets.size].size).length dense slots pivots trace
      remainders rank) :
    EliminationSpec field columns reducers targets independent
      (⟨Hex.Groebner.orderedPivots columns slots pivots, rank, trace⟩, remainders) := by
  have := outer_done hvalid h
  rwa [ite_eq_right hind, ← ordered_eq] at this

private theorem inv_bounds {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Pivot} {t : ℕ →₀ K field} {first : Nat} {sc : Scan} {L : Nat}
    {limits : MatrixLimits} {s s' : MatrixStats} {a : UInt64}
    (hS : ScanLoop field columns slots pivots t first (List.range' first [first:columns].size) [] sc)
    (hL : sc.leading = some L)
    (hinv : (Matrix.inverse field field.barrett limits (Packed.read field.width sc.dense L)).run s =
      (.ok a, s')) :
    0 < a.toNat ∧ a.toNat < field.modulus.toNat ∧
      cell field sc.dense L * a.toNat % field.modulus.toNat = 1 := by
  have hw := scan_final hS
  obtain ⟨hLl, -, hne, -⟩ := hw.lead L hL
  have hlt := hw.canonical L (by have := hw.last_lt; omega)
  rw [← cell_read] at hne hlt
  obtain ⟨hone, hb⟩ := inverse_spec field limits _ (Nat.pos_of_ne_zero hne) hlt s s' a hinv
  rw [cell_read] at hone
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, hb, hone⟩
  rw [h, Nat.mul_zero, Nat.zero_mod] at hone
  exact absurd hone (by decide)

private theorem outer_reducer {field : PrimeField} {columns : Nat} {limits : MatrixLimits}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat}
    {s1 s1' s2 s2' : MatrixStats} {a : UInt64} {out : SparseRow}
    (hvalid : ∀ i < reducers.size + targets.size, RowValid field columns (inputRow reducers targets i))
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hsz : ¬((if cur ≥ reducers.size then targets[cur - reducers.size]!
      else reducers[cur]!).size == 0) = true)
    (hq : (!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true)
    (hinv : (Matrix.inverse field field.barrett limits
      (Packed.read field.width (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).coefficients 0)).run s1 = (.ok a, s1'))
    (hsc : (Matrix.scaleSparse field field.barrett limits
      (if cur ≥ reducers.size then targets[cur - reducers.size]! else reducers[cur]!) a).run s2 =
        (.ok out, s2'))
    (sugar : Nat) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense
      (Packed.set Width.u32 slots
        (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat (pivots.size + 1).toUInt64)
      (pivots.push ⟨out, false, none, a, sugar⟩)
      trace remainders (rank + 1) := by
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  simp only [Nat.zero_add] at hc hlt
  subst hc
  rw [row_eq] at hsz hq hinv hsc ⊢
  have hR : pref.length < reducers.size := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hq
    omega
  have hq0 : Packed.read Width.u32 slots
      (Packed.read Width.u32 (inputRow reducers targets pref.length).columns 0).toNat = 0 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    exact hq.2
  set row := inputRow reducers targets pref.length with hrow
  have hv := hvalid _ hlt
  have hpos : 0 < row.size := Nat.pos_of_ne_zero (by simpa using hsz)
  have hc0 := hv.coeff_pos 0 hpos
  have hc1 := hv.coeff_lt 0 hpos
  obtain ⟨hone, hinvlt⟩ := inverse_spec field limits _ hc0 hc1 s1 s1' a hinv
  obtain ⟨hcols, hsz', hco⟩ := scaleSparse_spec field limits columns row a hv hinvlt _ _ out hsc
  obtain ⟨ha0, hrv, hmon, hlead, hvec⟩ := scaled field columns row out hv hpos a hone hinvlt hcols hsz' hco
  have hslot : slot slots (lead row) = 0 := by
    rw [← slot_read]; unfold lead column; rw [hq0]; rfl
  have hcore := core_install hO.core hlt out (lead row) a sugar (rowVec field row)
    (fun h => by omega) hrv hmon hlead (hv.column_lt 0 hpos) hslot
    (by rw [sub_self]; exact zero_mem _) ha0 hinvlt hvec (fun h => absurd h (by omega))
    (fun _ _ => Or.inr rfl)
  rw [decide_eq_false (by omega), ite_eq_right (by omega)] at hcore
  simp only [List.length_append, List.length_singleton]
  refine ⟨hO.trace, hO.size, hO.zero, ?_⟩
  rw [scanPivots_push]
  exact hcore

private theorem outer_install {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat} {sc : Scan}
    {L : Nat} {a : UInt64} {dense' : ByteArray} {out : SparseRow}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hscan : ¬(!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true)
    (hS : ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size) [] sc)
    (hL : sc.leading = some L)
    (hnt : ¬(independent && decide (cur ≥ reducers.size)) = true)
    (hone : cell field sc.dense L * a.toNat % field.modulus.toNat = 1)
    (hg : GatherLoop field columns sc a (List.range' L [L:sc.last + 1].size) dense' out) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense'
      (Packed.set Width.u32 slots L (pivots.size + 1).toUInt64)
      (pivots.push ⟨out, decide (cur ≥ reducers.size), none, a, sc.sugar⟩) sc.trace remainders
      (rank + if reducers.size ≤ cur then 0 else 1) := by
  have hw := scan_final hS
  obtain ⟨hsize, hcells, hrv, hred, hf0, hf1, hLc, hslotL, hmon, hvec⟩ := gather_result hS hL hg
  obtain ⟨hc, hlt⟩ := cursor_eq hl
  simp only [Nat.zero_add] at hc hlt
  subst hc
  have hnot : ¬(independent = true ∧ reducers.size ≤ pref.length) := by
    simpa using hnt
  rw [hw.trace]
  simp only [List.length_append, List.length_singleton]
  refine ⟨rfl, hsize, hcells, ?_⟩
  rw [scanPivots_push]
  exact (core_install hO.core hlt out L a sc.sugar _ hnot hrv (hmon hone).1
    (hmon hone).2 hLc hslotL hw.span hf0 hf1 hvec (fun _ => hred)
    (fun h _ => Or.inl (lead_slot hscan h)))

private theorem install_reducer {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat} {sc : Scan}
    {L : Nat} {a : UInt64} {dense' : ByteArray} {out : SparseRow}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hscan : ¬(!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true)
    (hS : ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size) [] sc)
    (hL : sc.leading = some L)
    (hnt : ¬(independent && decide (cur ≥ reducers.size)) = true)
    (hone : cell field sc.dense L * a.toNat % field.modulus.toNat = 1)
    (hg : GatherLoop field columns sc a (List.range' L [L:sc.last + 1].size) dense' out)
    (hr : (!decide (cur ≥ reducers.size)) = true) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense'
      (Packed.set Width.u32 slots L (pivots.size + 1).toUInt64)
      (pivots.push ⟨out, decide (cur ≥ reducers.size), none, a, sc.sugar⟩) sc.trace remainders
      (rank + 1) := by
  have := outer_install hl hO hscan hS hL hnt hone hg
  have hr' : ¬reducers.size ≤ cur := by simpa using hr
  rwa [ite_eq_right hr'] at this

private theorem install_target {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow}
    {independent : Bool} {dense slots : ByteArray} {pivots : Array Pivot} {trace : Array RowOp}
    {remainders : Array RemainderRow} {rank cur : Nat} {pref suff : List Nat} {sc : Scan}
    {L : Nat} {a : UInt64} {dense' : ByteArray} {out : SparseRow}
    (hl : List.range' 0 [:reducers.size + targets.size].size = pref ++ cur :: suff)
    (hO : RowLoop field columns reducers targets independent pref.length dense slots pivots trace
      remainders rank)
    (hscan : ¬(!decide (cur ≥ reducers.size) &&
      Packed.read Width.u32 slots
          (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
            else reducers[cur]!).columns 0).toNat == 0) = true)
    (hS : ScanLoop field columns slots pivots (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
      (List.range' (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat
        [(Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
          else reducers[cur]!).columns 0).toNat:columns].size) [] sc)
    (hL : sc.leading = some L)
    (hnt : ¬(independent && decide (cur ≥ reducers.size)) = true)
    (hone : cell field sc.dense L * a.toNat % field.modulus.toNat = 1)
    (hg : GatherLoop field columns sc a (List.range' L [L:sc.last + 1].size) dense' out)
    (hr : ¬(!decide (cur ≥ reducers.size)) = true) :
    RowLoop field columns reducers targets independent (pref ++ [cur]).length dense'
      (Packed.set Width.u32 slots L (pivots.size + 1).toUInt64)
      (pivots.push ⟨out, decide (cur ≥ reducers.size), none, a, sc.sugar⟩) sc.trace remainders
      rank := by
  have := outer_install hl hO hscan hS hL hnt hone hg
  have hr' : reducers.size ≤ cur := by simpa using hr
  rwa [ite_eq_left hr', Nat.add_zero] at this

private theorem pre_intro {α : Type} (action : Matrix.Work α)
    (post : PostCond α (.except MatrixError (.arg MatrixStats .pure))) (s : MatrixStats)
    (hok : ∀ v s', action.run s = (.ok v, s') → (post.1 v s').down)
    (herr : ∀ e s', action.run s = (.error e, s') → (post.2.1 e s').down) :
    (Matrix.Work.pre action post s).down := by
  simp only [Matrix.Work.pre]
  split
  · exact hok _ _ ‹_›
  · exact herr _ _ ‹_›

set_option linter.deprecated.syntax false in
set_option maxHeartbeats 4000000 in
private theorem scalar_triple (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (eliminate field limits columns reducers targets false sugars false independent)
      (fun _ => ⌜True⌝)
      (fun x _ => ⌜EliminationSpec field columns reducers targets independent x⌝,
        fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold eliminate
  simp only [record_untraced, scatter_loop, order_loop, Bool.false_eq_true, ite_false]
  simp only [Matrix.work, Matrix.packedBytes, Matrix.charge, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  mvcgen
  rename_i hdims hcols hrows hsugars stats
  apply pre_intro
  rotate_left
  · intros; trivial
  intro u stats1 hval
  have hvalid := valid_of_run field limits columns reducers targets false _ _ _ hval
  mvcgen
  case inv1 =>
    exact (fun ⟨c, b⟩ _ => ⌜RowLoop field columns reducers targets independent c.prefix.length b.1 b.2.1
      b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2⌝, fun _ _ => ⌜True⌝, PUnit.unit)
  case inv2 =>
    rename_i pref cur suff hl b s hI hw hsz hq hw2
    exact (fun ⟨c, sc⟩ _ => ⌜ScanLoop field columns b.2.1 b.2.2.1
      (rowVec field (inputRow reducers targets cur))
      (Packed.read Width.u32 (if cur ≥ reducers.size then targets[cur - reducers.size]!
        else reducers[cur]!).columns 0).toNat c.prefix c.suffix sc⌝, fun _ _ => ⌜True⌝, PUnit.unit)
  case inv3 => exact (fun ⟨c, p⟩ _ => ⌜GatherLoop field columns ‹Scan› 1 c.prefix p.1 p.2⌝,
      fun _ _ => ⌜True⌝, PUnit.unit)
  case inv4 => exact (fun ⟨c, p⟩ _ => ⌜GatherLoop field columns ‹Scan› 1 c.prefix p.1 p.2⌝,
      fun _ _ => ⌜True⌝, PUnit.unit)
  case inv5 => exact (fun ⟨c, p⟩ _ => ⌜GatherLoop field columns ‹Scan› 1 c.prefix p.1 p.2⌝,
      fun _ _ => ⌜True⌝, PUnit.unit)
  all_goals dsimp only at *
  all_goals try (simp only [SPred.down_pure] at *)
  all_goals first
    | (apply scan_break <;> assumption)
    | (apply scan_skip_zero <;> assumption)
    | (apply scan_skip_free <;> assumption)
    | (apply scan_skip_keep <;> assumption)
    | (apply scan_reduce <;> assumption)
    | (apply scan_start <;> first | assumption | rfl)
    | (exfalso; rename_i hx
       obtain ⟨hn, -⟩ := ‹ScanLoop _ _ _ _ _ _ _ _ _›
       exact node_absurd _ _ _ _ _ _ hx (fun _ _ => rfl) hn)
    | (apply gather_start_one <;> assumption)
    | (apply gather_one <;> assumption)
    | (apply gather_skip <;> assumption)
    | (apply outer_empty_push <;> assumption)
    | (apply outer_empty_skip <;> assumption)
    | (apply outer_swept_push <;> assumption)
    | (apply outer_swept_skip <;> assumption)
    | (apply outer_remainder <;> assumption)
    | (apply outer_start' <;> assumption)
    | (apply outer_done_ind <;> assumption)
    | (apply outer_done_ech <;> assumption)
    | exact ExceptConds.entails.refl _
    | skip
  case vc4.step.isFalse.isFalse.isTrue =>
    rename_i pref cur suff hl b s hO hw hsz hq
    refine pre_intro _ _ _ (fun a s1 hinv => ?_) (fun _ _ _ => by trivial)
    mvcgen
    refine pre_intro _ _ _ (fun out s2 hsc => ?_) (fun _ _ _ => by trivial)
    mvcgen
    all_goals exact outer_reducer hvalid hl hO hsz hq hinv hsc _
  case vc60.step.isFalse.isFalse.isFalse.isFalse.post.success.h_1.isFalse =>
    rename_i r L hx hnt _ hS
    refine pre_intro _ _ _ (fun a s1 hinv => ?_) (fun _ _ _ => by trivial)
    have hb := inv_bounds hS hx hinv
    have hone := hb.2.2
    mvcgen
    all_goals first
      | exact (fun ⟨c, p⟩ _ => ⌜GatherLoop field columns r a c.prefix p.1 p.2⌝,
          fun _ _ => ⌜True⌝, PUnit.unit)
      | skip
    all_goals dsimp only at *
    all_goals try (simp only [SPred.down_pure] at *)
    all_goals first
      | exact gather_start a hdims hS hx hb.1 hb.2.1
      | (apply gather_one <;> assumption)
      | (apply gather_mul <;> assumption)
      | (apply gather_skip <;> assumption)
      | exact ExceptConds.entails.refl _
      | skip
    all_goals try rw [(scan_final hS).node]
    all_goals first
      | (apply install_reducer <;> assumption)
      | (apply install_target <;> assumption)

/-! The dispatch and its callers. -/

/-- Every successful untraced elimination satisfies the elimination contract, whether
`native` selects the native kernels or the scalar Lean loop. -/
theorem dispatch_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (x : Echelon × Array RemainderRow)
    (h : (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      independent).result = .ok x) :
    EliminationSpec field columns reducers targets independent x := by
  cases native with
  | true =>
    rw [Hex.Groebner.Elimination.run_spec] at h
    exact reference_spec field limits columns reducers targets sugars independent x h
  | false =>
    simp only [Hex.Groebner.Elimination.run, Bool.false_and, Bool.false_eq_true, ite_false] at h
    generalize hr : (eliminate field limits columns reducers targets false sugars false
      independent).run {} = r at h
    obtain ⟨res, st⟩ := r
    simp only at h
    subst h
    exact Rows.ok_of_triple _ _ (scalar_triple field limits columns reducers targets sugars independent)
      _ _ _ hr

/-- A successful untraced `eliminateWith` call returns an echelon form of the
reducers and targets in the sense of `EchelonSpec`. -/
theorem eliminateWith_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native : Bool) (E : Echelon)
    (h : (eliminateWith field limits columns reducers targets false sugars native).result = .ok E) :
    EchelonSpec field columns reducers targets E := by
  unfold eliminateWith at h
  cases hr : (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      false).result with
  | error e => simp [hr, Except.map] at h
  | ok x =>
    simp only [hr, Except.map, Except.ok.injEq] at h
    have := dispatch_spec field limits columns reducers targets sugars native false x hr
    simp only [EliminationSpec, Bool.false_eq_true, ite_false] at this
    rw [← h]
    exact this.1

/-- A successful untraced `reduceRowsWith` call returns, for each target, its
remainder modulo the reducer span, with an empty trace. -/
theorem reduceRowsWith_spec (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native : Bool) (R : Remainders)
    (h : (reduceRowsWith field limits columns reducers targets false sugars native).result = .ok R) :
    RemainderSpec field columns reducers targets R.rows ∧ R.trace = #[] := by
  unfold reduceRowsWith at h
  cases hr : (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      true).result with
  | error e => simp [hr, Except.map] at h
  | ok x =>
    simp only [hr, Except.map, Except.ok.injEq] at h
    have := dispatch_spec field limits columns reducers targets sugars native true x hr
    simp only [EliminationSpec, ite_true] at this
    rw [← h]
    exact ⟨this.2.2, this.2.1⟩

/-- Each entry of the target-pivot list `Symbolic.solve` reads is the row,
multiplier and sugar of a target pivot of the echelon form, and that row is valid
and monic. -/
theorem targetRows_mem {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {E : Echelon} (hE : EchelonSpec field columns reducers targets E)
    (y : SparseRow × UInt64 × Nat)
    (hy : y ∈ E.rows.filterMap fun r =>
      if r.fromTarget then some (r.row, r.multiplier, r.sugar) else none) :
    ∃ q ∈ E.rows, q.fromTarget = true ∧ y = (q.row, q.multiplier, q.sugar) ∧
      RowValid field columns q.row ∧ Monic field q.row := by
  obtain ⟨q, hq, hqy⟩ := Array.mem_filterMap.mp hy
  by_cases ht : q.fromTarget = true
  · simp only [ht, ite_true, Option.some.injEq] at hqy
    exact ⟨q, hq, ht, hqy.symm, hE.valid q hq, hE.monic q hq⟩
  · simp [ht] at hqy

/-- Entry `k` of the remainder list `Symbolic.solve` reads is the remainder of
target `k`: a valid row equal to target `k` minus a vector of the reducer span,
with multiplier `1`. -/
theorem remainderRows_get {field : PrimeField} {columns : Nat}
    {reducers targets : Array SparseRow} {rs : Array RemainderRow}
    (hR : RemainderSpec field columns reducers targets rs) :
    (rs.map fun r => (r.row, (1 : UInt64), r.sugar)).size = targets.size ∧
      ∀ k < targets.size, (rs.map fun r => (r.row, (1 : UInt64), r.sugar))[k]! =
        (rs[k]!.row, 1, rs[k]!.sugar) ∧ RowValid field columns rs[k]!.row ∧
        ∃ v ∈ Submodule.span (K field) (vecs field reducers),
          rowVec field rs[k]!.row = rowVec field targets[k]! - v := by
  refine ⟨by simp [hR.size], fun k hk => ?_⟩
  have hk' : k < rs.size := by rw [hR.size]; exact hk
  refine ⟨?_, hR.valid k hk', hR.vec k hk'⟩
  rw [getElem!_pos _ k (by simpa using hk'), getElem!_pos rs k hk']
  simp

/-- info: 'HexGroebnerTheory.Refines.Elimination.dispatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dispatch_spec

/-- info: 'HexGroebnerTheory.Refines.Elimination.eliminateWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eliminateWith_spec

/-- info: 'HexGroebnerTheory.Refines.Elimination.reduceRowsWith_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduceRowsWith_spec


end HexGroebnerTheory.Refines.Elimination
