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
public import HexGroebner.Elimination
public import HexGroebner.EliminationDispatchProof
public import HexGroebnerTheory.Refines.MatrixErrors.Step
public import HexGroebnerTheory.Refines.Packed
public import Std.Do
meta import Std.Tactic.Do

/-! The scalar elimination loop fails only by exhaustion on admissible input. -/

noncomputable section

namespace HexGroebnerTheory.Refines.MatrixErrors
open Hex.Groebner Rows Std.Do Bytes

/-- Size bookkeeping of the scalar gather loop: the dense accumulator keeps its
length, and the output row holds at most one entry per visited column. -/
def GatherSize (columns : Nat) (w : Width) (pre : List Nat) (dense : ByteArray)
    (out : SparseRow) : Prop :=
  dense.size = columns * w.bytes ∧ ∃ k, out.columns.size = 4 * k ∧
    out.coefficients.size = w.bytes * k ∧ k ≤ pre.length

theorem read_lt {w : Width} {d : ByteArray} {j : Nat} (h : Packed.read w d j ≠ 0) :
    j * w.bytes < d.size := by
  apply Decidable.byContradiction
  intro hj
  apply h
  have z : ∀ i, d[j * w.bytes + i]! = 0 := fun i => getElem!_neg d _ (by omega)
  have z0 : d[j * w.bytes]! = 0 := by simpa using z 0
  cases w <;> simp [Packed.read, z0, z]

theorem dense_lt {w : Width} {d : ByteArray} {columns j : Nat}
    (hd : d.size = columns * w.bytes) (h : Packed.read w d j ≠ 0) : j < columns := by
  have := read_lt h
  rw [hd] at this
  exact Nat.lt_of_mul_lt_mul_right this

theorem cursor_eq {a b : Nat} {pref suff : List Nat} {cur : Nat}
    (h : List.range' a [a:b].size = pref ++ cur :: suff) :
    cur = a + pref.length ∧ a + pref.length < b := by
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one] at h
  have hlen := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hlen
  have hv := congrArg (fun xs => xs[pref.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hv
  rw [List.getElem?_range' (by omega)] at hv
  simp only [Nat.one_mul, Option.some.injEq] at hv
  omega

theorem foldl_dense {α : Type} (l : List α) (init : Scan) (f : Scan → α → Scan)
    (hf : ∀ b a, (f b a).dense.size = b.dense.size) :
    (l.foldl f init).dense.size = init.dense.size := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hf]

theorem scatter_size (w : Width) (row : SparseRow) (d : ByteArray) :
    (scatterRow w row d).size = d.size := by
  unfold scatterRow
  generalize List.range' 0 row.size = l
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, Packed.size_set]

theorem gather_start {columns : Nat} {w : Width} {d : ByteArray}
    (hd : d.size = columns * w.bytes) : GatherSize columns w [] d {} :=
  ⟨hd, 0, rfl, rfl, Nat.le_refl _⟩

theorem gather_skip {columns : Nat} {w : Width} {pre : List Nat} {d : ByteArray}
    {out : SparseRow} (cur : Nat) (h : GatherSize columns w pre d out) :
    GatherSize columns w (pre ++ [cur]) d out := by
  obtain ⟨hd, k, h1, h2, h3⟩ := h
  exact ⟨hd, k, h1, h2, by simp; omega⟩

theorem gather_push {columns : Nat} {w : Width} {pre : List Nat} {d : ByteArray}
    {out : SparseRow} (cur : Nat) (v x : UInt64) (h : GatherSize columns w pre d out) :
    GatherSize columns w (pre ++ [cur]) (Packed.set w d cur v)
      { columns := Packed.push .u32 out.columns cur.toUInt64,
        coefficients := Packed.push w out.coefficients x } := by
  obtain ⟨hd, k, h1, h2, h3⟩ := h
  refine ⟨by rw [Packed.size_set, hd], k + 1, ?_, ?_, by simp; omega⟩
  · simp only [size_push, h1, Width.bytes]; omega
  · simp only [size_push, h2]; rw [Nat.mul_succ]

/-- The output row of the scalar gather never reaches the platform size limit. -/
theorem gather_room {columns : Nat} {w : Width} {pre suff : List Nat} {d : ByteArray}
    {out : SparseRow} {column last cur : Nat} (h : GatherSize columns w pre d out)
    (hspace : columns * (w.bytes + 4) < USize.size)
    (hcur : List.range' column [column:last + 1].size = pre ++ cur :: suff)
    (ha : Packed.read w d cur ≠ 0) :
    ¬(out.columns.size + 4 ≥ USize.size ∨ out.coefficients.size + w.bytes ≥ USize.size) := by
  obtain ⟨hd, k, h1, h2, h3⟩ := h
  have hlt := dense_lt hd ha
  have := (cursor_eq hcur).1
  have hk : k + 1 ≤ columns := by omega
  have e1 : 4 * (k + 1) ≤ columns * (w.bytes + 4) := by
    have := Nat.mul_le_mul_left 4 hk
    rw [Nat.mul_add columns]; omega
  have e2 : w.bytes * (k + 1) ≤ columns * (w.bytes + 4) := by
    have := Nat.mul_le_mul_left w.bytes hk
    rw [Nat.mul_add columns, Nat.mul_comm columns]; omega
  rw [h1, h2]
  rw [Nat.mul_succ] at e1 e2
  omega

theorem pre_intro {α : Type} (action : Matrix.Work α)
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
theorem scalar_triple (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (hinput : Admissible field columns reducers targets sugars) :
    Triple (m := Matrix.Work) (ps := .except MatrixError (.arg MatrixStats .pure))
      (eliminate field limits columns reducers targets false sugars false independent)
      (fun _ => ⌜True⌝)
      (fun _ _ => ⌜True⌝, fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit) := by
  unfold eliminate
  simp only [record_untraced, scatter_loop, order_loop, Bool.false_eq_true, ite_false]
  simp only [Matrix.work, Matrix.packedBytes, Matrix.charge, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  obtain ⟨hcols, hrows, hspace, hlabels, hred, htar⟩ := hinput
  mvcgen
  case vc1 =>
    exfalso; rename_i h _; simp at h; omega
  case vc4 =>
    exfalso; rename_i h _
    simp at h
    rcases hlabels with h' | h' <;> simp_all
  all_goals try (refine ⟨_, rfl, ?_⟩; simp; done)
  rename_i hdims hc hr hsugars stats
  apply pre_intro
  rotate_left
  · intro e s' h
    refine OnlyExhaustion.validateRows field limits columns reducers targets false ?_ _ e s' h
    intro i hi
    by_cases h : i < reducers.size
    · rw [if_pos h, getElem!_pos reducers i h]; exact hred _ (Array.getElem_mem h)
    · have ht : i - reducers.size < targets.size := by omega
      rw [if_neg h, getElem!_pos targets _ ht]; exact htar _ (Array.getElem_mem ht)
  intro u stats1 hval
  mvcgen
  case inv1 =>
    exact (fun ⟨_, b⟩ _ => ⌜b.1.size = columns * field.width.bytes⌝,
      fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  case inv2 =>
    exact (fun ⟨_, sc⟩ _ => ⌜sc.dense.size = columns * field.width.bytes⌝,
      fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  case inv3 => exact (fun ⟨c, p⟩ _ => ⌜GatherSize columns field.width c.prefix p.1 p.2⌝,
      fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  case inv4 => exact (fun ⟨c, p⟩ _ => ⌜GatherSize columns field.width c.prefix p.1 p.2⌝,
      fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  case inv5 => exact (fun ⟨c, p⟩ _ => ⌜GatherSize columns field.width c.prefix p.1 p.2⌝,
      fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
  all_goals try dsimp only at *
  all_goals try (simp only [SPred.down_pure] at *)
  all_goals try (refine ⟨_, rfl, ?_⟩; simp; done)
  all_goals try exact ExceptConds.entails.refl _
  all_goals try (exfalso; omega)
  all_goals try (simp_all; done)
  all_goals first
    | (rw [foldl_dense _ _ _ (fun _ _ => by simp)]; assumption)
    | (rw [scatter_size]; assumption)
    | (apply gather_push; assumption)
    | (apply gather_skip; assumption)
    | (apply gather_start; assumption)
    | exact (‹GatherSize _ _ _ _ _›).1
    | (exfalso
       exact gather_room ‹GatherSize _ _ _ _ _› hspace ‹List.range' _ _ = _›
         (by simpa using ‹(Packed.read _ _ _ != 0) = true›) (by simpa using ‹(_ || _) = true›))
    | skip
  case vc7 =>
    refine pre_intro _ _ _ (fun a s1 hinv => ?_) (fun e s' h => OnlyExhaustion.inverse _ _ _ _ e s' h)
    mvcgen
    refine pre_intro _ _ _ (fun out s2 hsc => ?_)
      (fun e s' h => OnlyExhaustion.scaleSparse _ _ _ _ _ e s' h)
    mvcgen
    all_goals try dsimp only at *
    all_goals try (simp only [SPred.down_pure] at *)
    all_goals try (refine ⟨_, rfl, ?_⟩; simp; done)
    all_goals try (simp_all; done)
  case vc63 =>
    refine pre_intro _ _ _ (fun a s1 hinv => ?_) (fun e s' h => OnlyExhaustion.inverse _ _ _ _ e s' h)
    mvcgen
    all_goals first
      | exact (fun ⟨c, p⟩ _ => ⌜GatherSize columns field.width c.prefix p.1 p.2⌝,
          fun e _ => ⌜∃ r, e = .exhausted r ∧ r ≠ .traceNodes⌝, PUnit.unit)
      | skip
    all_goals try dsimp only at *
    all_goals try (simp only [SPred.down_pure] at *)
    all_goals try (refine ⟨_, rfl, ?_⟩; simp; done)
    all_goals try exact ExceptConds.entails.refl _
    all_goals try (simp_all; done)
    all_goals first
      | (apply gather_push; assumption)
      | (apply gather_skip; assumption)
      | (apply gather_start; assumption)
      | exact (‹GatherSize _ _ _ _ _›).1
      | (exfalso
         rename_i hcur _ ha _ hg _ _ hroom
         exact gather_room hg hspace hcur (by simpa using ha) (by simpa using hroom))
  case vc27 =>
    exfalso
    rename_i hcur _ ha _ hg _ _ hroom
    exact gather_room hg hspace hcur (by simpa using ha) (by simpa using hroom)

/-- The scalar route of the untraced dispatch fails only by exhaustion on
admissible input. -/
public theorem scalar_exhausted (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (hinput : Admissible field columns reducers targets sugars) (e : MatrixError)
    (h : (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars false
      independent).result = .error e) :
    ∃ r, e = .exhausted r ∧ r ≠ .traceNodes := by
  simp only [Hex.Groebner.Elimination.run, Bool.false_and, Bool.false_eq_true, ite_false] at h
  generalize hr : (eliminate field limits columns reducers targets false sugars false
    independent).run {} = r at h
  obtain ⟨res, st⟩ := r
  simp only at h
  subst h
  exact error_of_triple _ _ (scalar_triple field limits columns reducers targets sugars independent
    hinput) _ _ _ hr

theorem eliminate_columns (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (h : 4294967295 < columns) (s : MatrixStats) :
    (eliminate field limits columns reducers targets false sugars native independent).run s =
      (.error .dimensions, s) := by
  have : (decide (columns > 4294967295) || decide (reducers.size + targets.size > 4294967295)) =
    true := by simp [h]
  simp only [eliminate, this]
  rfl

theorem eliminate_rows (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (h : 4294967295 < reducers.size + targets.size) (s : MatrixStats) :
    (eliminate field limits columns reducers targets false sugars native independent).run s =
      (.error .dimensions, s) := by
  have : (decide (columns > 4294967295) || decide (reducers.size + targets.size > 4294967295)) =
    true := by simp [h]
  simp only [eliminate, this]
  rfl

theorem eliminate_sugars (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (hcols : columns ≤ 4294967295) (hrows : reducers.size + targets.size ≤ 4294967295)
    (hc : columns ≤ limits.columns) (hr : reducers.size + targets.size ≤ limits.rows)
    (hs : sugars ≠ #[]) (hsize : sugars.size ≠ reducers.size + targets.size) (s : MatrixStats) :
    (eliminate field limits columns reducers targets false sugars native independent).run s =
      (.error .dimensions, s) := by
  have h1 : (decide (columns > 4294967295) || decide (reducers.size + targets.size > 4294967295)) =
    false := by simp; omega
  have h2 : (!sugars.isEmpty && sugars.size != reducers.size + targets.size) = true := by
    simp [hsize, Array.isEmpty_iff, hs]
  simp only [eliminate, h1, h2, show ¬columns > limits.columns by omega,
    show ¬reducers.size + targets.size > limits.rows by omega]
  rfl

theorem run_result (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool) :
    (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      independent).result =
      ((eliminate field limits columns reducers targets false sugars native independent).run {}).1 := by
  cases native with
  | true => rw [Hex.Groebner.Elimination.run_spec]; rfl
  | false => rfl

/-- More than `2^32 - 1` columns are rejected with `dimensions` before any
limit is consulted. -/
public theorem run_dimensions_of_columns (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (h : 4294967295 < columns) :
    (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      independent).result = .error .dimensions := by
  rw [run_result, eliminate_columns _ _ _ _ _ _ _ _ h]

/-- More than `2^32 - 1` input rows are rejected with `dimensions` before any
limit is consulted. -/
public theorem run_dimensions_of_rows (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (h : 4294967295 < reducers.size + targets.size) :
    (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      independent).result = .error .dimensions := by
  rw [run_result, eliminate_rows _ _ _ _ _ _ _ _ h]

/-- A nonempty sugar array whose length differs from the number of input rows
is rejected with `dimensions` once the column and row limits admit the shape. -/
public theorem run_dimensions_of_sugars (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (native independent : Bool)
    (hcols : columns ≤ 4294967295) (hrows : reducers.size + targets.size ≤ 4294967295)
    (hc : columns ≤ limits.columns) (hr : reducers.size + targets.size ≤ limits.rows)
    (hs : sugars ≠ #[]) (hsize : sugars.size ≠ reducers.size + targets.size) :
    (Hex.Groebner.Elimination.run field limits columns reducers targets false sugars native
      independent).result = .error .dimensions := by
  rw [run_result, eliminate_sugars _ _ _ _ _ _ _ _ hcols hrows hc hr hs hsize]

end HexGroebnerTheory.Refines.MatrixErrors
