/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.MatrixState
public import HexGroebner.MatrixState
import all HexGroebnerTheory.Refines.MatrixStep
import all HexGroebnerTheory.Refines.MatrixInv
import all HexGroebnerTheory.Refines.MatrixPhases
public import HexGroebnerTheory.Refines.MatrixErrors.Step
import all HexGroebnerTheory.Refines.MatrixErrors.Step
public import HexGroebnerTheory.Refines.Thresholds.Need
public import HexGroebnerTheory.Refines.Thresholds.Gather
import Mathlib.Tactic.SplitIfs

/-! Each phase of the portable matrix continuation keeps its budget.

From a state within budget for a cap `T` (`Budget T s`), one phase never
reports exhaustion and its successor is again within budget. Together with
the error invariant `MatrixErrors.Good`, a completed continuation started
within budget succeeds with its counters below `T` (`finish_ok`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner Hex.Groebner.MatrixState Rows Step Std.Do
open HexGroebnerTheory.Refines.Elimination (total inputRow Inv AllValid order_forIn)

/-- Postcondition of a phase: the successor keeps its budget, and no failure
is an exhaustion. -/
abbrev Room (T : MatrixLimits) : Post PUnit :=
  (fun _ st => ⌜Budget T st⌝, fun e _ => ⌜∀ r, e ≠ .exhausted r⌝, PUnit.unit)

set_option linter.deprecated.syntax false in
theorem step_check (T : MatrixLimits) (s : State) (hphase : s.phase = .check) (hb : Budget T s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  unfold step
  mvcgen
  all_goals subst_vars
  all_goals simp_all [Budget, Below, need, Fits]
  all_goals omega

set_option linter.deprecated.syntax false in
theorem step_validate (T : MatrixLimits) (s : State) (hphase : s.phase = .validate) (hb : Budget T s)
    (hshape : MatrixErrors.Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  obtain ⟨h1, h2, -, hle, hf⟩ := hb
  simp only [Below] at hle
  simp only [need, hphase, Fits] at hf
  have hdone : s.reducers.size + s.targets.size ≤ s.validation →
      Fits T s.stats ⟨s.columns * (s.field.width.bytes + 4) +
        (s.reducers.size + s.targets.size - s.input) * rowWork s.columns + s.columns, 0,
        (s.reducers.size + s.targets.size - s.input) * s.columns,
        s.columns * (s.field.width.bytes + 4) +
          (s.reducers.size + s.targets.size - s.input) * rowBytes s.columns s.field.width.bytes⟩ := by
    intro hle
    rw [rest_le _ hle, rest_le _ hle, rest_le _ hle] at hf
    simp only [Fits]
    omega
  have hrow : (if s.validation < s.reducers.size then s.reducers[s.validation]!
      else s.targets[s.validation - s.reducers.size]!) = inputRow s.reducers s.targets s.validation := rfl
  have hruns := fun (h : s.validation < s.reducers.size + s.targets.size) =>
    runs_validate s.field s.limits s.columns s.validation (inputRow s.reducers s.targets s.validation)
      (hshape.valid _ h)
  have hfit : s.validation < s.reducers.size + s.targets.size →
      Fits s.limits s.stats (validateCost (inputRow s.reducers s.targets s.validation)) := by
    intro hlt
    have hf := hf
    rw [rest_succ _ hlt, rest_succ _ hlt, rest_succ _ hlt] at hf
    simp only [Fits, validateCost, entriesOf, bytesOf] at hf ⊢
    omega
  have hnext : s.validation < s.reducers.size + s.targets.size → ∀ st : MatrixStats,
      Grows s.stats st (validateCost (inputRow s.reducers s.targets s.validation)) →
      Fits T st ⟨rest (fun i => 1 + entriesOf s.reducers s.targets i) (s.validation + 1)
          (s.reducers.size + s.targets.size) + s.columns * (s.field.width.bytes + 4) +
          (s.reducers.size + s.targets.size - s.input) * rowWork s.columns + s.columns,
        rest (entriesOf s.reducers s.targets) (s.validation + 1) (s.reducers.size + s.targets.size),
        (s.reducers.size + s.targets.size - s.input) * s.columns,
        rest (bytesOf s.reducers s.targets) (s.validation + 1)
          (s.reducers.size + s.targets.size) + s.columns * (s.field.width.bytes + 4) +
          (s.reducers.size + s.targets.size - s.input) * rowBytes s.columns s.field.width.bytes⟩ := by
    intro hlt st hg
    have hf := hf
    rw [rest_succ _ hlt, rest_succ _ hlt, rest_succ _ hlt] at hf
    simp only [Fits, Grows, validateCost, entriesOf, bytesOf] at hf hg ⊢
    omega
  unfold step
  mvcgen
  all_goals subst_vars
  all_goals simp_all only [reduceCtorEq]
  case vc6.h_2.isTrue =>
    exact ⟨h1, h2, by simp, hle, by simpa [need] using hdone⟩
  case vc7.h_2.isFalse =>
    have hlt := Nat.lt_of_not_le ‹_›
    simp only [liftPre]
    split
    · rename_i r st hr
      have hg := (hruns hlt).grows (hfit hlt) hr
      mvcgen
      exact ⟨h1, h2, by simp +zetaDelta [hphase], hle, by simpa +zetaDelta [need, hphase] using hnext hlt _ hg⟩
    · rename_i e st hr
      exact ((hruns hlt).not_error (hfit hlt) hr).elim

set_option linter.deprecated.syntax false in
theorem step_workspace (T : MatrixLimits) (s : State) (hphase : s.phase = .workspace) (hb : Budget T s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  obtain ⟨h1, h2, -, hle, hf⟩ := hb
  simp only [Below] at hle
  simp only [need, hphase, Fits] at hf
  have hb1 := runs_packedBytes s.limits (s.columns * (s.field.width.bytes + 4))
  have hf1 : Fits s.limits s.stats { packedBytes := s.columns * (s.field.width.bytes + 4) } := by
    simp only [Fits]; omega
  have hw1 := runs_work s.limits (s.columns * (s.field.width.bytes + 4))
  have hf2 : ∀ st, Grows s.stats st { packedBytes := s.columns * (s.field.width.bytes + 4) } →
      Fits s.limits st { work := s.columns * (s.field.width.bytes + 4) } := by
    intro st hg; simp only [Fits, Grows] at hg ⊢; omega
  have hf3 : ∀ st st', Grows s.stats st { packedBytes := s.columns * (s.field.width.bytes + 4) } →
      Grows st st' { work := s.columns * (s.field.width.bytes + 4) } →
      Fits T st' ⟨(s.reducers.size + s.targets.size - s.input) * rowWork s.columns + s.columns, 0,
        (s.reducers.size + s.targets.size - s.input) * s.columns,
        (s.reducers.size + s.targets.size - s.input) * rowBytes s.columns s.field.width.bytes⟩ := by
    intro st st' hg hg'; simp only [Fits, Grows] at hg hg' ⊢; omega
  unfold step work
  mvcgen
  all_goals subst_vars
  all_goals simp_all only [reduceCtorEq]
  all_goals try (intro r; simp; done)
  all_goals simp only [liftPre]
  all_goals split
  all_goals try (rename_i e st hr; exact (hb1.not_error hf1 hr).elim)
  all_goals rename_i r st hr
  all_goals have hg := hb1.grows hf1 hr
  all_goals mvcgen
  all_goals simp only [liftPre]
  all_goals split
  all_goals try (rename_i e st' hr'; exact (hw1.not_error (hf2 _ hg) hr').elim)
  all_goals rename_i r' st' hr'
  all_goals have hg' := hw1.grows (hf2 _ hg) hr'
  all_goals mvcgen
  all_goals exact ⟨h1, h2, by simp +zetaDelta, hle, by simpa +zetaDelta [need] using hf3 _ _ hg hg'⟩

set_option linter.deprecated.syntax false in
theorem step_order (T : MatrixLimits) (s : State) (hphase : s.phase = .order) (hb : Budget T s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  obtain ⟨h1, h2, -, hle, hf⟩ := hb
  simp only [Below] at hle
  simp only [need, hphase, Fits] at hf
  have hw1 := runs_work s.limits s.columns
  have hf1 : Fits s.limits s.stats { work := s.columns } := by simp only [Fits]; omega
  have hf2 : ∀ st, Grows s.stats st { work := s.columns } → Fits T st {} := by
    intro st hg; simp only [Fits, Grows] at hg ⊢; omega
  have hf0 : Fits T s.stats {} := by simp only [Fits]; omega
  unfold step work
  mvcgen
  all_goals subst_vars
  all_goals simp_all only [reduceCtorEq]
  case vc17.h_7.isFalse =>
    exact ⟨h1, h2, by simp +zetaDelta, hle, by simpa +zetaDelta [need] using hf0⟩
  case vc16.h_7.isTrue =>
    simp only [liftPre]
    split
    · rename_i r st hr
      have hg := hw1.grows hf1 hr
      have hf3 := hf2 _ hg
      mvcgen invariants
      · (fun _ st' => ⌜Fits T st'.stats {} ∧ Below T st'.limits ∧ st'.columns ≤ st'.limits.columns ∧
          st'.reducers.size + st'.targets.size ≤ st'.limits.rows⌝,
          fun e _ => ⌜∀ r, e ≠ .exhausted r⌝, PUnit.unit)
      all_goals try exact ExceptConds.entails.refl _
      all_goals simp_all +zetaDelta [Budget, Below, need]
    · rename_i e st hr
      exact (hw1.not_error hf1 hr).elim

theorem mul_split {a b : Nat} (X : Nat) (h : a < b) : (b - a) * X = (b - a - 1) * X + X := by
  obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
  rw [hk, Nat.succ_mul]; simp

theorem bytes_le {field : PrimeField} {columns : Nat} {r : SparseRow} (hv : RowValid field columns r) :
    r.columns.size + r.coefficients.size ≤ columns * (4 + field.width.bytes) := by
  rw [hv.columns_size, hv.coefficients_size]
  have := Nat.mul_le_mul_right (4 + field.width.bytes) (MatrixErrors.size_le hv)
  rw [Nat.mul_add, Nat.mul_comm r.size 4] at this
  exact this

theorem scanWork_le (C : Nat) (st : Native.Scan.State) : scanWork C st ≤ C * C + C + 64 := by
  unfold scanWork
  have := Nat.mul_le_mul_right C
    (Nat.sub_le (C - st.column) (if st.pending = 0 then 0 else 1) |>.trans (Nat.sub_le C st.column))
  omega

set_option linter.deprecated.syntax false in
theorem step_input (T : MatrixLimits) (s : State) (hphase : s.phase = .input) (hb : Budget T s)
    (hshape : MatrixErrors.Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  obtain ⟨h1, h2, -, hle, hf⟩ := hb
  simp only [Below] at hle
  simp only [need, hphase, Fits] at hf
  have hK := mul_split (rowWork s.columns) (a := s.input) (b := s.reducers.size + s.targets.size)
  have hE := mul_split s.columns (a := s.input) (b := s.reducers.size + s.targets.size)
  have hQ := mul_split (rowBytes s.columns s.field.width.bytes) (a := s.input)
    (b := s.reducers.size + s.targets.size)
  have hK' : rowWork s.columns = s.columns * s.columns + 4 * s.columns + 53377 := rfl
  have hQ' : rowBytes s.columns s.field.width.bytes = s.columns * (4 + s.field.width.bytes) + 32768 := rfl
  have hsz : s.input < s.reducers.size + s.targets.size →
      (inputRow s.reducers s.targets s.input).size ≤ s.columns :=
    fun h => MatrixErrors.size_le (hshape.valid _ h)
  have hby : s.input < s.reducers.size + s.targets.size →
      (inputRow s.reducers s.targets s.input).columns.size +
        (inputRow s.reducers s.targets s.input).coefficients.size ≤ s.columns * (4 + s.field.width.bytes) :=
    fun h => bytes_le (hshape.valid _ h)
  have hrow : (if s.input ≥ s.reducers.size then s.targets[s.input - s.reducers.size]!
      else s.reducers[s.input]!) = inputRow s.reducers s.targets s.input := by
    unfold inputRow; split <;> split <;> first | rfl | omega
  have hprep : ∀ (out : SparseRow) st,
      (Matrix.preparePivot s.field s.limits s.columns
        ⟨out.columns, out.coefficients, s.sugars[s.input]?.getD 0⟩ st).work ≤ 53250 ∧
      (Matrix.preparePivot s.field s.limits s.columns
        ⟨out.columns, out.coefficients, s.sugars[s.input]?.getD 0⟩ st).packedBytes ≤ 32768 :=
    fun _ _ => preparePivot_bound _ _ _ _ _
  unfold step work install zeroRow completeRow isTarget takeDense
  mvcgen
  all_goals subst_vars
  all_goals simp_all only [reduceCtorEq]
  case vc10.h_4.isTrue =>
    exact ⟨h1, h2, by simp, hle, by simp only [need, Fits]; omega⟩
  case vc11.h_4.isFalse =>
    have hlt := Nat.lt_of_not_le ‹_›
    have hK1 := hK hlt
    have hE1 := hE hlt
    have hQ1 := hQ hlt
    have hsz1 := hsz hlt
    have hby1 := hby hlt
    simp only [liftPre]
    split
    · rename_i r st hr
      have hg := (runs_work _ _).grows (by simp only [Fits] at *; omega) hr
      simp only [Grows] at hf hg
      mvcgen
      case vc1.h_1.isTrue =>
        refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
        simp +zetaDelta only [need, Fits, Nat.sub_add_eq, rowWork, rowBytes]
        omega
      case vc2.h_1.isFalse.isTrue =>
        simp only [decide_eq_true_eq] at *
        simp only [liftPre]
        split
        · rename_i a st2 hr2
          have hg2 := (runs_inverse _ _ _).grows (by simp +zetaDelta only [Fits]; omega) hr2
          simp +zetaDelta only [Grows] at hg2
          mvcgen
          simp only [liftPre]
          split
          · rename_i out st3 hr3
            rw [hrow] at hr3
            have hg3 := (runs_scaleSparse _ _ _ _).grows
              (by simp +zetaDelta only [Fits, scaleCost]; omega) hr3
            simp +zetaDelta only [Grows, scaleCost] at hg3
            have hp := hprep out st3
            mvcgen
            all_goals refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
            all_goals simp +zetaDelta only [need, Fits, Nat.sub_add_eq, rowWork, rowBytes,
              Matrix.cacheStats]
            all_goals omega
          · rename_i e st3 hr3
            rw [hrow] at hr3
            exact ((runs_scaleSparse _ _ _ _).not_error
              (by simp +zetaDelta only [Fits, scaleCost]; omega) hr3).elim
        · rename_i e st2 hr2
          exact ((runs_inverse _ _ _).not_error (by simp +zetaDelta only [Fits]; omega) hr2).elim
      case vc3.h_1.isFalse.isFalse =>
        simp only [decide_eq_true_eq] at *
        simp only [liftPre]
        split
        · rename_i u st2 hr2
          rw [hrow] at hr2
          have hg2 := (runs_work _ _).grows (by simp +zetaDelta only [Fits]; omega) hr2
          simp +zetaDelta only [Grows] at hg2
          simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
          mvcgen
          refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
          simp +zetaDelta only [need, Fits, rowWork, rowBytes]
          rename State => s
          generalize hS : scanWork _ _ = X
          have hX := hS ▸ scanWork_le s.columns _
          omega
        · rename_i e st2 hr2
          rw [hrow] at hr2
          exact ((runs_work _ _).not_error (by simp +zetaDelta only [Fits]; omega) hr2).elim
    · rename_i e st hr
      exact ((runs_work _ _).not_error (by simp only [Fits] at *; omega) hr).elim

theorem pivot_size {field : PrimeField} {columns : Nat} {slots : ByteArray}
    {pivots : Array Native.Scan.Pivot} (ht : PivotTable field columns slots pivots) (i : Nat) :
    (pivots[i]!).columns.size / 4 ≤ columns := by
  by_cases hi : i < pivots.size
  · exact MatrixErrors.size_le (ht.valid i hi)
  · rw [getElem!_neg pivots i hi]
    exact Nat.zero_le _

open Elimination in
set_option linter.deprecated.syntax false in
theorem step_scan (T : MatrixLimits) (s : State) (hphase : s.phase = .scan) (hb : Budget T s) (hinv : Inv s)
    (hfuel : MatrixErrors.Fuel s) (hshape : MatrixErrors.Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  obtain ⟨h1, h2, -, hle, hf⟩ := hb
  simp only [Below] at hle
  simp only [need, hphase, Fits, rowWork, rowBytes] at hf
  simp only [Elimination.Inv, hphase] at hinv
  obtain ⟨_, hvalid, hcore, hscan⟩ := hinv
  simp only [MatrixErrors.Fuel, hphase] at hfuel
  obtain ⟨-, -, hcu, hfa⟩ := hfuel
  have hsc := hscan.2.2.2
  have hsz : s.scan.dense.size = s.columns * s.field.width.bytes := hsc.size
  have hdim : s.scan.dense.size / Native.width s.field.modulus.toNat = s.columns := by
    rw [native_width, hsz]
    cases s.field.width <;> simp [Width.bytes]
  have hout := scanRows_spec s.field s.columns s.slots s.nativePivots s.densePivots false s.scan
    (s.limits.work - s.stats.work) hsz
  have hS : ∀ i < s.nativePivots.size,
      rowVec s.field (nativeRow s.nativePivots[i]!) ∈ pivotSpan s := by
    intro i hi
    have hi' : i < s.pivots.size := hcore.native_size ▸ hi
    rw [hcore.native i hi']
    exact Submodule.subset_span ⟨i, ⟨Nat.zero_le _, hi'⟩, rfl⟩
  have hcount : s.nativePivots.size ≤ 4294967295 := by
    have := hcore.native_size; have := hcore.size_le; have := hcore.bound; have := hscan.1
    have := hshape.rows
    simp only [total] at *; omega
  have hprog := MatrixErrors.scan_progress s.field s.columns s.slots s.nativePivots (pivotSpan s)
    (rowVec s.field (rowOf s)) s.scan (s.limits.work - s.stats.work) hcore.table hS hsc
    hshape.columns hcount hcu hfa
  have hspec := (scan_spec s.field.modulus s.slots s.nativePivots.size (fun i => s.nativePivots[i]!)
    s.scan 4096 (s.limits.work - s.stats.work) (hdim ▸ fun i => pivot_size hcore.table i)
    (hdim ▸ hsc.last_lt) (by rw [hdim]; omega)) True.intro
  rw [hdim] at hspec
  simp only [Native.Scan.portable] at hout hprog
  generalize Native.Scan.portableWith s.field.modulus s.slots s.nativePivots.size
    (fun i => s.nativePivots[i]!) s.scan 4096 (s.limits.work - s.stats.work) 0 false = P
    at hout hprog hspec
  obtain ⟨hP2, hPw, hPl⟩ : P.status ≠ 2 ∧
      P.work + scanWork s.columns P.state ≤ scanWork s.columns s.scan ∧ P.state.last < s.columns :=
    hspec
  have hm := Nat.mul_le_mul_right (4 + s.field.width.bytes)
    (show P.state.last + 1 - (P.state.leading - 1) ≤ s.columns by omega)
  unfold step work zeroRow completeRow isTarget takeScan
  mvcgen
  all_goals subst_vars
  all_goals try (simp only [hphase, reduceCtorEq] at *; done)
  case vc12.h_5.isTrue => intro r; simp
  case vc13.h_5.isFalse =>
    simp only [liftPre]
    split
    · rename_i r st hr
      have hg := (runs_work _ _).grows (by simp +zetaDelta only [Fits]; omega) hr
      simp +zetaDelta only [Grows] at hg hr
      mvcgen
      all_goals try (intro r; simp; done)
      case vc1.h_1.isTrue =>
        exact (hP2 (beq_iff_eq.mp ‹(_ == 2) = true›)).elim
      case vc2.h_1.isFalse.isTrue =>
        have h3 := beq_iff_eq.mp ‹(_ == 3) = true›
        rcases hprog.1 with h | h | h <;>
          exact absurd ((congrArg UInt8.toNat h).symm.trans h3) (by decide)
      case vc5.h_1.isFalse.isFalse.isFalse.isFalse.isTrue.isTrue =>
        refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
        simp +zetaDelta only [need, Fits, Nat.sub_add_eq, rowWork, rowBytes]
        omega
      case vc8.h_1.isFalse.isFalse.isFalse.isFalse.isFalse =>
        have hph : _ = Phase.scan := ‹_ = Phase.scan›
        refine ⟨h1, h2, by simp +zetaDelta [hph], hle, ?_⟩
        simp +zetaDelta only [need, Fits, rowWork, rowBytes, hph]
        omega
      case vc6.h_1.isFalse.isFalse.isFalse.isFalse.isTrue.isFalse.isTrue =>
        simp only [liftPre]
        split
        · rename_i r2 st2 hr2
          have hg2 := (runs_work _ _).grows (by simp +zetaDelta only [Fits]; omega) hr2
          simp +zetaDelta only [Grows] at hg2
          mvcgen
          refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
          simp +zetaDelta only [need, Fits, rowWork, rowBytes]
          omega
        · rename_i e st2 hr2
          exact ((runs_work _ _).not_error (by simp +zetaDelta only [Fits]; omega) hr2).elim
      case vc7.h_1.isFalse.isFalse.isFalse.isFalse.isTrue.isFalse.isFalse =>
        simp only [liftPre]
        split
        · rename_i a st2 hr2
          have hg2 := (runs_inverse _ _ _).grows (by simp +zetaDelta only [Fits]; omega) hr2
          simp +zetaDelta only [Grows] at hg2
          mvcgen
          simp only [liftPre]
          split
          · rename_i r3 st3 hr3
            have hg3 := (runs_work _ _).grows (by simp +zetaDelta only [Fits]; omega) hr3
            simp +zetaDelta only [Grows] at hg3
            mvcgen
            refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
            simp +zetaDelta only [need, Fits, rowWork, rowBytes]
            omega
          · rename_i e st3 hr3
            exact ((runs_work _ _).not_error (by simp +zetaDelta only [Fits]; omega) hr3).elim
        · rename_i e st2 hr2
          exact ((runs_inverse _ _ _).not_error (by simp +zetaDelta only [Fits]; omega) hr2).elim
    · rename_i e st hr
      exact ((runs_work _ _).not_error (by simp +zetaDelta only [Fits]; omega) hr).elim

open Elimination in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 1600000 in
theorem step_gather (T : MatrixLimits) (s : State) (hphase : s.phase = .gather) (hb : Budget T s) (hinv : Inv s)
    (hfuel : MatrixErrors.Fuel s) (hshape : MatrixErrors.Shape s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  obtain ⟨h1, h2, -, hle, hf⟩ := hb
  simp only [Below] at hle
  simp only [need, hphase, Fits, rowWork, rowBytes] at hf
  simp only [Elimination.Inv, hphase] at hinv
  obtain ⟨_, hvalid, hcore, -, -, -, d, hdlt, -, -, -, -, -, -, hlast, -, hif, hgi⟩ := hinv
  simp only [MatrixErrors.Fuel, hphase] at hfuel
  obtain ⟨-, hcur, -⟩ := hfuel
  have hfac := MatrixErrors.inverse_bounds s d hif
  have hprog := MatrixErrors.gather_progress s.field s.columns d s.leading s.gather (s.scan.last + 1)
    (s.limits.outputEntries - s.stats.outputEntries) (s.limits.packedBytes - s.stats.packedBytes)
    (s.limits.work - s.stats.work) s.inverse hfac.1 hfac.2 hgi hdlt (by omega) hcur
    hshape.workspace hshape.columns
  have hw : Native.width s.field.modulus.toNat = s.field.width.bytes := by
    rw [native_width]
  have hspec := (gather_spec s.field.modulus s.gather (s.scan.last + 1) 4096
    (s.limits.outputEntries - s.stats.outputEntries) (s.limits.packedBytes - s.stats.packedBytes)
    (s.limits.work - s.stats.work) s.inverse (by omega) (by rw [hw]; omega) (by omega)) True.intro
  generalize hOdef : Native.Gather.portable s.field.modulus s.gather (s.scan.last + 1) 4096
    (s.limits.outputEntries - s.stats.outputEntries) (s.limits.packedBytes - s.stats.packedBytes)
    (s.limits.work - s.stats.work) s.inverse = O at hprog hspec
  obtain ⟨hO2, hO3, hO4, hO5⟩ : O.status ≠ 2 ∧ O.status ≠ 3 ∧ O.status ≠ 4 ∧
      (O.status ≠ 5 → O.entries + (s.scan.last + 1 - O.state.cursor) ≤ s.scan.last + 1 - s.gather.cursor ∧
        O.bytes = O.entries * (4 + Native.width s.field.modulus.toNat) ∧ O.work ≤ O.entries) := hspec
  rw [hw] at hO5
  have h5 : O.status ≠ 5 := by
    rcases hprog.1 with h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨hOe, hOb, hOw⟩ := hO5 h5
  have hm := Nat.mul_le_mul_right (4 + s.field.width.bytes) hOe
  rw [Nat.add_mul] at hm
  have hprep : ∀ st, (Matrix.preparePivot s.field s.limits s.columns
      ⟨O.state.columns, O.state.coefficients, s.sugar⟩ st).work ≤ 53250 ∧
      (Matrix.preparePivot s.field s.limits s.columns
        ⟨O.state.columns, O.state.coefficients, s.sugar⟩ st).packedBytes ≤ 32768 :=
    fun _ => preparePivot_bound _ _ _ _ _
  have hprep' : ∀ st, let src : Native.Scan.Pivot :=
      ⟨(if false = true then Native.Gather.gather s.field.modulus s.gather (s.scan.last + 1) 4096
        (s.limits.outputEntries - s.stats.outputEntries) (s.limits.packedBytes - s.stats.packedBytes)
        (s.limits.work - s.stats.work) s.inverse else O).state.columns,
       (if false = true then Native.Gather.gather s.field.modulus s.gather (s.scan.last + 1) 4096
        (s.limits.outputEntries - s.stats.outputEntries) (s.limits.packedBytes - s.stats.packedBytes)
        (s.limits.work - s.stats.work) s.inverse else O).state.coefficients, s.sugar⟩
      (Matrix.preparePivot s.field s.limits s.columns src st).work ≤ 53250 ∧
      (Matrix.preparePivot s.field s.limits s.columns src st).packedBytes ≤ 32768 :=
    fun _ => preparePivot_bound _ _ _ _ _
  unfold step work install completeRow isTarget takeGather
  mvcgen
  all_goals subst_vars
  all_goals try (simp only [hphase, reduceCtorEq] at *; done)
  all_goals try (intro r; simp; done)
  case vc15.h_6.isFalse =>
    simp only [liftPre]
    split
    · rename_i r1 st1 hr1
      have hg1 := (runs_outputEntries _ _).grows (by simp +zetaDelta only [Fits, Bool.false_eq_true, ite_false]; omega) hr1
      simp +zetaDelta only [Grows, Bool.false_eq_true, ite_false] at hg1
      mvcgen
      simp only [liftPre]
      split
      · rename_i r2 st2 hr2
        have hg2 := (runs_packedBytes _ _).grows (by simp +zetaDelta only [Fits, Bool.false_eq_true, ite_false]; omega) hr2
        simp +zetaDelta only [Grows, Bool.false_eq_true, ite_false] at hg2
        mvcgen
        simp only [liftPre]
        split
        · rename_i r3 st3 hr3
          have hg3 := (runs_work _ _).grows (by simp +zetaDelta only [Fits, Bool.false_eq_true, ite_false]; omega) hr3
          simp +zetaDelta only [Grows, Bool.false_eq_true, ite_false] at hg3
          mvcgen
          all_goals try (intro r; simp; done)
          case vc1.h_1.isTrue => exact (hO2 (beq_iff_eq.mp ‹(_ == 2) = true›)).elim
          case vc2.h_1.isFalse.isTrue => exact (hO3 (beq_iff_eq.mp ‹(_ == 3) = true›)).elim
          case vc3.h_1.isFalse.isFalse.isTrue => exact (hO4 (beq_iff_eq.mp ‹(_ == 4) = true›)).elim
          case vc7.h_1.isFalse.isFalse.isFalse.isFalse.isFalse.isFalse.isTrue.isTrue =>
            refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
            simp +zetaDelta only [need, Fits, Nat.sub_add_eq, rowWork, rowBytes]
            omega
          case vc8.h_1.isFalse.isFalse.isFalse.isFalse.isFalse.isFalse.isTrue.isFalse =>
            have hp := hprep st3
            have hp' := hprep' st3
            refine ⟨h1, h2, by simp +zetaDelta, hle, ?_⟩
            simp +zetaDelta only [need, Fits, Nat.sub_add_eq, rowWork, rowBytes,
              Matrix.cacheStats]
            omega
          case vc9.h_1.isFalse.isFalse.isFalse.isFalse.isFalse.isFalse.isFalse =>
            have hph : _ = Phase.gather := ‹_ = Phase.gather›
            refine ⟨h1, h2, by simp +zetaDelta [hph], hle, ?_⟩
            simp +zetaDelta only [need, Fits, rowWork, rowBytes, hph, Bool.false_eq_true, ite_false]
            omega
        · rename_i e st3 hr3
          exact ((runs_work _ _).not_error (by simp +zetaDelta only [Fits, Bool.false_eq_true, ite_false]; omega) hr3).elim
      · rename_i e st2 hr2
        exact ((runs_packedBytes _ _).not_error (by simp +zetaDelta only [Fits, Bool.false_eq_true, ite_false]; omega) hr2).elim
    · rename_i e st1 hr1
      exact ((runs_outputEntries _ _).not_error (by simp +zetaDelta only [Fits, Bool.false_eq_true, ite_false]; omega) hr1).elim

set_option linter.deprecated.syntax false in
theorem step_room (T : MatrixLimits) (s : State) (hphase : s.phase ≠ .done) (hb : Budget T s)
    (hg : MatrixErrors.Good s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜s = st⌝) (Room T) := by
  obtain ⟨hinv, hfuel, hshape⟩ := hg
  cases hp : s.phase
  · exact step_check T s hp hb
  · exact step_validate T s hp hb hshape
  · exact step_workspace T s hp hb
  · exact step_input T s hp hb hshape
  · exact step_scan T s hp hb hinv hfuel hshape
  · exact step_gather T s hp hb hinv hfuel hshape
  · exact step_order T s hp hb
  · exact absurd hp hphase

theorem step_budget (T : MatrixLimits) (s : State) (hphase : s.phase ≠ .done) (hb : Budget T s)
    (hg : MatrixErrors.Good s) :
    match (step false).run s with
    | (.ok _, out) => Budget T out
    | (.error e, _) => ∀ r, e ≠ .exhausted r := by
  have h := step_room T s hphase hb hg
  rw [Triple.iff] at h
  have result := h s rfl
  cases hr : (step false).run s with
  | mk value st =>
    change step false s = (value, st) at hr
    cases value <;> simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] using result

/-- One phase of the portable continuation keeps the budget. -/
theorem phase_budget (T : MatrixLimits) (s : State) (hb : Budget T s) (hg : MatrixErrors.Good s) :
    Budget T (advancePhase s false) := by
  by_cases hdone : s.phase = .done
  · have : (s.phase == .done) = true := by rw [hdone]; rfl
    simpa [advancePhase, this, Id.run, Pure.pure] using hb
  · have : (s.phase == .done) = false := by
      cases h : s.phase <;> simp_all <;> rfl
    have hs := step_budget T s hdone hb hg
    have hx := MatrixErrors.step_safe s hg.1 hg.2.1 hg.2.2 hdone
    cases hr : (step false).run s with
    | mk r out =>
      rw [hr] at hs hx
      change step false s = (r, out) at hr
      cases r with
      | ok u =>
        simp only [advancePhase, Id.run, ExceptT.run, this, hr]
        exact hs
      | error e =>
        obtain ⟨r, rfl, -⟩ := hx
        exact absurd rfl (hs r)

/-- Budget and the error invariant together. -/
def Within (T : MatrixLimits) (s : State) : Prop := Budget T s ∧ MatrixErrors.Good s

theorem phase_within (T : MatrixLimits) (s : State) (h : Within T s) : Within T (advancePhase s false) :=
  ⟨phase_budget T s h.1 h.2, MatrixErrors.phase_good s h.2⟩

set_option linter.deprecated.syntax false in
theorem advance_within (T : MatrixLimits) (s : State) (steps : Nat) (h : Within T s) :
    Within T (advancePortable s steps) := by
  have : Triple (m := Id) (advanceWith s steps false) ⌜True⌝
      (PostCond.noThrow fun out => ⌜Within T out⌝) := by
    unfold advanceWith
    dsimp only [Id.run]
    mvcgen invariants
    · ⟨fun ⟨_, out⟩ => ⌜Within T out⌝, ExceptConds.false⟩
    all_goals simp_all [phase_within]
  exact this True.intro

set_option linter.deprecated.syntax false in
theorem finish_within (T : MatrixLimits) (s : State) (quantum : Nat) (h : Within T s) :
    Within T (finishState quantum s false) := by
  have : Triple (m := Id) (finishState quantum s false) ⌜True⌝
      (PostCond.noThrow fun out => ⌜Within T out⌝) := by
    unfold finishState
    dsimp only [Id.run]
    mvcgen invariants
    · ⟨fun ⟨_, out⟩ => ⌜Within T out⌝, ExceptConds.false⟩
    all_goals simp_all [advance_within]
  exact this True.intro

/-- A completed portable continuation started within budget succeeds, and its
four bounded counters stay within the cap `T`. -/
public theorem finish_ok (T : MatrixLimits) (field : PrimeField) (limits : MatrixLimits) (columns : Nat)
    (reducers targets : Array SparseRow) (sugars : Array Nat) (independent : Bool)
    (hinput : MatrixErrors.Admissible field columns reducers targets sugars)
    (hb : Budget T (start field limits columns reducers targets sugars independent))
    (quantum : Nat) :
    (∃ v, (finishWith quantum (start field limits columns reducers targets sugars independent)
      false).1 = .ok v) ∧
    Fits T (finishWith quantum (start field limits columns reducers targets sugars independent)
      false).2 {} := by
  have hgood : MatrixErrors.Good (start field limits columns reducers targets sugars independent) :=
    ⟨Elimination.start_inv .., by simp [MatrixErrors.Fuel, start], MatrixErrors.start_shape hinput⟩
  have hfin := finish_within T _ quantum ⟨hb, hgood⟩
  have hsome := finishState_result _ quantum false
    (start_valid field limits columns reducers targets sugars independent)
  have hdone := finishState_done _ quantum false
    (start_geometry field limits columns reducers targets sugars independent)
  simp only [finishWith]
  generalize finishState quantum (start field limits columns reducers targets sugars independent)
    false = out at hfin hsome hdone
  obtain ⟨⟨-, -, hres, -, hfit⟩, -⟩ := hfin
  refine ⟨?_, by simpa [need, hdone] using hfit⟩
  cases hr : out.result with
  | none => simp [hr] at hsome
  | some x =>
    cases x with
    | ok v => exact ⟨v, rfl⟩
    | error e => exact absurd hr (hres hdone e)

theorem rest_bytes {field : PrimeField} {columns : Nat} {reducers targets : Array SparseRow}
    {sugars : Array Nat} (h : MatrixErrors.Admissible field columns reducers targets sugars) :
    rest (bytesOf reducers targets) 0 (reducers.size + targets.size) =
      entries reducers targets * (4 + field.width.bytes) := by
  have hv := (MatrixErrors.start_shape (limits := {}) (independent := false) h).valid
  unfold entries rest
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hr : RowValid field columns (inputRow reducers targets i) :=
    hv i (by change i < reducers.size + targets.size; exact (Finset.mem_Ico.mp hi).2)
  simp only [bytesOf, entriesOf]
  rw [hr.columns_size, hr.coefficients_size]
  rw [Nat.mul_add, Nat.mul_comm _ 4]

/-- The start state is within budget for the threshold of its input. -/
public theorem start_budget {field : PrimeField} {limits : MatrixLimits} {columns : Nat}
    {reducers targets : Array SparseRow} {sugars : Array Nat} {independent : Bool}
    (h : MatrixErrors.Admissible field columns reducers targets sugars)
    (hl : Exceeds limits (threshold field columns reducers targets)) :
    Budget (threshold field columns reducers targets)
      (start field limits columns reducers targets sugars independent) := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨h1, h2, by simp [start], h3, ?_⟩
  have hb := rest_bytes h
  simp only [Fits, need, start, rest_one, threshold, entries, Nat.sub_zero] at hb ⊢
  simp only [hb]
  omega

/--
info: 'HexGroebnerTheory.Refines.Thresholds.finish_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finish_ok

end HexGroebnerTheory.Refines.Thresholds
