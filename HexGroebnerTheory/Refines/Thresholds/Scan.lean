/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeScan
public import Std.Do
import Mathlib.Tactic.SplitIfs
meta import Std.Tactic.Do

@[expose] public section

/-! Work bound of one bounded scan call.

With pivots of at most `C` entries over `C` columns, a portable scan call never
reports work exhaustion when its allowance covers `scanWork C st`, and the
potential `scanWork` drops by at least the work it charges (`scan_spec`). -/

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner

theorem rowSize_eq {w : Nat} {p : Native.Scan.Pivot} {n : Nat}
    (h : Native.Scan.rowSize w p = some n) : n = p.columns.size / 4 ∧ 0 < n := by
  unfold Native.Scan.rowSize at h
  by_cases h' : (p.columns.size % 4 != 0 || p.coefficients.size != p.columns.size / 4 * w ||
      p.columns.size / 4 == 0 || p.columns.size / 4 > 4294967295) = true
  · simp only [h', ite_true, reduceCtorEq] at h
  · simp only [h', Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, not_or] at h'
    exact ⟨rfl, by omega⟩

theorem rowSize_le {w C i n : Nat} {pivotAt : Nat → Native.Scan.Pivot}
    (hsize : ∀ i, (pivotAt i).columns.size / 4 ≤ C)
    (h : Native.Scan.rowSize w (pivotAt i) = some n) : n ≤ C ∧ 0 < n := by
  obtain ⟨h1, h2⟩ := rowSize_eq h
  exact ⟨h1 ▸ hsize i, h2⟩

theorem col_mul {a C : Nat} (h : a < C) : a * C + C ≤ C * C := by
  have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

/-- Work still chargeable by a scan over `columns` columns whose pivots have at
most `columns` entries: the unreserved columns below `columns + 64`, and one
pivot row per column not yet passed. -/
def scanWork (columns : Nat) (st : Native.Scan.State) : Nat :=
  (columns + 64 - st.chargedUntil) +
    (columns - st.column - (if st.pending = 0 then 0 else 1)) * columns

set_option maxHeartbeats 20000000 in
set_option linter.deprecated.syntax false in
open Std.Do in
/-- A portable scan call whose allowance covers `scanWork` never reports work
exhaustion, charges at most the drop of `scanWork`, and keeps `last` in range. -/
theorem scan_spec (modulus : UInt64) (slots : ByteArray) (count : Nat)
    (pivotAt : Nat → Native.Scan.Pivot) (st : Native.Scan.State) (quantum work : Nat)
    (hsize : ∀ i, (pivotAt i).columns.size / 4 ≤ st.dense.size / Native.width modulus.toNat)
    (hlast : st.last < st.dense.size / Native.width modulus.toNat)
    (hwork : scanWork (st.dense.size / Native.width modulus.toNat) st ≤ work) :
    Std.Do.Triple (m := Id)
      (Native.Scan.portableWith modulus slots count pivotAt st quantum work 0 false)
      ⌜True⌝ (PostCond.noThrow fun out => ⌜out.status ≠ 2 ∧
        out.work + scanWork (st.dense.size / Native.width modulus.toNat) out.state ≤
          scanWork (st.dense.size / Native.width modulus.toNat) st ∧
        out.state.last < st.dense.size / Native.width modulus.toNat⌝) := by
  unfold Native.Scan.portableWith
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜r.status ≠ 2 ∧ r.work + scanWork (st.dense.size / Native.width modulus.toNat) r.state ≤ scanWork (st.dense.size / Native.width modulus.toNat) st ∧
        r.state.last < st.dense.size / Native.width modulus.toNat⌝)
      (onContinue := fun _ out => ⌜out.status = 0 ∧ out.work + scanWork (st.dense.size / Native.width modulus.toNat) out.state ≤ scanWork (st.dense.size / Native.width modulus.toNat) st ∧
        out.state.last < st.dense.size / Native.width modulus.toNat⌝)
  case vc1.isTrue => exact ⟨by decide, by omega, hlast⟩
  case vc28.isFalse.pre => left; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hlast]
  case vc29.isFalse.post.success.h_1 =>
    rename_i r a hra hI
    obtain ⟨h, -⟩ | ⟨a', ha', -, hs⟩ := hI
    · rw [h] at hra; cases hra
    · rw [ha'] at hra; cases hra; exact hs
  case vc30.isFalse.post.success.h_2 =>
    rename_i r hr hI
    obtain ⟨-, h0, hw, hl⟩ | ⟨a, ha, -⟩ := hI
    · exact ⟨by rw [h0]; decide, hw, hl⟩
    · rw [ha] at hr; cases hr
  all_goals rcases ‹_ ∨ _› with ⟨-, h0, hw, hl⟩ | ⟨_, -, hF, -⟩
  all_goals try (cases hF; done)
  all_goals first
    | (left; refine ⟨trivial, ?_, ?_, ?_⟩)
    | (right; refine ⟨_, rfl, trivial, ?_, ?_, ?_⟩)
  all_goals generalize st.dense.size / Native.width modulus.toNat = C at *
  all_goals simp only [scanWork, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq, ne_eq, not_or, not_and, Nat.not_lt, ge_iff_le, gt_iff_lt, Nat.sub_mul, Nat.add_mul,
    Nat.one_mul, Nat.sub_zero, reduceCtorEq, not_false_eq_true, Nat.not_le, ↓reduceIte, Decidable.not_not] at *
  all_goals try decide
  all_goals try (have := rowSize_le hsize ‹_›)
  all_goals try (have := col_mul (C := C) (‹_ < C ∧ _›).1)
  all_goals try (by_cases hst : st.pending = 0 <;> simp only [hst, ↓reduceIte] at hwork hw ⊢ <;>
    (repeat' split at hw) <;> (repeat' split) <;> omega)
  all_goals
    try (rcases ‹_ ∨ ∃ _, _› with _ | ⟨_, _, hF, _⟩ <;> try (simp at hF; done))
    try simp only [Nat.min_def] at *
    split_ifs at * <;> first | omega | exact absurd ‹Native.read slots 4 _ = 0› (‹¬_ = 0 ∧ ¬_ = 0›).2
