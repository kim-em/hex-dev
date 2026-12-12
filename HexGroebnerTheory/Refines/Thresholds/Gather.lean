/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeGather
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Charges of one bounded gather call: at most one output entry, `4 + w` packed
bytes and one normalization product per inspected column, so allowances
covering the remaining columns never report exhaustion. -/

namespace HexGroebnerTheory.Refines.Thresholds
open Hex.Groebner

theorem bytes_room {e c s g k B b : Nat} (he : e + (s - c) ≤ s - g) (hc : c < s)
    (hb : b = e * k) (hB : (s - g) * k ≤ B) : b + k ≤ B := by
  have := Nat.mul_le_mul_right k (show e + 1 ≤ s - g by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

set_option maxHeartbeats 4000000 in
set_option linter.deprecated.syntax false in
open Std.Do in
theorem gather_spec (modulus : UInt64) (g : Native.Gather.State)
    (stop quantum entries bytes work : Nat) (factor : UInt64)
    (hentries : stop - g.cursor ≤ entries)
    (hbytes : (stop - g.cursor) * (4 + Native.width modulus.toNat) ≤ bytes)
    (hwork : stop - g.cursor ≤ work) :
    Std.Do.Triple (m := Id)
      (Native.Gather.portable modulus g stop quantum entries bytes work factor) ⌜True⌝
      (PostCond.noThrow fun out => ⌜out.status ≠ 2 ∧ out.status ≠ 3 ∧ out.status ≠ 4 ∧
        (out.status ≠ 5 → out.entries + (stop - out.state.cursor) ≤ stop - g.cursor ∧
        out.bytes = out.entries * (4 + Native.width modulus.toNat) ∧
        out.work ≤ out.entries)⌝) := by
  unfold Native.Gather.portable
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun out _ => ⌜out.status ≠ 2 ∧ out.status ≠ 3 ∧ out.status ≠ 4 ∧
        (out.status ≠ 5 → out.entries + (stop - out.state.cursor) ≤ stop - g.cursor ∧
        out.bytes = out.entries * (4 + Native.width modulus.toNat) ∧ out.work ≤ out.entries)⌝)
      (onContinue := fun _ out => ⌜out.status = 0 ∧
        out.entries + (stop - out.state.cursor) ≤ stop - g.cursor ∧
        out.bytes = out.entries * (4 + Native.width modulus.toNat) ∧ out.work ≤ out.entries⌝)
  case vc1.isTrue => exact ⟨by decide, by decide, by decide, fun _ => ⟨by omega, by simp, Nat.le_refl _⟩⟩
  case vc12.isFalse.pre => left; simp
  case vc13.isFalse.post.success.h_1 =>
    rename_i r a hra hI
    obtain ⟨h, -⟩ | ⟨a', ha', -, hs⟩ := hI
    · rw [h] at hra; cases hra
    · rw [ha'] at hra; cases hra; exact hs
  case vc14.isFalse.post.success.h_2 =>
    rename_i r hr hI
    obtain ⟨-, h0, hw⟩ | ⟨a, ha, -⟩ := hI
    · exact ⟨by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, fun _ => hw⟩
    · rw [ha] at hr; cases hr
  all_goals rcases ‹_ ∨ _› with ⟨-, h0, he, hb, hw⟩ | ⟨_, -, hF, -⟩
  all_goals try (cases hF; done)
  all_goals first
    | (left; refine ⟨trivial, ?_, ?_, ?_, ?_⟩)
    | (right; refine ⟨_, rfl, trivial, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩)
  all_goals simp only [Nat.add_mul, Nat.one_mul, ge_iff_le, gt_iff_lt, Nat.not_lt, Nat.not_le,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, reduceCtorEq] at *
  all_goals try decide
  all_goals try omega
  all_goals try (exfalso; rename_i h5; simp at h5; done)
  all_goals
    exfalso
    have := bytes_room he ‹_ < stop› hb hbytes
    omega
