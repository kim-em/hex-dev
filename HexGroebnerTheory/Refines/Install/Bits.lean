/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.NativeInstall

@[expose] public section

/-! Bit rows: bit `i` of a row is bit `i % 8` of byte `i / 8`, and bytes past
the end are zero. `bit_mark`: marking sets exactly one bit; `bit_empty` and
`bit_size`: the empty row and bits past the end are clear. -/

namespace Hex.Groebner.Native.Install

theorem byte_eq (row : ByteArray) (j : Nat) : byte row j = row.data[j]?.getD 0 := by
  unfold byte
  split
  · rename_i h
    have h' : j < row.data.size := h
    rw [Array.getElem?_eq_getElem h']; rfl
  · rename_i h
    have h' : ¬ j < row.data.size := h
    rw [Array.getElem?_eq_none (by omega)]; rfl

theorem data_set (w : ByteArray) (p : Nat) (v : UInt8) :
    (w.set! p v).data = w.data.setIfInBounds p v := by
  cases w; rfl

/-- Widening keeps every byte. -/
theorem byte_widen (row : ByteArray) (bytes j : Nat) :
    byte (widen row bytes) j = byte row j := by
  fun_induction widen row bytes with
  | case1 row h ih =>
    rw [ih, byte_eq, byte_eq, ByteArray.data_push, Array.getElem?_push]
    split
    · rename_i hj
      rw [Array.getElem?_eq_none (by omega)]; rfl
    · rfl
  | case2 => rfl

theorem size_widen (row : ByteArray) (bytes : Nat) :
    bytes ≤ (widen row bytes).size := by
  fun_induction widen row bytes with
  | case1 row h ih => exact ih
  | case2 row h => omega

/-- Marking sets one bit and keeps the others. -/
theorem bit_mark (row : ByteArray) (i i' : Nat) :
    bit (mark row i) i' = (i' == i || bit row i') := by
  have hs := size_widen row (i / 8 + 1)
  have hb := byte_widen row (i / 8 + 1)
  unfold mark bit
  generalize widen row (i / 8 + 1) = w at hs hb
  rw [← hb (i' / 8), byte_eq, byte_eq w]
  rw [data_set, Array.getElem?_setIfInBounds]
  have hw : i / 8 < w.data.size := by
    have : w.size = w.data.size := rfl
    omega
  by_cases hq : i / 8 = i' / 8
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hw), Option.getD_some, ← hq,
      byte_eq]
    have hlt : (w.data[i / 8]?.getD 0).toNat ||| 1 <<< (i % 8) < 2 ^ 8 :=
      Nat.or_lt_two_pow (UInt8.toNat_lt _)
        (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) (by omega))
    rw [UInt8.toNat_ofNat_of_lt' hlt, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hm : i % 8 = i' % 8
    · have : i' = i := by omega
      subst this; simp
    · have : i' ≠ i := by omega
      simp [hm, this]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
    have : i' ≠ i := by omega
    simp [this]

/-- The empty row has no set bit. -/
@[simp] theorem bit_empty (i : Nat) : bit ByteArray.empty i = false := by
  simp [bit, byte]

/-- Bits past the end of a row are clear. -/
theorem bit_size {row : ByteArray} {i : Nat} (h : 8 * row.size ≤ i) : bit row i = false := by
  unfold bit byte
  simp [show ¬ i / 8 < row.size by omega]

end Hex.Groebner.Native.Install
