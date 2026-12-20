/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Reducer
public import HexGroebnerTheory.Refines.Basic

@[expose] public section

/-! Little-endian scalar storage used by the reducer index: `Packed.read`
agrees with `Native.read`, reads depend only on the bytes read, and a value
appended by `Packed.push .u32` reads back modulo `2^32`. -/

namespace HexGroebnerTheory.Refines.Index.Bytes
open Hex.Groebner

/-- A native read depends only on the bytes it reads. -/
theorem read_congr {d d' : ByteArray} {w o o' : Nat}
    (h : ∀ j < w, d[o + j]! = d'[o' + j]!) : Native.read d w o = Native.read d' w o' := by
  induction w generalizing o o' with
  | zero => rfl
  | succ w ih =>
    simp only [Native.read]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, ih (o := o + 1) (o' := o' + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show o + (j + 1) = o + 1 + j by omega, show o' + (j + 1) = o' + 1 + j by omega] at this)]

theorem read_lt (d : ByteArray) (w o : Nat) : Native.read d w o < 256 ^ w := by
  induction w generalizing o with
  | zero => simp [Native.read]
  | succ w ih =>
    simp only [Native.read, Nat.pow_succ]
    have := ih (o + 1)
    have := (d[o]!).toNat_lt
    omega

private theorem or_shift (a b : Nat) (k : Nat) (ha : a < 2 ^ k) :
    a ||| b * 2 ^ k = a + 2 ^ k * b := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha]
  omega

private theorem toNat_shift (x : UInt8) (k : Nat) (hk : k ≤ 56) :
    (x.toUInt64 <<< k.toUInt64).toNat = x.toNat * 2 ^ k := by
  have hx := x.toNat_lt
  have hk' : k.toUInt64.toNat = k :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hk (by norm_num))
  have hb : x.toNat * 2 ^ k < 2 ^ 64 :=
    calc x.toNat * 2 ^ k < 2 ^ 8 * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 2 ^ (8 + k) := (Nat.pow_add 2 8 k).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hk', Nat.mod_eq_of_lt (show k < 64 by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]

/-- `Packed.read` is the little-endian native read of the same bytes. -/
theorem toNat_read (w : Width) (d : ByteArray) (i : Nat) :
    (Packed.read w d i).toNat = Native.read d w.bytes (i * w.bytes) := by
  cases w
  · simp [Packed.read, Width.bytes, Native.read]
  · simp only [Packed.read, Width.bytes, Native.read, UInt64.toNat_or, UInt8.toNat_toUInt64]
    rw [show (8 : UInt64) = (8 : Nat).toUInt64 from rfl, toNat_shift _ 8 (by omega)]
    have l0 := (d[i * 2]!).toNat_lt
    rw [or_shift _ _ 8 (by omega)]
    omega
  · simp only [Packed.read, Width.bytes, Native.read, UInt64.toNat_or, UInt8.toNat_toUInt64]
    rw [show (8 : UInt64) = (8 : Nat).toUInt64 from rfl, show (16 : UInt64) = (16 : Nat).toUInt64 from rfl,
      show (24 : UInt64) = (24 : Nat).toUInt64 from rfl, toNat_shift _ 8 (by omega),
      toNat_shift _ 16 (by omega), toNat_shift _ 24 (by omega)]
    have l0 := (d[i * 4]!).toNat_lt
    have l1 := (d[i * 4 + 1]!).toNat_lt
    have l2 := (d[i * 4 + 2]!).toNat_lt
    rw [or_shift _ _ 8 (by omega), or_shift _ _ 16 (by omega), or_shift _ _ 24 (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

private theorem toNat_quad (d : ByteArray) (o : Nat) :
    (d[o]!.toUInt64 ||| (d[o + 1]!.toUInt64 <<< 8) ||| (d[o + 2]!.toUInt64 <<< 16) |||
      (d[o + 3]!.toUInt64 <<< 24)).toNat =
      d[o]!.toNat + 2 ^ 8 * d[o + 1]!.toNat + 2 ^ 16 * d[o + 2]!.toNat +
        2 ^ 24 * d[o + 3]!.toNat := by
  simp only [UInt64.toNat_or, UInt8.toNat_toUInt64]
  rw [show (8 : UInt64) = (8 : Nat).toUInt64 from rfl, show (16 : UInt64) = (16 : Nat).toUInt64 from rfl,
    show (24 : UInt64) = (24 : Nat).toUInt64 from rfl, toNat_shift _ 8 (by omega),
    toNat_shift _ 16 (by omega), toNat_shift _ 24 (by omega)]
  have l0 := (d[o]!).toNat_lt
  have l1 := (d[o + 1]!).toNat_lt
  have l2 := (d[o + 2]!).toNat_lt
  rw [or_shift _ _ 8 (by omega), or_shift _ _ 16 (by omega), or_shift _ _ 24 (by omega)]

/-- The 64-bit metadata word is the little-endian native read of its bytes. -/
theorem toNat_read64 (d : ByteArray) (o : Nat) :
    (Packed.read64 d o).toNat = Native.read d 8 o := by
  simp only [Packed.read64]
  rw [UInt64.toNat_or, toNat_quad, show (32 : UInt64) = (32 : Nat).toUInt64 from rfl,
    UInt64.toNat_shiftLeft]
  have h := toNat_quad d (o + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
  rw [h]
  have l0 := (d[o]!).toNat_lt
  have l1 := (d[o + 1]!).toNat_lt
  have l2 := (d[o + 2]!).toNat_lt
  have l3 := (d[o + 3]!).toNat_lt
  have l4 := (d[o + 4]!).toNat_lt
  have l5 := (d[o + 5]!).toNat_lt
  have l6 := (d[o + 6]!).toNat_lt
  have l7 := (d[o + 7]!).toNat_lt
  have hk : (32 : Nat).toUInt64.toNat = 32 := rfl
  rw [hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : 32 < 64), Nat.mod_eq_of_lt (by omega),
    or_shift _ _ 32 (by omega)]
  simp only [Native.read, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem toNat_read_lt (w : Width) (d : ByteArray) (i : Nat) :
    (Packed.read w d i).toNat < 2 ^ 32 := by
  rw [toNat_read]
  have := read_lt d w.bytes (i * w.bytes)
  cases w <;> simp only [Width.bytes] at this ⊢ <;> omega

@[simp] theorem size_push (w : Width) (d : ByteArray) (v : UInt64) :
    (Packed.push w d v).size = d.size + w.bytes := by
  cases w <;> simp [Packed.push, Width.bytes]

theorem getElem!_push_lt (w : Width) (d : ByteArray) (v : UInt64) {j : Nat} (hj : j < d.size) :
    (Packed.push w d v)[j]! = d[j]! := by
  cases w <;> simp only [Packed.push] <;>
    repeat rw [ByteArray.getElem!_push_lt _ _ _ (by first | omega | (simp only [ByteArray.size_push]; omega))]

/-- A `u32` append reads back modulo `2^32` at its offset. -/
theorem read_push (d : ByteArray) (v : UInt64) :
    Native.read (Packed.push .u32 d v) 4 d.size = v.toNat % 2 ^ 32 := by
  simp only [Packed.push, Native.read, ByteArray.getElem!_push, ByteArray.size_push]
  simp [Nat.shiftRight_eq_div_pow, Nat.add_assoc]
  omega

end HexGroebnerTheory.Refines.Index.Bytes
