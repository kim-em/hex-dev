/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Matrix
public import HexGroebner.NativeGather
public import Mathlib.Tactic

@[expose] public section

/-! Little-endian scalar cells of the packed matrix buffers.

The elimination kernel reads and writes the same buffers through two codecs:
`Packed.read`/`Packed.set`/`Packed.push` (UInt64 bit operations) and
`Native.read`/`Native.write`/`Native.Gather.push` (Nat base-256 digits). This
module proves that both codecs agree, and the read-after-write laws for
aligned cells. -/

namespace HexGroebnerTheory.Refines.MatrixBytes
open Hex.Groebner

/-- Every Native scalar of `w` bytes is below `256^w`. -/
theorem read_lt (data : ByteArray) (w o : Nat) : Native.read data w o < 256 ^ w := by
  induction w generalizing o with
  | zero => simp [Native.read]
  | succ w ih =>
    simp only [Native.read, pow_succ]
    have := ih (o + 1)
    have : data[o]!.toNat < 256 := UInt8.toNat_lt _
    omega

/-- Reads only depend on the bytes in their range. -/
theorem read_congr (a b : ByteArray) (w o : Nat) (h : ∀ i, o ≤ i → i < o + w → a[i]! = b[i]!) :
    Native.read a w o = Native.read b w o := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih =>
    simp only [Native.read]
    rw [h o le_rfl (by omega), ih (o + 1) (fun i h1 h2 => h i (by omega) (by omega))]

/-- Bytes outside a write's range are unchanged. -/
theorem write_get_outside (data : ByteArray) (w o v i : Nat) (h : i < o ∨ o + w ≤ i) :
    (Native.write data w o v)[i]! = data[i]! := by
  induction w generalizing data o v with
  | zero => rfl
  | succ w ih =>
    simp only [Native.write]
    rw [ih _ _ _ (by omega)]
    exact ByteArray.getElem!_set!_ne _ _ _ _ (by omega)

/-- A disjoint write leaves a read unchanged. -/
theorem read_write_disjoint (data : ByteArray) (w o v w' o' : Nat)
    (h : o' + w' ≤ o ∨ o + w ≤ o') :
    Native.read (Native.write data w o v) w' o' = Native.read data w' o' :=
  read_congr _ _ _ _ fun i h1 h2 => write_get_outside data w o v i (by omega)

/-- Reading back an in-range write returns the value modulo `256^w`. -/
theorem read_write_self (data : ByteArray) (w o v : Nat) (h : o + w ≤ data.size) :
    Native.read (Native.write data w o v) w o = v % 256 ^ w := by
  induction w generalizing data o v with
  | zero => simp [Native.read, Nat.mod_one]
  | succ w ih =>
    simp only [Native.write, Native.read]
    rw [ih _ _ _ (by simp; omega), write_get_outside _ _ _ _ _ (by omega),
      ByteArray.getElem!_set!_self _ _ _ (by omega)]
    rw [UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 by norm_num, pow_succ', Nat.mod_mul]

/-- Size of a Native scalar write. -/
theorem size_write' (data : ByteArray) (w o v : Nat) :
    (Native.write data w o v).size = data.size := Native.size_write data w o v

/-- `Native.Gather.push` appends `w` bytes. -/
@[simp] theorem size_push (w : Nat) (data : ByteArray) (v : Nat) :
    (Native.Gather.push w data v).size = data.size + w := by
  induction w generalizing data v with
  | zero => rfl
  | succ w ih => simp [Native.Gather.push, ih]; omega

/-- `Native.Gather.push` keeps existing bytes. -/
theorem push_get_lt (w : Nat) (data : ByteArray) (v i : Nat) (h : i < data.size) :
    (Native.Gather.push w data v)[i]! = data[i]! := by
  induction w generalizing data v with
  | zero => rfl
  | succ w ih =>
    simp only [Native.Gather.push]
    rw [ih _ _ (by simp; omega), ByteArray.getElem!_push_lt _ _ _ h]

/-- A pushed scalar reads back modulo `256^w`. -/
theorem read_push_self (w : Nat) (data : ByteArray) (v : Nat) :
    Native.read (Native.Gather.push w data v) w data.size = v % 256 ^ w := by
  induction w generalizing data v with
  | zero => simp [Native.read, Nat.mod_one]
  | succ w ih =>
    simp only [Native.Gather.push, Native.read]
    have := ih (data.push v.toUInt8) (v / 256)
    simp only [ByteArray.size_push] at this
    rw [this, push_get_lt _ _ _ _ (by simp), ByteArray.getElem!_push_eq]
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 by norm_num, pow_succ',
      Nat.mod_mul]

/-- A push leaves earlier reads unchanged. -/
theorem read_push_lt (w : Nat) (data : ByteArray) (v w' o : Nat) (h : o + w' ≤ data.size) :
    Native.read (Native.Gather.push w data v) w' o = Native.read data w' o :=
  read_congr _ _ _ _ fun i _ h2 => push_get_lt w data v i (by omega)

private theorem or_shift (a b n : Nat) (ha : a < 2 ^ n) : a ||| b <<< n = a + 2 ^ n * b := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  ring

/-- The two scalar codecs agree. -/
theorem packed_read (width : Width) (data : ByteArray) (k : Nat) :
    (Packed.read width data k).toNat = Native.read data width.bytes (k * width.bytes) := by
  have b (i : Nat) : data[i]!.toNat < 256 := UInt8.toNat_lt _
  cases width with
  | u8 => simp [Packed.read, Width.bytes, Native.read]
  | u16 =>
    simp only [Packed.read, Width.bytes, Native.read, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      UInt8.toNat_toUInt64, show (8 : UInt64).toNat = 8 from rfl, Nat.mul_zero, Nat.add_zero]
    have h1 := b (k * 2 + 1)
    rw [Nat.mod_eq_of_lt (show 8 < 64 by norm_num), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      or_shift _ _ _ (by have := b (k * 2); omega)]
    norm_num
  | u32 =>
    simp only [Packed.read, Width.bytes, Native.read, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      UInt8.toNat_toUInt64, show (8 : UInt64).toNat = 8 from rfl,
      show (16 : UInt64).toNat = 16 from rfl, show (24 : UInt64).toNat = 24 from rfl,
      Nat.mul_zero, Nat.add_zero]
    have h0 := b (k * 4); have h1 := b (k * 4 + 1); have h2 := b (k * 4 + 1 + 1)
    have h3 := b (k * 4 + 1 + 1 + 1)
    generalize data[k * 4]!.toNat = x0 at *
    generalize data[k * 4 + 1]!.toNat = x1 at *
    generalize data[k * 4 + 1 + 1]!.toNat = x2 at *
    generalize data[k * 4 + 1 + 1 + 1]!.toNat = x3 at *
    simp only [Nat.reduceMod]
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    rw [or_shift _ _ 8 (by omega), or_shift _ _ 16 (by omega), or_shift _ _ 24 (by omega)]
    ring

private theorem byte_shift (v : UInt64) (n : Nat) (hn : n < 64) :
    (v >>> n.toUInt64).toUInt8 = UInt8.ofNat (v.toNat / 2 ^ n) := by
  apply UInt8.toNat_inj.mp
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hn]

private theorem bytes_of (v : UInt64) :
    v.toUInt8 = UInt8.ofNat v.toNat ∧
    (v >>> 8).toUInt8 = UInt8.ofNat (v.toNat / 256) ∧
    (v >>> 16).toUInt8 = UInt8.ofNat (v.toNat / 256 / 256) ∧
    (v >>> 24).toUInt8 = UInt8.ofNat (v.toNat / 256 / 256 / 256) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; simp
  · simpa using byte_shift v 8 (by norm_num)
  · simpa [Nat.div_div_eq_div_mul] using byte_shift v 16 (by norm_num)
  · simpa [Nat.div_div_eq_div_mul] using byte_shift v 24 (by norm_num)

/-- The two scalar writers agree. -/
theorem packed_set (width : Width) (data : ByteArray) (k : Nat) (v : UInt64) :
    Packed.set width data k v = Native.write data width.bytes (k * width.bytes) v.toNat := by
  obtain ⟨e0, e8, e16, e24⟩ := bytes_of v
  cases width <;> simp only [Packed.set, Width.bytes, Native.write, e0, e8, e16, e24, Nat.add_assoc]

/-- The two scalar appenders agree. -/
theorem packed_push (width : Width) (data : ByteArray) (v : UInt64) :
    Packed.push width data v = Native.Gather.push width.bytes data v.toNat := by
  obtain ⟨e0, e8, e16, e24⟩ := bytes_of v
  cases width <;> simp only [Packed.push, Width.bytes, Native.Gather.push, e0, e8, e16, e24,
    Nat.toUInt8_eq]

private theorem zeros_loop (l : List Nat) (d : ByteArray) (hd : ∀ i : Nat, d[i]! = 0) :
    ∀ i : Nat, (l.foldl (fun (d : ByteArray) _ => d.push 0) d)[i]! = 0 := by
  induction l generalizing d with
  | nil => exact hd
  | cons a l ih =>
    apply ih
    intro i
    rw [ByteArray.getElem!_push]
    split <;> simp [hd]

/-- Fresh workspace bytes are zero. -/
theorem zeros_get (n i : Nat) : (Matrix.zeros n)[i]! = 0 := by
  simp only [Matrix.zeros, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  apply zeros_loop
  intro i
  exact getElem!_neg _ _ (Nat.not_lt_zero _)

/-- Fresh workspace scalars are zero. -/
theorem read_zeros (n w o : Nat) : Native.read (Matrix.zeros n) w o = 0 := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih => simp [Native.read, zeros_get, ih]

end HexGroebnerTheory.Refines.MatrixBytes
