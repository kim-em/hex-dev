/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Monomial
import all HexGroebner.Packed
import all HexGroebner.PackedWord
import all HexGroebner.Native

public section

/-! Little-endian byte reads and writes used by the packed monomial arena:
`Native.read` after `ByteArray.push`, `ByteArray.set!`, `Native.write` and
`Packed.push`, and the `UInt64` values of `Packed.read`/`Packed.read64`. -/

namespace HexGroebnerTheory.Refines.Bytes
open Hex.Groebner

theorem read_congr {d₁ d₂ : ByteArray} {k off : Nat}
    (h : ∀ i, off ≤ i → i < off + k → d₁[i]! = d₂[i]!) :
    Native.read d₁ k off = Native.read d₂ k off := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [Native.read]
    rw [h off (Nat.le_refl _) (by omega), ih (fun i h1 h2 => h i (by omega) (by omega))]

theorem read_lt (d : ByteArray) (k off : Nat) : Native.read d k off < 256 ^ k := by
  induction k generalizing off with
  | zero => simp [Native.read]
  | succ k ih =>
    simp only [Native.read]
    have := ih (off+1); have := (d[off]!).toNat_lt; rw [Nat.pow_succ]; omega

theorem read_push (d : ByteArray) (b : UInt8) {k off : Nat} (h : off + k ≤ d.size) :
    Native.read (d.push b) k off = Native.read d k off :=
  read_congr fun i _ hi => ByteArray.getElem!_push_lt d b i (by omega)

theorem read_set (d : ByteArray) (j : Nat) (v : UInt8) {k off : Nat} (h : j < off ∨ off + k ≤ j) :
    Native.read (d.set! j v) k off = Native.read d k off :=
  read_congr fun i h1 h2 => ByteArray.getElem!_set!_ne d j i v (by omega)

private theorem or_shift {x : Nat} (y k : Nat) (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  have := Nat.two_pow_add_eq_or_of_lt hx y
  rw [Nat.or_comm, Nat.mul_comm, ← this]; omega

private theorem or_shift8 {x : Nat} (y : Nat) (hx : x < 256) : x ||| y * 256 = x + y * 256 :=
  or_shift y 8 hx
private theorem or_shift16 {x : Nat} (y : Nat) (hx : x < 65536) : x ||| y * 65536 = x + y * 65536 :=
  or_shift y 16 hx
private theorem or_shift24 {x : Nat} (y : Nat) (hx : x < 16777216) :
    x ||| y * 16777216 = x + y * 16777216 :=
  or_shift y 24 hx
private theorem or_shift32 {x : Nat} (y : Nat) (hx : x < 4294967296) :
    x ||| y * 4294967296 = x + y * 4294967296 :=
  or_shift y 32 hx

theorem toNat_read (w : Width) (data : ByteArray) (j : Nat) :
    (Packed.read w data j).toNat = Native.read data w.bytes (j * w.bytes) := by
  cases w <;> simp [Packed.read, Native.read, Width.bytes, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  · have a := (data[j * 2]!).toNat_lt; have b := (data[j * 2 + 1]!).toNat_lt
    rw [Nat.mod_eq_of_lt (by omega), or_shift8 _ a]; omega
  · have a := (data[j * 4]!).toNat_lt; have b := (data[j * 4 + 1]!).toNat_lt
    have c := (data[j * 4 + 2]!).toNat_lt; have d := (data[j * 4 + 3]!).toNat_lt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      or_shift8 _ a, or_shift16 _ (by omega), or_shift24 _ (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]; omega


private theorem toNat_word (a b c d : UInt8) :
    (a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24)).toNat =
      a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  simp [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  have a := a.toNat_lt; have b := b.toNat_lt; have c := c.toNat_lt; have d := d.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    or_shift8 _ a, or_shift16 _ (by omega), or_shift24 _ (by omega)]
  omega

theorem toNat_read64 (data : ByteArray) (off : Nat) :
    (Packed.read64 data off).toNat = Native.read data 8 off := by
  simp only [Packed.read64]
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, toNat_word, toNat_word]
  simp only [Native.read, Nat.add_assoc, Nat.reduceAdd, Nat.shiftLeft_eq, UInt64.reduceToNat,
    Nat.reduceMod]
  have := (data[off]!).toNat_lt; have := (data[off+1]!).toNat_lt; have := (data[off+2]!).toNat_lt
  have := (data[off+3]!).toNat_lt; have := (data[off+4]!).toNat_lt; have := (data[off+5]!).toNat_lt
  have := (data[off+6]!).toNat_lt; have := (data[off+7]!).toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), or_shift32 _ (by omega)]
  omega

theorem read_add (d : ByteArray) (a b off : Nat) :
    Native.read d (a + b) off = Native.read d a off + 256 ^ a * Native.read d b (off + a) := by
  induction a generalizing off with
  | zero => simp [Native.read]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [Native.read, ih, Nat.pow_succ]
    rw [show off + 1 + a = off + (a + 1) by omega]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ a)]; omega

@[simp] theorem size_push (w : Width) (data : ByteArray) (v : UInt64) :
    (Packed.push w data v).size = data.size + w.bytes := by
  cases w <;> simp [Packed.push, Width.bytes, ByteArray.size_push] <;> omega

theorem read_push_old (w : Width) (data : ByteArray) (v : UInt64) {k off : Nat}
    (h : off + k ≤ data.size) : Native.read (Packed.push w data v) k off = Native.read data k off := by
  cases w <;> simp only [Packed.push] <;>
    repeat (first | rw [read_push _ _ (by simp only [ByteArray.size_push]; omega)] | rw [read_push _ _ h])

theorem read_push_new (w : Width) (data : ByteArray) (v : UInt64) :
    Native.read (Packed.push w data v) w.bytes data.size = v.toNat % 256 ^ w.bytes := by
  have hv := v.toNat_lt
  cases w <;> simp only [Packed.push, Native.read, Width.bytes, ByteArray.getElem!_push,
    ByteArray.size_push, Nat.add_assoc, Nat.reduceAdd, Nat.add_eq_left, Nat.add_right_cancel_iff,
    Nat.left_eq_add, Nat.succ_ne_self,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat,
    Nat.reduceMod, Nat.reducePow, Nat.reduceEqDiff, ite_false, ite_true] <;>
    simp <;> omega

theorem getElem!_write (d : ByteArray) (k off v i : Nat) (h : i < off ∨ off + k ≤ i) :
    (Native.write d k off v)[i]! = d[i]! := by
  induction k generalizing d off v with
  | zero => rfl
  | succ k ih =>
    simp only [Native.write]
    rw [ih _ _ _ (by omega), ByteArray.getElem!_set!_ne _ _ _ _ (by omega)]

theorem read_write_other (d : ByteArray) (k off v k' off' : Nat)
    (h : off + k ≤ off' ∨ off' + k' ≤ off) :
    Native.read (Native.write d k off v) k' off' = Native.read d k' off' :=
  read_congr fun i h1 h2 => getElem!_write d k off v i (by omega)

theorem read_write_same (d : ByteArray) (k off v : Nat) (h : off + k ≤ d.size) :
    Native.read (Native.write d k off v) k off = v % 256 ^ k := by
  induction k generalizing d off v with
  | zero => simp [Native.read, Nat.mod_one]
  | succ k ih =>
    simp only [Native.write, Native.read]
    rw [ih _ _ _ (by simp; omega), getElem!_write _ _ _ _ _ (by omega),
      ByteArray.getElem!_set!_self _ _ _ (by omega), UInt8.toNat_ofNat',
      show 256 ^ (k + 1) = 256 * 256 ^ k from Nat.pow_succ', Nat.mod_mul]


private theorem byte_shift (v : UInt64) (k : Nat) (hk : 8 * k < 64) :
    ((v >>> (8 * k).toUInt64).toUInt8).toNat = v.toNat / 2 ^ (8 * k) % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have : ((8 * k).toUInt64).toNat = 8 * k := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt hk]

/-- The four little-endian bytes of a word encode its low 32 bits. -/
theorem word_bytes (v : UInt64) :
    ((v >>> (8 * 0).toUInt64).toUInt8).toNat + 256 * (((v >>> (8 * 1).toUInt64).toUInt8).toNat +
      256 * (((v >>> (8 * 2).toUInt64).toUInt8).toNat +
        256 * (((v >>> (8 * 3).toUInt64).toUInt8).toNat + 256 * 0))) = v.toNat % 4294967296 := by
  rw [byte_shift v 0 (by omega), byte_shift v 1 (by omega), byte_shift v 2 (by omega),
    byte_shift v 3 (by omega)]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.reduceMul, Nat.reducePow]
  omega


theorem read_set4 (d : ByteArray) (o : Nat) (f : Nat → UInt8) (h : o + 4 ≤ d.size) :
    Native.read ([0, 1, 2, 3].foldl (fun b a => b.set! (o + a) (f a)) d) 4 o =
      (f 0).toNat + 256 * ((f 1).toNat + 256 * ((f 2).toNat + 256 * ((f 3).toNat + 256 * 0))) := by
  simp only [List.foldl, Native.read]
  simp (disch := ((try simp only [ByteArray.size_set!]); omega)) only [ByteArray.getElem!_set!,
    ite_true, ite_false, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, Nat.add_right_cancel_iff,
    Nat.add_eq_left, Nat.left_eq_add, Nat.add_left_cancel_iff, Nat.succ_ne_self, Nat.reduceEqDiff,
    reduceCtorEq]


/-- Successive packed pushes of `f 0, …, f (k-1)`. -/
theorem pushes (w : Width) (f : Nat → UInt64) (k : Nat) (d : ByteArray) :
    let d' := (List.range' 0 k).foldl (fun e i => Packed.push w e (f i)) d
    d'.size = d.size + k * w.bytes ∧
      (∀ len off, off + len ≤ d.size → Native.read d' len off = Native.read d len off) ∧
      ∀ i < k, Native.read d' w.bytes (d.size + i * w.bytes) = (f i).toNat % 256 ^ w.bytes := by
  induction k with
  | zero => exact ⟨by simp, fun _ _ _ => rfl, fun i h => by omega⟩
  | succ k ih =>
    intro d'
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [d']
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl, Nat.zero_add]
    generalize List.foldl _ d (List.range' 0 k) = e at h1 h2 h3
    refine ⟨by rw [size_push, h1, Nat.add_mul, Nat.one_mul, Nat.add_assoc], ?_, ?_⟩
    · intro len off hl
      rw [read_push_old _ _ _ (by omega), h2 len off hl]
    · intro i hi
      by_cases e' : i < k
      · have : i * w.bytes + w.bytes ≤ k * w.bytes := by
          have := Nat.mul_le_mul_right w.bytes (show i + 1 ≤ k by omega)
          rwa [Nat.add_mul, Nat.one_mul] at this
        rw [read_push_old _ _ _ (by omega), h3 i e']
      · have : i = k := by omega
        subst this
        rw [← h1, read_push_new]

theorem toNat_and_low (v : UInt64) : (v &&& 0xffffffff).toNat = v.toNat % 4294967296 := by
  rw [UInt64.toNat_and]
  have : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- Appending one little-endian 64-bit word. -/
theorem push64 (d : ByteArray) (v : UInt64) :
    let d' := Packed.push .u32 (Packed.push .u32 d (v &&& 0xffffffff)) (v >>> 32)
    d'.size = d.size + 8 ∧
      (∀ len off, off + len ≤ d.size → Native.read d' len off = Native.read d len off) ∧
      Native.read d' 8 d.size = v.toNat := by
  intro d'
  have s1 := size_push .u32 d (v &&& 0xffffffff)
  simp only [Width.bytes] at s1
  refine ⟨by simp only [d', size_push, Width.bytes], fun len off h => ?_, ?_⟩
  · simp only [d']
    rw [read_push_old _ _ _ (by omega), read_push_old _ _ _ h]
  · simp only [d']
    rw [show (8 : Nat) = 4 + 4 from rfl, read_add, read_push_old _ _ _ (by omega)]
    have a := read_push_new .u32 d (v &&& 0xffffffff)
    have b := read_push_new .u32 (Packed.push .u32 d (v &&& 0xffffffff)) (v >>> 32)
    simp only [Width.bytes] at a b
    rw [s1] at b
    rw [a, b, toNat_and_low, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [this]
    have := v.toNat_lt
    omega

end HexGroebnerTheory.Refines.Bytes
