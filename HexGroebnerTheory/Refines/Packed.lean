/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Runtime
import all HexGroebner.Monomial
import all HexGroebner.Polynomial
public import HexGroebnerTheory.Refines.Basic

@[expose] public section

/-! Packed polynomials and their denotations.

Byte laws for the little-endian scalar buffers (`Packed.read` after `push`,
`set`, `extract` and `++`, and `read64` of an appended metadata word); list views
`ids`/`coeffs` of a packed polynomial, including the term append of
`Polynomial.normalize`/`subtract` and the tail extraction of `F4.interreduce`;
the denotation as a sum of monomials and its stability under table extension;
and the leading monomial, leading coefficient and support of a canonical
polynomial's denotation. Canonical supports are strictly decreasing in the
context order, so distinct terms never cancel and no table injectivity is
needed. -/

namespace HexGroebnerTheory.Refines.Bytes
open Hex.Groebner

/-- Byte `m` of a little-endian scalar. -/
def byte (v : UInt64) (m : Nat) : UInt8 := (v >>> UInt64.ofNat (8 * m)).toUInt8

@[simp] theorem byte_zero (v : UInt64) : byte v 0 = v.toUInt8 := by simp [byte]
@[simp] theorem byte_one (v : UInt64) : byte v 1 = (v >>> 8).toUInt8 := rfl
@[simp] theorem byte_two (v : UInt64) : byte v 2 = (v >>> 16).toUInt8 := rfl
@[simp] theorem byte_three (v : UInt64) : byte v 3 = (v >>> 24).toUInt8 := rfl

theorem or_eq_add {x z : Nat} (k : Nat) (h : x < 2 ^ k) (hz : 2 ^ k ∣ z) : x ||| z = x + z := by
  obtain ⟨y, rfl⟩ := hz
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h,
    Nat.add_comm]

@[simp] theorem size_push (w : Width) (d : ByteArray) (v : UInt64) :
    (Packed.push w d v).size = d.size + w.bytes := by
  cases w <;> simp [Packed.push, ByteArray.size_push, Width.bytes]

theorem getElem!_push_lt (w : Width) (d : ByteArray) (v : UInt64) {j : Nat} (hj : j < d.size) :
    (Packed.push w d v)[j]! = d[j]! := by
  have h1 : j ≠ d.size := by omega
  have h2 : j ≠ d.size + 1 := by omega
  have h3 : j ≠ d.size + 1 + 1 := by omega
  have h4 : j ≠ d.size + 1 + 1 + 1 := by omega
  cases w <;> simp [Packed.push, ByteArray.getElem!_push, ByteArray.size_push, h1, h2, h3, h4]

theorem getElem!_push_byte (w : Width) (d : ByteArray) (v : UInt64) {m : Nat} (hm : m < w.bytes) :
    (Packed.push w d v)[d.size + m]! = byte v m := by
  cases w <;> simp only [Width.bytes] at hm
  all_goals
    simp only [Packed.push, ByteArray.getElem!_push, ByteArray.size_push, byte]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      simp_all [Nat.add_assoc]

/-- A packed read depends only on the scalar's own bytes. -/
theorem read_congr (w : Width) {d d' : ByteArray} (i i' : Nat)
    (h : ∀ m < w.bytes, d[i * w.bytes + m]! = d'[i' * w.bytes + m]!) :
    Packed.read w d i = Packed.read w d' i' := by
  have h0 := h 0 (by cases w <;> decide)
  simp only [Nat.add_zero] at h0
  cases w
  · simp only [Packed.read, Width.bytes] at *; rw [h0]
  · simp only [Packed.read, Width.bytes] at *; rw [h0, h 1 (by decide)]
  · simp only [Packed.read, Width.bytes] at *
    rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- Reassembling the little-endian bytes of a scalar that fits the width. -/
theorem read_bytes (w : Width) {d : ByteArray} (i : Nat) {v : UInt64}
    (hv : v.toNat < 2 ^ (8 * w.bytes))
    (h : ∀ m < w.bytes, d[i * w.bytes + m]! = byte v m) :
    Packed.read w d i = v := by
  have h0 := h 0 (by cases w <;> decide)
  simp only [Nat.add_zero] at h0
  apply UInt64.toNat_inj.mp
  cases w
  · simp only [Packed.read, Width.bytes] at *; rw [h0]
    simp only [byte, UInt64.toUInt64_toUInt8, UInt64.toNat_mod, UInt64.toNat_shiftRight]
    simp only [Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reduceMod,
      Nat.reducePow,
      Nat.reduceMul, Nat.pow_zero, Nat.div_one] at *
    omega
  · simp only [Packed.read, Width.bytes] at *; rw [h0, h 1 (by decide)]
    simp only [byte, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt64.toUInt64_toUInt8, UInt64.toNat_mod]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', UInt64.reduceToNat,
      Nat.reduceMod,
      Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one] at *
    simp (disch := omega) only [or_eq_add 8]
    omega
  · simp only [Packed.read, Width.bytes] at *
    rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    simp only [byte, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt64.toUInt64_toUInt8, UInt64.toNat_mod]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', UInt64.reduceToNat,
      Nat.reduceMod,
      Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one] at *
    simp (disch := omega) only [or_eq_add 8]
    simp (disch := omega) only [or_eq_add 16]
    simp (disch := omega) only [or_eq_add 24]
    omega

theorem bytes_pos (w : Width) : 0 < w.bytes := by cases w <;> decide

/-- Pushing leaves every complete earlier scalar unchanged. -/
theorem read_push_of_lt (w : Width) {d : ByteArray} (v : UInt64) {i : Nat}
    (hi : (i + 1) * w.bytes ≤ d.size) :
    Packed.read w (Packed.push w d v) i = Packed.read w d i :=
  read_congr w i i fun m hm => getElem!_push_lt w d v (by rw [Nat.add_mul] at hi; omega)

/-- On an aligned buffer of `k` scalars, earlier scalars are unchanged by a push. -/
theorem read_push_lt (w : Width) {d : ByteArray} (v : UInt64) {k i : Nat}
    (hd : d.size = w.bytes * k) (hi : i < k) :
    Packed.read w (Packed.push w d v) i = Packed.read w d i :=
  read_push_of_lt w v (by rw [hd, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hi)

/-- On an aligned buffer of `k` scalars, scalar `k` of a push is the pushed value. -/
theorem read_push_self (w : Width) {d : ByteArray} {v : UInt64} {k : Nat}
    (hd : d.size = w.bytes * k) (hv : v.toNat < 2 ^ (8 * w.bytes)) :
    Packed.read w (Packed.push w d v) k = v :=
  read_bytes w k hv fun m hm => by
    rw [Nat.mul_comm, ← hd]; exact getElem!_push_byte w d v hm

/-- Reading a packed buffer after one aligned push. -/
theorem read_push (w : Width) {d : ByteArray} {v : UInt64} {k i : Nat}
    (hd : d.size = w.bytes * k) (hv : v.toNat < 2 ^ (8 * w.bytes)) (hi : i ≤ k) :
    Packed.read w (Packed.push w d v) i = if i < k then Packed.read w d i else v := by
  split
  · exact read_push_lt w v hd ‹_›
  · rw [show i = k by omega]; exact read_push_self w hd hv

theorem getElem!_set_of_ne (w : Width) (d : ByteArray) (i : Nat) (v : UInt64) {j : Nat}
    (hj : j < i * w.bytes ∨ i * w.bytes + w.bytes ≤ j) :
    (Packed.set w d i v)[j]! = d[j]! := by
  cases w <;> simp only [Width.bytes] at hj <;>
    simp (disch := omega) only [Packed.set, ByteArray.getElem!_set!_ne, Width.bytes]

theorem getElem!_set_byte (w : Width) (d : ByteArray) (i : Nat) (v : UInt64) {m : Nat}
    (hm : m < w.bytes) (hd : i * w.bytes + m < d.size) :
    (Packed.set w d i v)[i * w.bytes + m]! = byte v m := by
  cases w <;> simp only [Width.bytes] at hm hd ⊢
  · obtain rfl : m = 0 := by omega
    simp_all [Packed.set, byte, Width.bytes]
  all_goals
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      first
      | omega
      | simp (disch := ((try simp only [ByteArray.size_set!]); omega)) only
          [Packed.set, Width.bytes, byte_zero, byte_one, byte_two, byte_three, Nat.add_zero,
            ByteArray.getElem!_set!_ne, ByteArray.getElem!_set!_self]

/-- Replacing a complete scalar stores the new value. -/
theorem read_set_self (w : Width) {d : ByteArray} {i : Nat} {v : UInt64}
    (hi : (i + 1) * w.bytes ≤ d.size) (hv : v.toNat < 2 ^ (8 * w.bytes)) :
    Packed.read w (Packed.set w d i v) i = v :=
  read_bytes w i hv fun m hm =>
    getElem!_set_byte w d i v hm (by rw [Nat.add_mul] at hi; omega)

/-- Replacing a scalar leaves every other scalar unchanged. -/
theorem read_set_ne (w : Width) (d : ByteArray) {i j : Nat} (v : UInt64) (h : j ≠ i) :
    Packed.read w (Packed.set w d i v) j = Packed.read w d j := by
  refine read_congr w j j fun m hm => getElem!_set_of_ne w d i v ?_
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left
    have := Nat.mul_le_mul_right w.bytes (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  · right
    have := Nat.mul_le_mul_right w.bytes (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega

theorem getElem!_extract (d : ByteArray) {a e : Nat} (j : Nat) (he : d.size ≤ e) :
    (d.extract a e)[j]! = d[a + j]! := by
  by_cases h : j < (d.extract a e).size
  · have h' : a + j < d.size := ByteArray.getElem_extract_aux h
    rw [getElem!_pos (d.extract a e) j h, getElem!_pos d (a + j) h', ByteArray.getElem_extract]
  · rw [ByteArray.size_extract, Nat.min_eq_right he] at h
    rw [getElem!_neg (d.extract a e) j
        (by rw [ByteArray.size_extract, Nat.min_eq_right he]; omega),
      getElem!_neg d (a + j) (by omega)]

theorem getElem!_extract_of_lt (d : ByteArray) {a e j : Nat} (hj : a + j < e) :
    (d.extract a e)[j]! = d[a + j]! := by
  by_cases h : a + j < d.size
  · have h' : j < (d.extract a e).size := by rw [ByteArray.size_extract]; omega
    rw [getElem!_pos d (a + j) h, getElem!_pos (d.extract a e) j h', ByteArray.getElem_extract]
  · rw [getElem!_neg (d.extract a e) j (by rw [ByteArray.size_extract]; omega),
      getElem!_neg d (a + j) h]

/-- Dropping `s` leading scalars shifts every read by `s`. -/
theorem read_extract (w : Width) (d : ByteArray) {e : Nat} (s i : Nat) (he : d.size ≤ e) :
    Packed.read w (d.extract (s * w.bytes) e) i = Packed.read w d (s + i) :=
  read_congr w i (s + i) fun m _ => by
    rw [getElem!_extract d (a := s * w.bytes) _ he]
    congr 1
    rw [Nat.add_mul]; omega

/-- A slice of scalars `[s, t)` reads as the original buffer, shifted by `s`. -/
theorem read_extract_of_lt (w : Width) (d : ByteArray) {s t i : Nat} (hi : s + i < t) :
    Packed.read w (d.extract (s * w.bytes) (t * w.bytes)) i = Packed.read w d (s + i) :=
  read_congr w i (s + i) fun m hm => by
    have h := Nat.mul_le_mul_right w.bytes (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul, Nat.add_mul] at h
    rw [getElem!_extract_of_lt d (a := s * w.bytes) (by omega)]
    congr 1
    rw [Nat.add_mul]; omega

theorem getElem!_append (a c : ByteArray) (j : Nat) :
    (a ++ c)[j]! = if j < a.size then a[j]! else c[j - a.size]! := by
  split
  · rename_i h
    rw [getElem!_pos a j h, getElem!_pos (a ++ c) j (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left h]
  · rename_i h
    by_cases h' : j < (a ++ c).size
    · rw [getElem!_pos (a ++ c) j h', ByteArray.getElem_append_right (by omega),
        getElem!_pos c (j - a.size) (by rw [ByteArray.size_append] at h'; omega)]
    · rw [ByteArray.size_append] at h'
      rw [getElem!_neg (a ++ c) j (by rw [ByteArray.size_append]; omega),
        getElem!_neg c (j - a.size) (by omega)]

/-- Appending leaves every complete scalar of the prefix unchanged. -/
theorem read_append_left (w : Width) {a : ByteArray} (c : ByteArray) {i : Nat}
    (hi : (i + 1) * w.bytes ≤ a.size) :
    Packed.read w (a ++ c) i = Packed.read w a i :=
  read_congr w i i fun m hm => by
    rw [Nat.add_mul] at hi
    rw [getElem!_append, ite_eq_left (by omega)]

/-- After an aligned prefix of `k` scalars, reads continue in the appended buffer. -/
theorem read_append_right (w : Width) {a : ByteArray} (c : ByteArray) {k : Nat}
    (ha : a.size = w.bytes * k) (i : Nat) :
    Packed.read w (a ++ c) (k + i) = Packed.read w c i :=
  read_congr w (k + i) i fun m hm => by
    rw [getElem!_append, ha, Nat.mul_comm w.bytes k, Nat.add_mul,
      ite_eq_right (by omega)]
    congr 1
    omega

/-- Eight-byte metadata word appended as two little-endian `u32` halves, as the
monomial table caches degrees, masks and hashes. -/
def push64 (d : ByteArray) (v : UInt64) : ByteArray :=
  Packed.push .u32 (Packed.push .u32 d (v &&& 0xffffffff)) (v >>> 32)

@[simp] theorem size_push64 (d : ByteArray) (v : UInt64) : (push64 d v).size = d.size + 8 := by
  simp [push64, Width.bytes]

theorem getElem!_push64_lt (d : ByteArray) (v : UInt64) {j : Nat} (hj : j < d.size) :
    (push64 d v)[j]! = d[j]! := by
  rw [push64, getElem!_push_lt _ _ _ (by rw [size_push]; omega), getElem!_push_lt _ _ _ hj]

/-- An appended metadata word reads back on an aligned buffer. -/
theorem read64_push64 {d : ByteArray} {k : Nat} (hd : d.size = 4 * k) (v : UInt64) :
    Packed.read64 (push64 d v) d.size = v := by
  have h1 : (Packed.push .u32 d (v &&& 0xffffffff)).size = Width.u32.bytes * (k + 1) := by
    rw [size_push, hd]; simp [Width.bytes]; omega
  have lo : (v &&& 0xffffffff).toNat < 2 ^ (8 * Width.u32.bytes) := by
    simp only [UInt64.toNat_and, Width.bytes]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hi : (v >>> 32).toNat < 2 ^ (8 * Width.u32.bytes) := by
    simp only [UInt64.toNat_shiftRight, Width.bytes, Nat.shiftRight_eq_div_pow]
    have := v.toNat_lt
    simp only [UInt64.reduceToNat, Nat.reduceMod]
    omega
  rw [hd, Nat.mul_comm, Packed.read64_eq_read32, push64,
    read_push_lt .u32 _ h1 (by omega), read_push_self .u32 h1 hi,
    read_push_self .u32 (by rw [hd]; rfl) lo]
  apply UInt64.toNat_inj.mp
  have := v.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    or_eq_add 32 (Nat.mod_lt _ (by decide)) (by omega)]
  omega

/-- Earlier metadata words are unchanged by an appended word. -/
theorem read64_push64_of_le (d : ByteArray) (v : UInt64) {o : Nat} (ho : o + 8 ≤ d.size) :
    Packed.read64 (push64 d v) o = Packed.read64 d o := by
  simp only [Packed.read64]
  rw [getElem!_push64_lt d v (by omega), getElem!_push64_lt d v (by omega),
    getElem!_push64_lt d v (by omega), getElem!_push64_lt d v (by omega),
    getElem!_push64_lt d v (by omega), getElem!_push64_lt d v (by omega),
    getElem!_push64_lt d v (by omega), getElem!_push64_lt d v (by omega)]

end HexGroebnerTheory.Refines.Bytes

namespace HexGroebnerTheory.Refines
open Hex.Groebner Bytes

/-! List views of packed polynomials. -/

/-- Monomial identifiers of a packed polynomial, leading term first. -/
def ids (p : Hex.Groebner.Polynomial) : List Nat := (List.range p.size).map p.monomial

/-- Coefficients of a packed polynomial, leading term first. -/
def coeffs (field : PrimeField) (p : Hex.Groebner.Polynomial) : List UInt64 :=
  (List.range p.size).map (p.coefficient field)

/-- Appending one term. This is the body of the executable's private
`Polynomial.append`, which agrees with it by `rfl` (`append_eq`). -/
def append (field : PrimeField) (p : Hex.Groebner.Polynomial) (id : Nat) (c : UInt64) :
    Hex.Groebner.Polynomial :=
  { support := Packed.push .u32 p.support id.toUInt64
    coefficients := Packed.push field.width p.coefficients c }

/-- The polynomial without its leading term, as `F4.interreduce` extracts it. -/
def tail (field : PrimeField) (p : Hex.Groebner.Polynomial) : Hex.Groebner.Polynomial :=
  { support := p.support.extract 4 p.support.size
    coefficients := p.coefficients.extract field.width.bytes p.coefficients.size }

/-- Consistent payload sizes: `p.size` identifiers and as many coefficients. -/
structure Shape (field : PrimeField) (p : Hex.Groebner.Polynomial) : Prop where
  support : p.support.size = 4 * p.size
  coefficients : p.coefficients.size = field.width.bytes * p.size

theorem Canonical.shape {context : Context} {T : MonomialTable} {p : Hex.Groebner.Polynomial}
    (h : Canonical context T p) : Shape context.field p :=
  ⟨h.support, h.coefficients⟩

/-- Canonical residues fit the field's scalar width. -/
theorem residue_fits (field : PrimeField) {c : UInt64} (hc : c < field.modulus) :
    c.toNat < 2 ^ (8 * field.width.bytes) := by
  have hc' := UInt64.lt_iff_toNat_lt.mp hc
  have hb := field.bound
  unfold PrimeField.width
  split
  · rename_i h; have := UInt64.le_iff_toNat_le.mp h; simp [Width.bytes] at *; omega
  · split
    · rename_i _ h; have := UInt64.le_iff_toNat_le.mp h; simp [Width.bytes] at *; omega
    · simp [Width.bytes]; omega

@[simp] theorem size_empty : (({} : Hex.Groebner.Polynomial)).size = 0 := by
  simp [Hex.Groebner.Polynomial.size]

@[simp] theorem size_append (field : PrimeField) (p : Hex.Groebner.Polynomial) (id : Nat)
    (c : UInt64) : (append field p id c).size = p.size + 1 := by
  simp only [append, Hex.Groebner.Polynomial.size, size_push, Width.bytes]
  omega

theorem monomial_append_lt (field : PrimeField) (p : Hex.Groebner.Polynomial) (id : Nat)
    (c : UInt64) {i : Nat} (hi : i < p.size) :
    (append field p id c).monomial i = p.monomial i := by
  simp only [Hex.Groebner.Polynomial.monomial, append]
  rw [read_push_of_lt]
  simp only [Hex.Groebner.Polynomial.size, Width.bytes] at hi ⊢
  omega

theorem monomial_append_self (field : PrimeField) {p : Hex.Groebner.Polynomial} {id : Nat}
    (c : UInt64) (hp : p.support.size = 4 * p.size) (hid : id < 2 ^ 32) :
    (append field p id c).monomial p.size = id := by
  simp only [Hex.Groebner.Polynomial.monomial, append]
  rw [read_push_self .u32 hp (by simp [Width.bytes]; omega)]
  simp; omega

theorem coefficient_append_lt (field : PrimeField) {p : Hex.Groebner.Polynomial} (id : Nat)
    (c : UInt64) (hp : p.coefficients.size = field.width.bytes * p.size) {i : Nat}
    (hi : i < p.size) :
    (append field p id c).coefficient field i = p.coefficient field i :=
  read_push_lt field.width c hp hi

theorem coefficient_append_self (field : PrimeField) {p : Hex.Groebner.Polynomial} (id : Nat)
    {c : UInt64} (hp : p.coefficients.size = field.width.bytes * p.size)
    (hc : c < field.modulus) :
    (append field p id c).coefficient field p.size = c :=
  read_push_self field.width hp (residue_fits field hc)

theorem Shape.append {field : PrimeField} {p : Hex.Groebner.Polynomial} (h : Shape field p)
    (id : Nat) (c : UInt64) : Shape field (append field p id c) := by
  constructor <;> simp only [size_append] <;> simp only [Refines.append, size_push]
  · rw [h.support]; simp [Width.bytes]; omega
  · rw [h.coefficients, Nat.mul_succ]

theorem ids_append (field : PrimeField) {p : Hex.Groebner.Polynomial} {id : Nat} (c : UInt64)
    (hp : p.support.size = 4 * p.size) (hid : id < 2 ^ 32) :
    ids (append field p id c) = ids p ++ [id] := by
  simp only [ids, size_append, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    monomial_append_self field c hp hid]
  congr 1
  exact List.map_congr_left fun i hi => monomial_append_lt field p id c (List.mem_range.mp hi)

theorem coeffs_append (field : PrimeField) {p : Hex.Groebner.Polynomial} (id : Nat) {c : UInt64}
    (hp : p.coefficients.size = field.width.bytes * p.size) (hc : c < field.modulus) :
    coeffs field (append field p id c) = coeffs field p ++ [c] := by
  simp only [coeffs, size_append, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    coefficient_append_self field id hp hc]
  congr 1
  exact List.map_congr_left fun i hi => coefficient_append_lt field id c hp (List.mem_range.mp hi)

@[simp] theorem size_tail (field : PrimeField) (p : Hex.Groebner.Polynomial) :
    (tail field p).size = p.size - 1 := by
  simp only [tail, Hex.Groebner.Polynomial.size, ByteArray.size_extract, Nat.min_self]
  omega

@[simp] theorem monomial_tail (field : PrimeField) (p : Hex.Groebner.Polynomial) (i : Nat) :
    (tail field p).monomial i = p.monomial (i + 1) := by
  simp only [Hex.Groebner.Polynomial.monomial, tail]
  rw [show (4 : Nat) = 1 * Width.u32.bytes from rfl, read_extract _ _ _ _ (Nat.le_refl _),
    Nat.add_comm]

@[simp] theorem coefficient_tail (field : PrimeField) (p : Hex.Groebner.Polynomial) (i : Nat) :
    (tail field p).coefficient field i = p.coefficient field (i + 1) := by
  simp only [Hex.Groebner.Polynomial.coefficient, tail]
  rw [← Nat.one_mul field.width.bytes, read_extract _ _ _ _ (Nat.le_refl _), Nat.add_comm]

theorem Shape.tail {field : PrimeField} {p : Hex.Groebner.Polynomial} (h : Shape field p) :
    Shape field (tail field p) := by
  constructor <;> simp only [size_tail] <;>
    simp only [Refines.tail, ByteArray.size_extract, Nat.min_self]
  · rw [h.support]; omega
  · rw [h.coefficients, Nat.mul_sub_one]

theorem ids_tail (field : PrimeField) (p : Hex.Groebner.Polynomial) :
    ids (tail field p) = (ids p).tail := by
  apply List.ext_getElem <;> simp [ids]

theorem coeffs_tail (field : PrimeField) (p : Hex.Groebner.Polynomial) :
    coeffs field (tail field p) = (coeffs field p).tail := by
  apply List.ext_getElem <;> simp [coeffs]

end HexGroebnerTheory.Refines

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-! Denotations of packed polynomials. -/

/-- A certificate term list denotes the sum of its monomials. -/
theorem denote_eq_sum (context : Context) (l : Certificate.Polynomial) :
    denote context l = (l.map fun t => MvPolynomial.monomial
      (HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono context.variables t.1))
      (t.2 : ZMod context.field.modulus.toNat)).sum := by
  induction l with
  | nil => simp [denote]
  | cons t l ih =>
    obtain ⟨e, c⟩ := t
    rw [List.map_cons, List.sum_cons, ← ih]
    have : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
    unfold denote
    rw [Presentation.denote_cons]
    rfl

theorem kernel_mono_exponentsAt {T : MonomialTable} {n : Nat} (hT : T.arity = n) (id : Nat) :
    Hex.MvPoly.Kernel.mono n (T.exponentsAt id).toList = vec T n id := by
  subst hT
  simp only [Hex.MvPoly.Kernel.mono, vec, MonomialTable.exponentsAt]
  congr 1
  funext i
  simp [List.getD_eq_getElem?_getD]

/-- The denotation as a list sum over the terms, leading term first. -/
theorem denotePoly_eq_list (context : Context) {T : MonomialTable}
    (hT : T.arity = context.variables) (p : Hex.Groebner.Polynomial) :
    denotePoly context T p = ((List.range p.size).map fun i =>
      MvPolynomial.monomial (mono T context.variables (p.monomial i))
        ((p.coefficient context.field i).toNat : ZMod context.field.modulus.toNat)).sum := by
  rw [denotePoly, denoteRaw, denote_eq_sum]
  simp only [terms, Hex.Groebner.Polynomial.toRaw, Array.toList_map, Array.toList_range,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, mono, kernel_mono_exponentsAt hT]

/-- The denotation of a packed polynomial is the sum of its terms. -/
theorem denotePoly_eq_sum (context : Context) {T : MonomialTable}
    (hT : T.arity = context.variables) (p : Hex.Groebner.Polynomial) :
    denotePoly context T p = ∑ i : Fin p.size,
      MvPolynomial.monomial (mono T context.variables (p.monomial i))
        ((p.coefficient context.field i).toNat : ZMod context.field.modulus.toNat) := by
  rw [denotePoly_eq_list context hT, Fin.sum_univ_eq_sum_range
    (fun i => MvPolynomial.monomial (mono T context.variables (p.monomial i))
      ((p.coefficient context.field i).toNat : ZMod context.field.modulus.toNat)),
    Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
    List.map_map]
  rfl

/-- Polynomials without terms denote zero. -/
theorem denotePoly_of_size (context : Context) (T : MonomialTable)
    {p : Hex.Groebner.Polynomial} (hp : p.size = 0) : denotePoly context T p = 0 := by
  simp [denotePoly, denoteRaw, terms, Hex.Groebner.Polynomial.toRaw, hp, denote]

@[simp] theorem denotePoly_empty (context : Context) (T : MonomialTable) :
    denotePoly context T {} = 0 :=
  denotePoly_of_size context T size_empty

/-- Appending a term adds its monomial. -/
theorem denotePoly_append (context : Context) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial}
    (hp : Shape context.field p) {id : Nat} {c : UInt64} (hid : id < 2 ^ 32)
    (hc : c < context.field.modulus) :
    denotePoly context T (append context.field p id c) = denotePoly context T p +
      MvPolynomial.monomial (mono T context.variables id)
        (c.toNat : ZMod context.field.modulus.toNat) := by
  rw [denotePoly_eq_list context hT, denotePoly_eq_list context hT, size_append,
    List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    monomial_append_self _ c hp.support hid, coefficient_append_self _ id hp.coefficients hc]
  congr 1
  congr 1
  exact List.map_congr_left fun i hi => by
    rw [monomial_append_lt _ _ _ _ (List.mem_range.mp hi),
      coefficient_append_lt _ _ _ hp.coefficients (List.mem_range.mp hi)]

/-- A nonempty polynomial is its leading term plus its tail. -/
theorem denotePoly_split (context : Context) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial} (hp : 0 < p.size) :
    denotePoly context T p = MvPolynomial.monomial (mono T context.variables (p.monomial 0))
        ((p.coefficient context.field 0).toNat : ZMod context.field.modulus.toNat) +
      denotePoly context T (tail context.field p) := by
  obtain ⟨k, hk⟩ : ∃ k, p.size = k + 1 := ⟨p.size - 1, by omega⟩
  rw [denotePoly_eq_list context hT, denotePoly_eq_list context hT, size_tail, hk,
    List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_sub_cancel]
  simp only [monomial_tail, coefficient_tail]
  rfl

/-- Denotations only read the exponents of their own identifiers, which an
extension of the table preserves. -/
theorem denotePoly_extend (context : Context) {T T' : MonomialTable}
    (hT : T.arity = context.variables) (hext : Extends T T') {p : Hex.Groebner.Polynomial}
    (hids : ∀ i < p.size, p.monomial i < T.count) :
    denotePoly context T' p = denotePoly context T p := by
  rw [denotePoly_eq_list context (hext.arity.trans hT), denotePoly_eq_list context hT]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hid := hids i (List.mem_range.mp hi)
  have : vec T' context.variables (p.monomial i) = vec T context.variables (p.monomial i) := by
    simp only [vec]
    congr 1
    funext j
    rw [hext.exponent _ hid j (by rw [hT]; exact j.isLt)]
  simp only [mono, this]

/-! Leading terms of canonical polynomials. -/

section Canonical
variable {context : Context} {T : MonomialTable} {p : Hex.Groebner.Polynomial}

/-- A nonzero canonical residue has a nonzero cast. -/
theorem residue_ne_zero (field : PrimeField) {c : UInt64} (h0 : c ≠ 0) (hc : c < field.modulus) :
    (c.toNat : ZMod field.modulus.toNat) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hc' := UInt64.lt_iff_toNat_lt.mp hc
  have h0' : c.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by simpa using h))
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0') hd) (by omega)

theorem Canonical.mono_injective (h : Canonical context T p) {i j : Nat} (hi : i < p.size)
    (hj : j < p.size)
    (he : mono T context.variables (p.monomial i) = mono T context.variables (p.monomial j)) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd (congrArg (order context).toSyn he) (ne_of_gt (h.decreasing i j hij hj))
  · rfl
  · exact absurd (congrArg (order context).toSyn he) (ne_of_lt (h.decreasing j i hij hi))

/-- The coefficient of a canonical polynomial's denotation at a stored monomial. -/
theorem Canonical.coeff_mono (h : Canonical context T p) (hT : T.arity = context.variables)
    {j : Nat} (hj : j < p.size) :
    (denotePoly context T p).coeff (mono T context.variables (p.monomial j)) =
      ((p.coefficient context.field j).toNat : ZMod context.field.modulus.toNat) := by
  rw [denotePoly_eq_sum context hT, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro i _ hi
    rw [ite_eq_right]
    intro he
    exact hi (Fin.ext (h.mono_injective i.isLt hj he.symm))
  · simp

/-- The support of a canonical polynomial's denotation is exactly its stored
monomials. -/
theorem Canonical.denote_support (h : Canonical context T p) (hT : T.arity = context.variables) :
    (denotePoly context T p).support =
      Finset.univ.image fun i : Fin p.size => mono T context.variables (p.monomial i) := by
  ext m
  simp only [MvPolynomial.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hm
    by_contra hn
    apply hm
    rw [denotePoly_eq_sum context hT, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun he => hn ⟨i, he.symm⟩
  · rintro ⟨i, rfl⟩
    rw [h.coeff_mono hT i.isLt]
    exact residue_ne_zero _ (h.nonzero i i.isLt) (h.residue i i.isLt)

/-- A canonical polynomial denotes zero exactly when it has no terms. -/
theorem Canonical.size_eq_zero (h : Canonical context T p) (hT : T.arity = context.variables) :
    p.size = 0 ↔ denotePoly context T p = 0 := by
  constructor
  · exact denotePoly_of_size context T
  · intro hz
    by_contra hp
    have := h.coeff_mono hT (j := 0) (by omega)
    simp only [hz] at this
    exact residue_ne_zero _ (h.nonzero 0 (by omega)) (h.residue 0 (by omega))
      (by simpa using this.symm)

/-- The leading monomial of a nonzero canonical polynomial is its first stored
monomial. -/
theorem Canonical.degree (h : Canonical context T p) (hT : T.arity = context.variables)
    (hp : 0 < p.size) :
    (order context).degree (denotePoly context T p) = mono T context.variables (p.monomial 0) := by
  have hne : denotePoly context T p ≠ 0 := fun hz => by
    have := (h.size_eq_zero hT).mpr hz; omega
  have hmem := (order context).degree_mem_support hne
  rw [h.denote_support hT, Finset.mem_image] at hmem
  obtain ⟨⟨j, hj⟩, _, hjd⟩ := hmem
  have hle := (order context).le_degree (f := denotePoly context T p)
    (d := mono T context.variables (p.monomial 0))
    (by rw [h.denote_support hT]; exact Finset.mem_image.mpr ⟨⟨0, hp⟩, Finset.mem_univ _, rfl⟩)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hjd.symm
  · rw [← hjd] at hle
    exact absurd (h.decreasing 0 j hj0 hj) (not_lt.mpr hle)

/-- The leading coefficient of a nonzero canonical polynomial is its first
stored coefficient. -/
theorem Canonical.leadingCoeff (h : Canonical context T p) (hT : T.arity = context.variables)
    (hp : 0 < p.size) :
    (order context).leadingCoeff (denotePoly context T p) =
      ((p.coefficient context.field 0).toNat : ZMod context.field.modulus.toNat) := by
  rw [MonomialOrder.leadingCoeff, h.degree hT hp, h.coeff_mono hT hp]

/-- Dropping the leading term keeps a polynomial canonical. -/
theorem Canonical.tail (h : Canonical context T p) :
    Canonical context T (Refines.tail context.field p) where
  support := h.shape.tail.support
  coefficients := h.shape.tail.coefficients
  ids i hi := by rw [monomial_tail]; exact h.ids _ (by simp at hi; omega)
  nonzero i hi := by rw [coefficient_tail]; exact h.nonzero _ (by simp at hi; omega)
  residue i hi := by rw [coefficient_tail]; exact h.residue _ (by simp at hi; omega)
  decreasing i j hij hj := by
    simp only [monomial_tail]; exact h.decreasing _ _ (by omega) (by simp at hj; omega)

/-- Appending a nonzero residue at a monomial below every stored monomial keeps a
polynomial canonical. -/
theorem Canonical.append (h : Canonical context T p) {id : Nat} {c : UInt64}
    (hid : id < T.count) (hid32 : id < 2 ^ 32) (h0 : c ≠ 0) (hc : c < context.field.modulus)
    (hlt : ∀ i < p.size, (order context).toSyn (mono T context.variables id) <
      (order context).toSyn (mono T context.variables (p.monomial i))) :
    Canonical context T (Refines.append context.field p id c) := by
  have hs := h.shape
  have mono_at : ∀ i < p.size + 1, (Refines.append context.field p id c).monomial i =
      if i < p.size then p.monomial i else id := fun i hi => by
    split
    · exact monomial_append_lt _ _ _ _ ‹_›
    · rw [show i = p.size by omega]; exact monomial_append_self _ c hs.support hid32
  have coeff_at : ∀ i < p.size + 1,
      (Refines.append context.field p id c).coefficient context.field i =
      if i < p.size then p.coefficient context.field i else c := fun i hi => by
    split
    · exact coefficient_append_lt _ id c hs.coefficients ‹_›
    · rw [show i = p.size by omega]; exact coefficient_append_self _ id hs.coefficients hc
  refine ⟨(hs.append id c).support, (hs.append id c).coefficients, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [size_append] at hi
    rw [mono_at i hi]; split
    · exact h.ids i ‹_›
    · exact hid
  · intro i hi
    rw [size_append] at hi
    rw [coeff_at i hi]; split
    · exact h.nonzero i ‹_›
    · exact h0
  · intro i hi
    rw [size_append] at hi
    rw [coeff_at i hi]; split
    · exact h.residue i ‹_›
    · exact hc
  · intro i j hij hj
    rw [size_append] at hj
    rw [mono_at i (by omega), mono_at j hj, ite_eq_left (by omega : i < p.size)]
    split
    · exact h.decreasing i j hij ‹_›
    · exact hlt i (by omega)

/-- Canonical polynomials stay canonical when the table is extended. -/
theorem Canonical.extend (h : Canonical context T p) {T' : MonomialTable}
    (hT : T.arity = context.variables) (hext : Extends T T') : Canonical context T' p := by
  have hv : ∀ i < p.size,
      mono T' context.variables (p.monomial i) = mono T context.variables (p.monomial i) :=
    fun i hi => by
      simp only [mono, vec]
      congr 2
      funext j
      rw [hext.exponent _ (h.ids i hi) j (by rw [hT]; exact j.isLt)]
  refine ⟨h.support, h.coefficients, fun i hi => Nat.lt_of_lt_of_le (h.ids i hi) hext.count,
    h.nonzero, h.residue, fun i j hij hj => ?_⟩
  rw [hv i (by omega), hv j hj]
  exact h.decreasing i j hij hj

end Canonical

/-- info: 'HexGroebnerTheory.Refines.Bytes.read_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bytes.read_push
/-- info: 'HexGroebnerTheory.Refines.Bytes.read64_push64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bytes.read64_push64
/-- info: 'HexGroebnerTheory.Refines.denotePoly_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denotePoly_eq_sum
/-- info: 'HexGroebnerTheory.Refines.denotePoly_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denotePoly_append
/-- info: 'HexGroebnerTheory.Refines.denotePoly_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denotePoly_extend
/-- info: 'HexGroebnerTheory.Refines.Canonical.size_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canonical.size_eq_zero
/-- info: 'HexGroebnerTheory.Refines.Canonical.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canonical.degree
/-- info: 'HexGroebnerTheory.Refines.Canonical.leadingCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canonical.leadingCoeff
/-- info: 'HexGroebnerTheory.Refines.Canonical.denote_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canonical.denote_support

end HexGroebnerTheory.Refines

end

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-- The executable's private term append is `Refines.append`. Visible to
modules that `import all` this one. -/
theorem append_eq : @Polynomial.append = @Refines.append := rfl

end HexGroebnerTheory.Refines
